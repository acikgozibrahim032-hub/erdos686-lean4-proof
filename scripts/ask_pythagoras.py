#!/usr/bin/env python3
r"""Lightweight CLI bridge to local Ollama Pythagoras-Prover-4B for Lean 4 proof drafting.

Queries http://localhost:11434/api/generate (bypassing system HTTP proxies) with
automatic fallback from `pythagoras-max` to
`hf.co/tinyopsec/Pythagoras-Prover-4B-GGUF:Q8_0`, and optionally verifies each
candidate proof via `lake env lean`.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request

DEFAULT_URL = "http://localhost:11434/api/generate"
PRIMARY_MODEL = "pythagoras-max"
FALLBACK_MODEL = "hf.co/tinyopsec/Pythagoras-Prover-4B-GGUF:Q8_0"


def get_repo_root() -> pathlib.Path:
    return pathlib.Path(__file__).resolve().parent.parent


def build_prompt(snippet: str) -> str:
    return f"Complete the following Lean 4 code:\n```lean4\n{snippet}\n```"


def extract_last_lean_block(text: str) -> str:
    blocks = re.findall(r"```lean4\s*\n(.*?)```", text, flags=re.DOTALL)
    if not blocks:
        blocks = re.findall(r"```(?:lean)?\s*\n(.*?)```", text, flags=re.DOTALL)
    if blocks:
        return blocks[-1].strip()
    return text.strip()


def call_ollama(url: str, model: str, prompt: str, timeout: int) -> str:
    payload = json.dumps(
        {
            "model": model,
            "prompt": prompt,
            "stream": True,
            "options": {
                "temperature": 0.6,
                "top_p": 0.95,
                "repeat_penalty": 1.05,
                "num_ctx": 32768,
                "num_predict": 16384,
            },
        }
    ).encode("utf-8")

    req = urllib.request.Request(
        url,
        data=payload,
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
    chunks: list[str] = []
    with opener.open(req, timeout=timeout) as resp:
        for raw_line in resp:
            line = raw_line.decode("utf-8", errors="replace").strip()
            if not line:
                continue
            obj = json.loads(line)
            if "response" in obj:
                chunks.append(obj["response"])
            if obj.get("done"):
                break
    return "".join(chunks)


def query_with_fallback(url: str, model: str, prompt: str, timeout: int) -> tuple[str, str]:
    try:
        return call_ollama(url, model, prompt, timeout), model
    except urllib.error.HTTPError as err:
        body = err.read().decode("utf-8", errors="replace")
        if err.code == 404 or "not found" in body.lower():
            if model != FALLBACK_MODEL:
                print(
                    f"[ask_pythagoras] Model '{model}' not found; falling back to '{FALLBACK_MODEL}'",
                    file=sys.stderr,
                )
                return call_ollama(url, FALLBACK_MODEL, prompt, timeout), FALLBACK_MODEL
        raise RuntimeError(f"Ollama HTTP {err.code}: {body}") from err


def verify_lean_code(repo_root: pathlib.Path, code: str) -> tuple[bool, str]:
    tmp_path: pathlib.Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w",
            encoding="utf-8",
            newline="\n",
            suffix=".lean",
            prefix=".tmp_pythagoras_",
            dir=repo_root,
            delete=False,
        ) as tf:
            tf.write(code.rstrip() + "\n")
            tmp_path = pathlib.Path(tf.name)

        res = subprocess.run(
            ["lake", "env", "lean", tmp_path.name],
            cwd=repo_root,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        output = (res.stdout + "\n" + res.stderr).strip()
        return res.returncode == 0, output
    finally:
        if tmp_path is not None and tmp_path.exists():
            tmp_path.unlink(missing_ok=True)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Query local Ollama Pythagoras-Prover-4B on a Lean 4 snippet."
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--stmt", type=str, help="Lean 4 theorem/lemma snippet.")
    group.add_argument("--file", type=pathlib.Path, help="Path to a .lean file snippet.")
    parser.add_argument("--attempts", type=int, default=4, help="Number of attempts (default: 4).")
    parser.add_argument("--model", type=str, default=PRIMARY_MODEL, help=f"Ollama model (default: {PRIMARY_MODEL}).")
    parser.add_argument("--url", type=str, default=DEFAULT_URL, help=f"Ollama endpoint (default: {DEFAULT_URL}).")
    parser.add_argument("--timeout", type=int, default=180, help="HTTP timeout in seconds (default: 180).")
    parser.add_argument("--verify", action="store_true", help="Verify each candidate via `lake env lean`.")
    args = parser.parse_args()

    if args.stmt is not None:
        snippet = args.stmt
    else:
        snippet = args.file.read_text(encoding="utf-8")

    prompt = build_prompt(snippet.strip())
    repo_root = get_repo_root()
    active_model = args.model
    diagnostics: list[str] = []

    for idx in range(1, args.attempts + 1):
        print(f"[ask_pythagoras] Attempt {idx}/{args.attempts} (model={active_model})...", file=sys.stderr)
        try:
            raw, active_model = query_with_fallback(args.url, active_model, prompt, args.timeout)
        except Exception as exc:
            msg = f"Attempt {idx} request error: {exc}"
            print(f"[ask_pythagoras] {msg}", file=sys.stderr)
            diagnostics.append(msg)
            continue

        candidate = extract_last_lean_block(raw)
        if not args.verify:
            print(candidate)
            return 0

        ok, diag = verify_lean_code(repo_root, candidate)
        if ok:
            print(f"[ask_pythagoras] Attempt {idx} verified cleanly.", file=sys.stderr)
            print(candidate)
            return 0

        print(f"[ask_pythagoras] Attempt {idx} failed verification.", file=sys.stderr)
        diagnostics.append(f"--- Attempt {idx} ---\n{diag}")

    print("[ask_pythagoras] All attempts failed verification.", file=sys.stderr)
    for d in diagnostics:
        print(d, file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
