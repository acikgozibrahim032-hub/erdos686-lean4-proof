#!/usr/bin/env python3
r"""General N-agent parallel workspace orchestrator for Erdős Problem #686 (Lean 4).

Subcommands:
  init  <file1.lean> <file2.lean> ... <fileN.lean>
      Creates ..\erdos686-lean4-proof_workers\work_1 .. work_N using Windows
      robocopy /E /XD .git (reusing prebuilt .lake cache while excluding .git),
      and writes PROMPT_WORKER_i.txt inside each work_i.

  merge <file1.lean> <file2.lean> ... <fileN.lean>
      Copies each worker's owned file cleanly back into the main repository
      with zero merge conflicts.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import shutil
import subprocess
import sys

FORBIDDEN_PATTERNS = [
    ("sorry", r"\bsorry\b"),
    ("admit", r"\badmit\b"),
    ("sorryAx", r"\bsorryAx\b"),
    ("axiom", r"\baxiom\b"),
    ("native_decide", r"\bnative_decide\b"),
    ("Lean.ofReduceBool", r"Lean\.ofReduceBool"),
    ("monolith import Mathlib", r"^\s*import\s+Mathlib\s*$"),
]


def get_repo_root() -> pathlib.Path:
    root = pathlib.Path(__file__).resolve().parent.parent
    if not (root / "proofs").is_dir() or not (root / "lakefile.toml").is_file():
        raise SystemExit(f"Error: expected Lean repository root at {root}")
    return root


def get_workers_root(repo_root: pathlib.Path) -> pathlib.Path:
    return repo_root.parent / f"{repo_root.name}_workers"


def normalize_rel_lean_path(raw: str, repo_root: pathlib.Path) -> pathlib.Path:
    rel = pathlib.Path(raw.replace("\\", "/"))
    if rel.is_absolute():
        try:
            rel = rel.resolve().relative_to(repo_root.resolve())
        except ValueError as exc:
            raise SystemExit(f"Error: path {raw!r} is outside repository root {repo_root}") from exc
    if ".." in rel.parts:
        raise SystemExit(f"Error: path {raw!r} must not contain '..'")
    if rel.suffix != ".lean":
        raise SystemExit(f"Error: owned file {raw!r} must be a .lean file")
    return rel


def validate_file_list(files: list[str], repo_root: pathlib.Path) -> list[pathlib.Path]:
    if not files:
        raise SystemExit("Error: provide at least one <file.lean> argument")
    normalized: list[pathlib.Path] = []
    seen: set[pathlib.Path] = set()
    for raw in files:
        rel = normalize_rel_lean_path(raw, repo_root)
        if rel in seen:
            raise SystemExit(f"Error: duplicate owned file {rel.as_posix()}")
        seen.add(rel)
        normalized.append(rel)
    return normalized


def build_worker_prompt(worker_idx: int, total_workers: int, owned_file: pathlib.Path, work_dir: pathlib.Path) -> str:
    posix_file = owned_file.as_posix()
    module_name = ".".join(owned_file.with_suffix("").parts)
    return f"""WORKER {worker_idx}/{total_workers} — ERDŐS #686 PARALLEL FORMALIZATION
========================================================================
Workspace:   {work_dir}
Owned File:  {posix_file}
Module Name: {module_name}

STRICT OWNERSHIP & READ-ONLY RULES
1. You own ONLY `{posix_file}`. Create and edit ONLY this single file.
2. All existing proved modules under `proofs/` are STRICTLY READ-ONLY interfaces.
   Do NOT modify, rename, or delete any other `.lean` file.
3. Do NOT modify `lakefile.toml`, `lean-toolchain`, `.github/`, `README.md`, or `.lake/`.
4. Do NOT run `git` commands (this isolated workspace intentionally excludes `.git`).

PROOF INTEGRITY & QUALITY CONSTRAINTS
5. Zero `sorry`, zero `admit`, zero `sorryAx`, zero `axiom`, zero `native_decide`,
   zero `Lean.ofReduceBool`, and zero monolith `import Mathlib` (use targeted
   `Mathlib.*` imports only).
6. Standard axioms only: every exported theorem must depend strictly on
   `[propext, Classical.choice, Quot.sound]`. Verify with `#print axioms`.
7. Maintain Lean `v4.33.1` compatibility, UTF-8 (no BOM), and LF (`\\n`) line endings.

3-ATTEMPT QUOTA GUARDRAIL PER LEMMA
8. For any lemma that fails to compile, allow at most 3 distinct proof attempts.
   If a lemma still fails after 3 attempts, STOP iterating on it, record the exact
   Lean goal state and blocker in a short status summary, and do NOT spin
   infinitely or weaken the theorem / insert `sorry`.

VERIFICATION
9. Compile your module locally using the reused `.lake` cache:
     lake build {module_name}
   Confirm 0 errors, 0 warnings, and standard axioms only before finishing.
"""


def run_robocopy(src: pathlib.Path, dst: pathlib.Path) -> None:
    dst.mkdir(parents=True, exist_ok=True)
    cmd = [
        "robocopy",
        str(src),
        str(dst),
        "/E",
        "/XD",
        ".git",
        "/NFL",
        "/NDL",
        "/NJH",
        "/NJS",
        "/NP",
    ]
    res = subprocess.run(cmd, check=False)
    # Robocopy exit codes 0..7 indicate success (bits: 1=copied, 2=extra, 4=mismatched).
    if res.returncode >= 8:
        raise SystemExit(f"Error: robocopy failed with exit code {res.returncode} copying {src} -> {dst}")


def check_integrity(path: pathlib.Path) -> list[str]:
    text = path.read_text(encoding="utf-8")
    clean = re.sub(r"/-[\s\S]*?-/", "", text)
    clean = re.sub(r"--.*", "", clean)
    return [label for label, pat in FORBIDDEN_PATTERNS if re.search(pat, clean, re.MULTILINE)]


def cmd_init(repo_root: pathlib.Path, files: list[str]) -> None:
    owned_files = validate_file_list(files, repo_root)
    workers_root = get_workers_root(repo_root)
    workers_root.mkdir(parents=True, exist_ok=True)
    total = len(owned_files)

    print(f"Initializing {total} worker workspace(s) under {workers_root} ...")
    for idx, rel in enumerate(owned_files, start=1):
        work_dir = workers_root / f"work_{idx}"
        print(f"  [work_{idx}] Copying repo (reusing .lake, excluding .git) -> {work_dir}")
        run_robocopy(repo_root, work_dir)
        prompt_path = work_dir / f"PROMPT_WORKER_{idx}.txt"
        prompt_text = build_worker_prompt(idx, total, rel, work_dir)
        prompt_path.write_bytes(prompt_text.encode("utf-8"))
        print(f"  [work_{idx}] Wrote {prompt_path.name} (owns {rel.as_posix()})")

    print(f"Done. {total} worker workspace(s) ready.")


def cmd_merge(repo_root: pathlib.Path, files: list[str]) -> None:
    owned_files = validate_file_list(files, repo_root)
    workers_root = get_workers_root(repo_root)
    total = len(owned_files)

    missing = []
    integrity_failures = []
    for idx, rel in enumerate(owned_files, start=1):
        src_file = workers_root / f"work_{idx}" / rel
        if not src_file.is_file():
            missing.append(f"work_{idx}: {src_file}")
            continue
        hits = check_integrity(src_file)
        if hits:
            integrity_failures.append(f"work_{idx} ({rel.as_posix()}): {hits}")

    if missing:
        raise SystemExit("Error: missing worker output file(s):\n  " + "\n  ".join(missing))
    if integrity_failures:
        raise SystemExit("Error: integrity check failed before merge:\n  " + "\n  ".join(integrity_failures))

    print(f"Merging {total} owned module(s) back into {repo_root} ...")
    for idx, rel in enumerate(owned_files, start=1):
        src_file = workers_root / f"work_{idx}" / rel
        dst_file = repo_root / rel
        dst_file.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src_file, dst_file)
        print(f"  [work_{idx}] Merged {rel.as_posix()}")

    print("Merge complete with zero conflicts.")


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Orchestrate N parallel Lean 4 worker workspaces for Erdős #686."
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_init = sub.add_parser("init", help="Create isolated work_1..work_N directories and worker prompts.")
    p_init.add_argument("files", nargs="+", help="Owned .lean file paths (e.g. proofs/k5_reduction.lean).")

    p_merge = sub.add_parser("merge", help="Copy each worker's owned .lean file back into the main repo.")
    p_merge.add_argument("files", nargs="+", help="Owned .lean file paths in the same order as init.")

    args = parser.parse_args()
    repo_root = get_repo_root()

    if args.command == "init":
        cmd_init(repo_root, args.files)
    elif args.command == "merge":
        cmd_merge(repo_root, args.files)


if __name__ == "__main__":
    main()
