# Parallel N-Agent Formalization Roadmap — Erdős Problem #686 (`N = 25`)

This document defines the general `N`-agent parallel workflow for extending the Lean 4 formalization of **Erdős Problem #686** (`N = 25`) in `C:\Users\Ibo-bey\erdos686-lean4-proof`.

All existing proved modules under `proofs/` (the 25 baseline proved modules plus any already-landed extensions such as `k32.lean`, `k36.lean`, `k40.lean`) are **strictly read-only interfaces**. Every parallel worker owns **exactly one** new `.lean` file, preventing merge conflicts by construction.

---

## 1. Architecture: 8 Independent Work Packages Across 4 Pillars

### Pillar A — General Even `k = 2r`

| ID | Owned Module | Read-Only Interfaces | Mathematical Objective |
|---|---|---|---|
| **W1** | `proofs/even_k_asymptotic_gap.lean` | `proofs/even_k_finiteness.lean`, `proofs/super_quadratic_bound.lean` | Tighten the explicit finiteness threshold `V_0(r)` from `even_k_finiteness.lean` and formalize the crossing condition against the lower bound in `super_quadratic_bound.lean`. |
| **W2** | `proofs/even_k_gaps_30_34_38.lean` | `proofs/k26.lean`, `proofs/k28.lean`, `proofs/general_even_k.lean` | Close the remaining even gaps `k ≤ 40` (`k = 30, 34, 38`), complementing `k32.lean`, `k36.lean`, and `k40.lean`. |

### Pillar B — General Odd `k = 2r + 1`

| ID | Owned Module | Read-Only Interfaces | Mathematical Objective |
|---|---|---|---|
| **W3** | `proofs/k5_reduction.lean` | `proofs/general_odd_k.lean`, `proofs/small_n_all_k.lean` | Full 5-adic/modular reduction and small-`n` exclusion for `k = 5`, building on `general_odd_k.lean`. |
| **W4** | `proofs/odd_k_pade_general.lean` | `proofs/k3.lean`, `proofs/general_odd_k.lean` | Generalize the Padé / Euler-integral approximation framework of `k3.lean` parametrically for arbitrary odd `k ≥ 3`. |
| **W5** | `proofs/k7_reduction.lean` | `proofs/general_odd_k.lean`, `proofs/small_n_all_k.lean` | Centered polynomial reduction, 5-adic/modular obstructions, and small-`n` exclusion for `k = 7`. |

### Pillar C — Universal All-`k` Lower Bounds

| ID | Owned Module | Read-Only Interfaces | Mathematical Objective |
|---|---|---|---|
| **W6** | `proofs/small_n_extend.lean` | `proofs/small_n_all_k.lean` | Extend the universal all-`k` exclusion in `small_n_all_k.lean` beyond `n ≤ 200`. |
| **W7** | `proofs/prime_removal_sharpen.lean` | `proofs/prime_removal.lean`, `proofs/general_bounds.lean` | Sharpen the `prime_removal.lean` lower bounds on `n(k)` for general `k ≥ 2`. |

### Pillar D — Master Assembly

| ID | Owned Module | Read-Only Interfaces | Mathematical Objective |
|---|---|---|---|
| **W8** | `proofs/master_bridge.lean` | All completed `proofs/*.lean` modules | Combine all completed modules into a unified partial-closure summary theorem for Erdős #686 (`N = 25`). |

> **Dependency note:** W1–W7 are mutually independent and can run concurrently in a single wave. W8 runs after W1–W7 (or imports whichever subset has been merged into `proofs/`).

---

## 2. General `N`-Agent Parallel Workflow (`scripts/orchestrate.py`)

The orchestrator [`scripts/orchestrate.py`](scripts/orchestrate.py) supports any number `N ≥ 1` of parallel workers with two subcommands:

### Step 1 — Initialize Isolated Worker Workspaces (`init`)

```bash
python scripts/orchestrate.py init \
  proofs/even_k_asymptotic_gap.lean \
  proofs/even_k_gaps_30_34_38.lean \
  proofs/k5_reduction.lean \
  proofs/odd_k_pade_general.lean \
  proofs/k7_reduction.lean \
  proofs/small_n_extend.lean \
  proofs/prime_removal_sharpen.lean
```

What `init` does:
1. Creates `..\erdos686-lean4-proof_workers\work_1` .. `work_N` using Windows `robocopy /E /XD .git`.
   - Prebuilt `.lake` / Mathlib `.olean` cache is copied directly so workers never re-download or rebuild Mathlib.
   - `.git` is excluded so workers cannot accidentally commit, push, or corrupt repository history.
2. Writes `PROMPT_WORKER_i.txt` inside each `work_i` directory with strict guardrails.

### Step 2 — Run Workers in Parallel

Each worker `i` is launched inside `..\erdos686-lean4-proof_workers\work_i` using `PROMPT_WORKER_i.txt`, working exclusively on `<file_i.lean>` and verifying locally with `lake build`.

### Step 3 — Merge Completed Modules (`merge`)

```bash
python scripts/orchestrate.py merge \
  proofs/even_k_asymptotic_gap.lean \
  proofs/even_k_gaps_30_34_38.lean \
  proofs/k5_reduction.lean \
  proofs/odd_k_pade_general.lean \
  proofs/k7_reduction.lean \
  proofs/small_n_extend.lean \
  proofs/prime_removal_sharpen.lean
```

What `merge` does:
- Copies each worker's owned file (`work_i/<file_i.lean>`) cleanly back into `C:\Users\Ibo-bey\erdos686-lean4-proof\<file_i.lean>` with zero merge conflicts (since every worker owns a disjoint file).
- Runs a static integrity scan before copying back.

### Step 4 — Verify & Commit in Main Repository

1. Run `lake build` and the CI integrity scan in the main repository.
2. Run `W8` (`proofs/master_bridge.lean`) once the target modules are in place.
3. Commit and push cleanly to `main`.

---

## 3. Mandatory Worker Guardrails

Every worker prompt (`PROMPT_WORKER_i.txt`) enforces:

1. **Strict Single-File Ownership:** Create/edit ONLY the single assigned `.lean` file. Never modify `lakefile.toml`, `lean-toolchain`, `.github/`, `README.md`, or any other `.lean` file.
2. **Read-Only Existing Modules:** All existing proved modules in `proofs/` are strictly read-only interfaces.
3. **Zero Shortcuts:** Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `Lean.ofReduceBool`, and zero monolith `import Mathlib` (use targeted `Mathlib.*` imports only).
4. **Standard Axioms Only:** Every exported theorem must depend strictly on `[propext, Classical.choice, Quot.sound]`.
5. **3-Attempt Quota Guardrail per Lemma:** If a lemma fails after 3 distinct proof attempts, stop iterating on that lemma, document the exact Lean goal/blocker clearly, and do not spin indefinitely or weaken the statement with `sorry`.
6. **Encoding:** UTF-8 without BOM, LF (`\n`) line endings.
