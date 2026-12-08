# Erdős Problem #686 ($N = 25$) — Modular Lean 4 Proof Roadmap

[![Lean 4 Verification CI](https://github.com/acikgozibrahim032-hub/erdos686-lean4-proof/actions/workflows/ci.yml/badge.svg)](https://github.com/acikgozibrahim032-hub/erdos686-lean4-proof/actions/workflows/ci.yml)

Kernel-checked Lean 4 / Mathlib formalization breaking down **Erdős Problem #686 ($N = 25$)** into modular structural lemmas, analytic bounds, and explicit $k$-exclusions, tracking what is **proved in Lean 4** vs. what **remains open** to close the full conjecture.

> **Verification Standard:** Every proved module below compiles with **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, and definitional (`rfl`) bridges against `google-deepmind/formal-conjectures@6a786f997e18e8f095762a2830d191b7e25e505e` (Lean v4.33.1).

```bash
# Reproducible local build (pinned to Lean / Mathlib v4.36.0)
lake exe cache get && lake build
```

---

## Sub-Lemma & Case Status Roadmap

### 1. Structural & Analytic Lemmas

| Component / Lemma | Status | Lean 4 File | Lines | Reference PR |
| :--- | :---: | :--- | :---: | :---: |
| **General structural bounds** (block-ratio reductions & admissibility) | ✅ Proved (Lean 4) | [`proofs/general_bounds.lean`](proofs/general_bounds.lean) | 348 | [#155](https://github.com/conjectures-io/conjectures-contribution/pull/155) |
| **Prime-removal bound** (divisibility & prime-power obstructions) | ✅ Proved (Lean 4) | [`proofs/prime_removal.lean`](proofs/prime_removal.lean) | 665 | [#155](https://github.com/conjectures-io/conjectures-contribution/pull/155) |
| **General even-$k$ framework** (polynomial remainder reduction) | ✅ Proved (Lean 4) | [`proofs/general_even_k.lean`](proofs/general_even_k.lean) | 407 | [#155](https://github.com/conjectures-io/conjectures-contribution/pull/155) |
| **Universal $\mathrm{lc}(R_r) < 0$ for all $r \ge 1$** (Cauchy–Goursat contour integration) | ✅ Proved (Lean 4) | [`proofs/even_k_leading_neg.lean`](proofs/even_k_leading_neg.lean) | 2,438 | [#157](https://github.com/conjectures-io/conjectures-contribution/pull/157) |
| **Super-quadratic lower bound** ($k^2 \lfloor \log_2 k \rfloor < 32n + 10k^2 + 24k$) | ✅ Proved (Lean 4) | [`proofs/super_quadratic_bound.lean`](proofs/super_quadratic_bound.lean) | 941 | [#157](https://github.com/conjectures-io/conjectures-contribution/pull/157) |
| **Universal finiteness for all even $k = 2r \ge 2$** (explicit $V_0(r)$ & `Set.Finite`) | ✅ Proved (Lean 4) | [`proofs/even_k_finiteness.lean`](proofs/even_k_finiteness.lean) | 1,130 | — |
| **Universal finiteness for all square $N = c^2$ ($c \ge 2$) and all even $k = 2r \ge 2$** (explicit $V_0(c, r)$, `Set.Finite`, & $n = 0$ exclusion for all $k \ge 2$) | ✅ Proved (Lean 4) | [`proofs/square_N_even_k_finiteness.lean`](proofs/square_N_even_k_finiteness.lean) | 1,300 | — |
| **Universal small-$n$ exclusion ($0 \le n \le 200$, corollary $0 \le n \le 100$, all $k \ge 2$)** | ✅ Proved (Lean 4) | [`proofs/small_n_all_k.lean`](proofs/small_n_all_k.lean) | 305 | — |
| **Extended universal small-$n$ exclusion ($0 \le n \le 500$, all $k \ge 2$, even and odd)** | ✅ Proved (Lean 4) | [`proofs/small_n_extend.lean`](proofs/small_n_extend.lean) | 232 | — |
| **General odd-$k$ structural, $5$-adic & Diophantine framework** (all odd $k = 2r + 1 \ge 3$, sharp $k = 5$ bounds & $125$-divisibility; see [`notes/odd_k_analysis.md`](notes/odd_k_analysis.md)) | ✅ Proved (Lean 4) | [`proofs/general_odd_k.lean`](proofs/general_odd_k.lean) | 861 | — |
| **$k = 5$ non-trivial rational points, exact $2$-adic coupling & local filters** (certifies $(\pm 77/24, \pm 53/24)$, $(\pm 73/26, \mp 47/26) \in C(\mathbb{Q})$, exact $\bmod 8$ & $\bmod 16$ couplings, and $p \in \{29, 53, 79, 97\}$ residue filters; see [`notes/k5_descent_report.md`](notes/k5_descent_report.md)) | ✅ Proved (Lean 4) | [`proofs/k5_local_obstruction.lean`](proofs/k5_local_obstruction.lean) | 322 | — |
| **Universal finiteness for all perfect powers $N = c^d$ ($c, d \ge 2$) and $d \mid k$** (full Runge regime, explicit $N_0(c, d, r)$ & `Set.Finite`) | ✅ Proved (Lean 4) | [`proofs/power_N_div_k_finiteness.lean`](proofs/power_N_div_k_finiteness.lean) | 1,152 | — |
| **Master partial-closure bridge** (unifies all 35 explicit $k$-exclusions: uninterrupted even $2 \le k \le 68$ & $k=3$, $n \le 500$ exclusion, even-$k$ finiteness, super-quadratic & sharpened prime-removal bounds, $k = 5$ CF exclusion $v > 10^{22}$, and $k = 7$ septic reduction) | ✅ Proved (Lean 4) | [`proofs/master_bridge.lean`](proofs/master_bridge.lean) | 200 | — |
| **Uniform asymptotic closure for all large $k \ge k_0$** | ⏳ Open | — | — | — |
| **Complete closure of $N = 25$ for all $k \ge 2$** | ⏳ Open | — | — | — |

---

### 2. Case-by-Case Exclusions by Block Length $k$

| Case $k$ | Parity | Status | Lean 4 File | Lines | Notes / Reference |
| :---: | :---: | :---: | :--- | :---: | :--- |
| **$k = 2$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k2.lean`](proofs/k2.lean) | **91** | Unconditional exclusion (Issue #5: exact midpoint square-completion & parity bound) |
| **$k = 3$** | **Odd** | **✅ Proved (Lean 4)** | [`proofs/k3.lean`](proofs/k3.lean) | **3,121** | Full unconditional Padé / Euler-integral closure ([PR #154](https://github.com/conjectures-io/conjectures-contribution/pull/154)) |
| $k = 4$ | Even | 🔗 External PR | — | — | Merged separately in `conjectures-contribution` (`0f2b3b3`) |
| $k = 5$ | Odd | ⏳ Open | — | — | Next odd target after $k = 3$ |
| **$k = 6$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k6.lean`](proofs/k6.lean) | **313** | Unconditional exclusion ([PR #153](https://github.com/conjectures-io/conjectures-contribution/pull/153)) |
| $k = 7, 9, 11, \dots$ | Odd | ⏳ Open | — | — | Requires general odd-$k$ Padé / prime-gap method |
| **$k = 8$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k8.lean`](proofs/k8.lean) | **315** | Unconditional exclusion (square-completion + `64 ∣ Q_8(2k+1)` + finite bracket `0 ≤ n ≤ 2`) |
| **$k = 10$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k10.lean`](proofs/k10.lean) | **368** | Unconditional exclusion (scaled square-completion `S = 8` + `10 ∣ 5Q_10(v) - Q_10(u)` + finite bracket `0 ≤ n ≤ 9729`) |
| **$k = 12$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k12.lean`](proofs/k12.lean) | **334** | Unconditional exclusion (square-completion + `288 ∣ Q_12(2k+1)` + finite bracket `0 ≤ n ≤ 61`) |
| **$k = 14$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k14.lean`](proofs/k14.lean) | **724** | Unconditional exclusion ([PR #153](https://github.com/conjectures-io/conjectures-contribution/pull/153)) |
| **$k = 16$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k16.lean`](proofs/k16.lean) | **698** | Unconditional exclusion ([PR #153](https://github.com/conjectures-io/conjectures-contribution/pull/153)) |
| **$k = 18$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k18.lean`](proofs/k18.lean) | **1,126** | Unconditional exclusion ([PR #155](https://github.com/conjectures-io/conjectures-contribution/pull/155)) |
| **$k = 20$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k20.lean`](proofs/k20.lean) | **486** | Unconditional exclusion ([PR #155](https://github.com/conjectures-io/conjectures-contribution/pull/155)) |
| **$k = 22$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k22.lean`](proofs/k22.lean) | **886** | Unconditional exclusion (Issue #1: scaled square-completion + 23-window CF lattice elimination) |
| **$k = 24$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k24.lean`](proofs/k24.lean) | **491** | Unconditional exclusion ([PR #158](https://github.com/conjectures-io/conjectures-contribution/pull/158)) |
| **$k = 26$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k26.lean`](proofs/k26.lean) | **890** | Unconditional exclusion (Issue #3: scaled square-completion + 27-window CF lattice elimination) |
| **$k = 28$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k28.lean`](proofs/k28.lean) | **862** | Unconditional exclusion (Issue #4: unscaled square-completion + 9-window CF lattice elimination) |
| **$k = 30$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k30.lean`](proofs/k30.lean) | **909** | Unconditional exclusion (scaled square-completion `S = 2048` + `60750 ∣ 5Q_30(v) - Q_30(u)` + 31-window CF lattice elimination) |
| **$k = 32$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k32.lean`](proofs/k32.lean) | **901** | Unconditional exclusion (unscaled square-completion + `6442450944 ∣ 5Q_32(v) - Q_32(u)` + 3-window CF lattice elimination) |
| **$k = 34$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k34.lean`](proofs/k34.lean) | **915** | Unconditional exclusion (scaled square-completion `S = 32768` + `510 ∣ 5Q_34(v) - Q_34(u)` + 43-window CF lattice elimination) |
| **$k = 38$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k38.lean`](proofs/k38.lean) | **929** | Unconditional exclusion (scaled square-completion `S = 65536` + `38 ∣ 5Q_38(v) - Q_38(u)` + 45-window CF lattice elimination) |
| **$k = 42$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k42.lean`](proofs/k42.lean) | **963** | Unconditional exclusion (scaled square-completion `S = 262144` + `1500282 ∣ 5Q_42(v) - Q_42(u)` + 56-window CF lattice elimination) |
| **$k = 44$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k44.lean`](proofs/k44.lean) | **925** | Unconditional exclusion (unscaled square-completion `S = 1` + `1982464 ∣ 5Q_44(v) - Q_44(u)` + 20-window CF lattice elimination) |
| **$k = 46$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k46.lean`](proofs/k46.lean) | **1,000** | Unconditional exclusion (scaled square-completion `S = 524288` + `46 ∣ 5Q_46(v) - Q_46(u)` + 84-window CF lattice elimination) |
| **$k = 48$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k48.lean`](proofs/k48.lean) | **885** | Unconditional disjoint exclusion (`m ≥ n + 48`, unscaled `S = 1` + `110075314176 ∣ 5Q_48(v) - Q_48(u)` + 26-window CF lattice elimination; notes overlapping `(m, n) = (2, 1)`) |
| **$k = 50$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k50.lean`](proofs/k50.lean) | **984** | Unconditional exclusion (scaled square-completion `S = 4194304` + `6250 ∣ 5Q_50(v) - Q_50(u)` + 81-window CF lattice elimination) |
| **$k = 52$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k52.lean`](proofs/k52.lean) | **960** | Unconditional exclusion (unscaled square-completion `S = 1` + `11075584 ∣ 5Q_52(v) - Q_52(u)` + 28-window CF lattice elimination) |
| **$k = 54$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k54.lean`](proofs/k54.lean) | **987** | Unconditional exclusion (scaled square-completion `S = 8388608` + `39366 ∣ 5Q_54(v) - Q_54(u)` + 84-window CF lattice elimination) |
| **$k = 56$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k56.lean`](proofs/k56.lean) | **937** | Unconditional exclusion (unscaled square-completion `S = 1` + `644513529856 ∣ 5Q_56(v) - Q_56(u)` + 25-window CF lattice elimination) |
| **$k = 58$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k58.lean`](proofs/k58.lean) | **1,095** | Unconditional exclusion (scaled square-completion `S = 33554432` + `870 ∣ 5Q_58(v) - Q_58(u)` + 102-window CF lattice elimination) |
| **$k = 60$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k60.lean`](proofs/k60.lean) | **977** | Unconditional exclusion (unscaled square-completion `S = 1` + `483729408000000 ∣ 5Q_60(v) - Q_60(u)` + 36-window CF lattice elimination) |
| **$k = 62$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k62.lean`](proofs/k62.lean) | **1,111** | Unconditional exclusion (scaled square-completion `S = 67108864` + `1302 ∣ 5Q_62(v) - Q_62(u)` + 106-window CF lattice elimination) |
| **$k = 64$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k64.lean`](proofs/k64.lean) | **1,027** | Unconditional exclusion (unscaled square-completion `S = 1` + `90194313216 ∣ 5Q_64(v) - Q_64(u)` + 42-window CF lattice elimination) |
| **$k = 66$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k66.lean`](proofs/k66.lean) | **1,124** | Unconditional exclusion (scaled square-completion `S = 2147483648` + `66 ∣ 5Q_66(v) - Q_66(u)` + 98-window CF lattice elimination) |
| **$k = 68$** | **Even** | **✅ Proved (Lean 4)** | [`proofs/k68.lean`](proofs/k68.lean) | **1,042** | Unconditional exclusion (unscaled square-completion `S = 1` + `1363673088 ∣ 5Q_68(v) - Q_68(u)` + 45-window CF lattice elimination) |

---

## Summary
- **Total Verified Lean 4 Code:** **46,429 lines** across **54 standalone modules** (uninterrupted closure of all 34 consecutive even $2 \le k \le 68$ plus $k = 3$, extended $0 \le n \le 500$ all-$k$ exclusion, structural/analytic lemmas, sharpened prime-removal bound, $k = 5$ CF exclusion $v > 10^{22}$ & local obstructions, $k = 7$ septic reduction, and unified `master_bridge.lean`).
- **$k = 5$ Descent & Obstruction Status ([`notes/k5_descent_report.md`](notes/k5_descent_report.md)):** Four non-trivial rational points $(\pm 77/24, \pm 53/24)$ and $(\pm 73/26, \mp 47/26)$ on $C : Q_5(u) = 25 Q_5(v)$ (formally certified in `proofs/k5_local_obstruction.lean`) rule out purely local/modular closure; $C$ admits no elliptic quotient over $\mathbb{Q}$, and its unique genus-2 quotient $H : W^2 = 9t^6 + 400t^5 - 1250t^3 + 400t + 5625$ has $\mathrm{rk}(\mathrm{Jac}(H)(\mathbb{Q})) \ge 5$, blocking both classical and quadratic Chabauty.
- **Author:** İbrahim Açıkgöz ([`acikgozibrahim032-hub`](https://github.com/acikgozibrahim032-hub)).
