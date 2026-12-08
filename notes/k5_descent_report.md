# Phase 2 Report: $k = 5$ Étale Cover, 2-Descent & Local Obstruction Analysis (Erdős #686, $N = 25$)

**Target equation:**
$$C : Q_5(u) = 25 \, Q_5(v), \qquad Q_5(x) := x(x - 1)(x + 1)(x - 2)(x + 2) = x^5 - 5x^3 + 4x,$$
with $u = m + 3$, $v = n + 3$, and $v > 10^{22}$ unconditionally proved in [`proofs/k5_cf_exclusion.lean`](../proofs/k5_cf_exclusion.lean).

---

## 1. Local Modular & $p$-Adic Obstructions ($p \le 100$)

### 1.1 Exhaustive Scan of Primes $p \le 100$
Testing $Q_5(u) \equiv 25 \, Q_5(v) \pmod p$ for all primes $p \le 100$:

- **Full-divisibility primes ($p \mid Q_5(u)$ and $p \mid Q_5(v)$ forced):**
  **Only $p \in \{2, 3, 7, 11\}$** (all already formalized in [`proofs/k5_reduction.lean`](../proofs/k5_reduction.lean), giving $231000 \mid Q_5(u)$ and $9240 \mid Q_5(v)$). No new full-divisibility prime exists for $p \le 100$.
- **Unobstructed prime:** $p = 13$ has zero forbidden residues modulo $13$ (and modulo $169$).
- **19 new partial-obstruction primes ($17 \le p \le 97$):** Every prime $17 \le p \le 97$ unconditionally eliminates residue classes of $u \bmod p$ and $v \bmod p$ (all directly formalizable in Lean 4 via `decide +kernel` + `Q5_modEq`). Strongest single-prime filters:

| Prime $p$ | Forbidden $u \bmod p$ | Forbidden $v \bmod p$ | Eliminated fraction ($u$ / $v$) |
| :---: | :--- | :--- | :---: |
| **$17$** | `{3, 5, 12, 14}` (4/17) | `{3, 5, 12, 14}` (4/17) | 23.5% / 23.5% |
| **$19$** | `{3, 6, 8, 11, 13, 16}` (6/19) | `{7, 8, 11, 12}` (4/19) | 31.6% / 21.1% |
| **$23$** | `{4, 6, 10, 13, 17, 19}` (6/23) | `{5, 6, 9, 10, 13, 14, 17, 18}` (8/23) | 26.1% / 34.8% |
| **$29$** | 16/29 residues (`{3,6,7,8,9,10,12,13,16,17,19,20,21,22,23,26}`) | 16/29 residues (`{3,4,5,8,10,11,12,14,15,17,18,19,21,24,25,26}`) | **55.2% / 55.2%** |
| **$31$** | 8/31 residues | 10/31 residues | 25.8% / 32.3% |
| **$37$** | 16/37 residues | 14/37 residues | 43.2% / 37.8% |
| **$53$** | 24/53 residues | 28/53 residues | **45.3% / 52.8%** |
| **$79$** | 36/79 residues | 26/79 residues | **45.6% / 32.9%** |
| **$97$** | 42/97 residues | 34/97 residues | **43.3% / 35.1%** |

- **Exact 2-adic valuation matching ($v_2(Q_5(u)) = v_2(Q_5(v))$):**
  - $v_2(Q_5(x)) = 3 \iff x \equiv 3, 5 \pmod 8$, yielding the exact coupled congruence
    $$u \equiv 3 \text{ or } 5 \pmod 8 \iff v \equiv 3 \text{ or } 5 \pmod 8.$$
  - Modulo $16$, only $160 / 256$ ($62.5\%$) of $(u, v) \bmod 16$ pairs survive.
- **Combined surviving $u$-density** across $\bmod 125$ and all $p \le 100$: **$4.63 \times 10^{-6}$ (1 in 216,162)**.
- **Fundamental local-solubility ceiling:** Because $C(\mathbb{Q})$ contains non-trivial rational points $(\pm 77/24, \pm 53/24)$ and $(\pm 73/26, \mp 47/26)$ (as well as the trivial roots $u, v \in \{0, \pm 1, \pm 2\}$), $C(\mathbb{Q}_p) \neq \emptyset$ for every prime $p$. **No finite congruence modulus can close $k = 5$ unconditionally**, though the new $p \in \{17, 19, 23, 29, 31, \dots\}$ and 2-adic filters are immediately formalizable in Lean 4 and drastically prune any CF search.

---

## 2. 2-Descent, Factor-Matching & Étale Cover Structure

### 2.1 Why Elementary Erdős–Selfridge 2-Descent Does Not Bound Factor Squarefree Parts
On each side, the five consecutive factors $x - 2, x - 1, x, x + 1, x + 2$ have pairwise gcds dividing $12$ (in fact $\gcd(x + i, x + j) \mid |i - j| \in \{1, 2, 3, 4\}$). However, unlike $Q_5(x) = a y^2$, the two-variable equation $Q_5(u) = 25 Q_5(v)$ allows an arbitrary prime $p \ge 7$ to divide both $u + i$ and $v + j$ to an odd power. Writing $g_{ij} = \gcd(u + i, v + j)$ (away from $\{2, 3, 5\}$) yields a $5 \times 5$ matrix of $25$ coupled factors constrained by only $8$ linear difference relations, which does not force individual factors $u + i$ or $v + j$ to have bounded squarefree parts.

Because $25 = 5^2$ is a perfect square, $Q_5(u)$ and $Q_5(v)$ always share the **same** squarefree part $d \in \mathbb{Z}_{>0}$:
$$Q_5(u) = d \, Y_1^2, \qquad Q_5(v) = d \, Y_2^2, \qquad Y_1 = 5 Y_2.$$
However, $d$ is unbounded as $(u, v)$ varies, so this produces the 1-parameter family of genus-2 twists $C_d : Y^2 = d \cdot x(x^2 - 1)(x^2 - 4)$ rather than a single curve.

### 2.2 Complete List of Emerging Genus-1 and Genus-2 Curves / Covers

1. **Unique genus-2 quotient over $\mathbb{Q}$ ($H = C / \langle \sigma \rangle$, $\sigma(u, v) = (-u, -v)$):**
   Setting $t = u/v$ and $s = 1/v^2$ reduces $C$ to $(4t - 100) s^2 + (125 - 5t^3) s + (t^5 - 25) = 0$. Completing the square with $W = 2(4t - 100)s + (125 - 5t^3)$ yields the smooth **genus-2 hyperelliptic curve**:
   $$H : W^2 = f(t) := 9 t^6 + 400 t^5 - 1250 t^3 + 400 t + 5625.$$
   - **Small rational points verified:** $12$ pairs $(t, \pm W)$ with $|a| \le 150$, $1 \le b < 80$:
     $t \in \{-2, -1, 0, 1, 2, 25, -1/2, 1/2, -73/47, 77/53, 125/41, -125/59\}$.
   - **Arithmetic invariants (from [`notes/k5_analysis.md`](k5_analysis.md)):**
     $\mathrm{Gal}(f/\mathbb{Q}) \cong S_6$, $\mathrm{End}_{\overline{\mathbb{Q}}}(\mathrm{Jac}(H)) \cong \mathbb{Z}$, $\mathrm{Jac}(H)(\mathbb{Q})_{\mathrm{tors}} = 0$, and **$\mathrm{rk}(\mathrm{Jac}(H)(\mathbb{Q})) \ge 5$** ($5 \le \mathrm{rk} \le 6$).
   - **Verdict:** **Not rank 0**; both classical Chabauty ($r < 2$) and quadratic Chabauty ($r < 2$) fail decisively.

2. **Genus-1 (elliptic) quotients of $C$ or $H$ over $\mathbb{Q}$:**
   - **None exist over $\mathbb{Q}$ (or $\mathbb{Q}(\zeta_5)$).**
   - $\mathrm{Jac}(C) \sim \mathrm{Jac}(H) \times \mathrm{Prym}(C/H)$, where $\dim \mathrm{Jac}(H) = 2$ is geometrically simple and $\dim \mathrm{Prym}(C/H) = 4$ is irreducible (verified via Frobenius $L$-polynomials at $p \in \{7, 11, 17, 19\}$).
   - Moreover, $H$ is **not bielliptic** over $\mathbb{Q}$: any involution of $\mathbb{P}^1$ preserving the $6$ roots of $f(t)$ would force $\mathrm{Gal}(f/\mathbb{Q}) \subseteq S_2 \wr S_3$ (order $48$), contradicting $\mathrm{Gal}(f/\mathbb{Q}) \cong S_6$ (order $720$).

3. **2-Descent / Étale Covers of $H$ (over number fields):**
   - Because $f(t)$ is irreducible of degree $6$ with Galois group $S_6$, there are **no** nontrivial étale double covers of $H$ defined over $\mathbb{Q}$.
   - Passing to the sextic field $K_6 = \mathbb{Q}(\theta)$ ($f(\theta) = 0$) factors $f(t) = (t - \theta) g_\theta(t)$ ($\deg g_\theta = 5$), producing finitely many **genus-2 hyperelliptic twists over $K_6$**:
     $$H_\delta : Y^2 = \delta \, g_\theta(t), \qquad \delta \in K_6^\times / (K_6^\times)^2 \text{ unramified outside } S.$$
   - Obtaining a **genus-1 (elliptic) cover** of $H$ via a $(2, 4)$ or $(3, 3)$ splitting of $f(t)$ requires passing to the **degree-15** quadratic-pair resolvent field $K_{15}$ (giving $Y^2 = \delta q_4(t)$) or the **degree-10** cubic-split resolvent field $K_{10}$ (giving $Y^2 = \delta c_3(t)$). Both are high-degree number fields ($[K : \mathbb{Q}] \in \{6, 10, 15\}$) with large discriminants, making elliptic Chabauty / Mordell–Weil sieve computations over $K_{10}$ or $K_{15}$ a major computer-algebra undertaking (Magma/PARI) rather than a rank-0 $\mathbb{Q}$-curve shortcut.

---

## 3. Recommended Next Steps

1. **Immediate Lean 4 win (clean, zero-risk):** Formalize the strongest new local obstructions ($p = 17, 19, 23, 29$ plus the exact 2-adic equivalence $u \equiv 3, 5 \pmod 8 \iff v \equiv 3, 5 \pmod 8$) in `proofs/k5_reduction.lean` (or a small companion module `proofs/k5_local_obstructions.lean`) to cut surviving $u$-residues by another order of magnitude.
2. **Longer-term arithmetic-geometry frontier for unconditional $k = 5$ closure:** Because neither $C$ nor $H$ admits a rank-0 elliptic or genus-2 quotient over $\mathbb{Q}$, unconditional finiteness/enumeration of $C(\mathbb{Z})$ requires either (i) **elliptic curve Chabauty** over the degree-10/15 resolvent fields $K_{10}, K_{15}$ (in Magma) to test whether any twist $Y^2 = \delta c_3(t)$ has $\mathrm{rk}(E_\delta(K_{10})) < [K_{10}:\mathbb{Q}] = 10$, or (ii) **Mordell–Weil sieving on the genus-2 covers $H_\delta / K_6$** combined with the already-proved CF bound $v > 10^{22}$ (and Python-verified $v > 2.76 \times 10^{200}$).
