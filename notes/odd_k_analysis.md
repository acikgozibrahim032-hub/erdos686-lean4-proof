# Quantitative Hypergeometric Padé & Bennett Analysis for Odd $k \ge 5$ (Erdős #686, $N = 25$)

**Status:** Companion quantitative report to [`notes/k5_analysis.md`](k5_analysis.md) and [`proofs/general_odd_k.lean`](../proofs/general_odd_k.lean). Summarizes an exhaustive Bennett (1997) / Rickert / Chudnovsky hypergeometric Padé probe across continued-fraction convergents up to $q \le 10^{15}$ (plus all small coprime pairs $q \le 80$) for $k = 5, 7, 9$, benchmarked against the proved $k = 3$ baseline ([`proofs/k3.lean`](../proofs/k3.lean)).

Per repository integrity standards, because no valid effective irrationality measure $\mu_{\mathrm{eff}}(25^{1/k}) < 2$ (nor even Padé convergence $Q > 1$) exists for $k \in \{5, 7, 9\}$, no speculative or `sorry`-containing `proofs/k5.lean` or `proofs/k7.lean` file was created; instead, all unconditional universal odd-$k$ Diophantine, ratio, and $5$-adic theorems are formalized cleanly in [`proofs/general_odd_k.lean`](../proofs/general_odd_k.lean).

---

## 1. Hypergeometric Padé Parameter Framework

For $N \in \{5, 25\}$, odd degree $k \ge 3$, and any coprime rational approximation $p / q \approx N^{1/k}$, set:
$$A := p^k, \qquad B := N q^k, \qquad g := \gcd(A, B), \qquad M := \max(A/g, B/g), \qquad m := \min(A/g, B/g),$$
$$C := M - m, \qquad |\delta| := \frac{C}{M} = \left|1 - \frac{m}{M}\right|.$$

In the Type-$(n, n)$ diagonal Padé / hypergeometric approximants to $(1 - z)^{1/k}$ evaluated at $z = C / M$, the raw asymptotic denominator growth rate is
$$\mu_k := k \prod_{p \mid k} p^{1 / (p - 1)} \qquad \left(\mu_3 = 3^{3/2} \approx 5.1962,\quad \mu_5 = 5^{5/4} \approx 7.4767,\quad \mu_7 = 7^{7/6} \approx 9.6816,\quad \mu_9 = 3^{5/2} \approx 15.5885\right).$$

When a prime $p \mid k$ with $p^s \parallel k$ also divides $C$ with $p^e \parallel C$, the factor $z^j = (C/M)^j$ cancels up to $p^{e j}$ from the denominator of the $j$-th hypergeometric coefficient, reducing the effective denominator growth rate to:
$$\mu_d(C) := \prod_{p \mid k} p^{\max\!\left(0,\; s + \frac{1}{p - 1} - e\right)}.$$

The Bennett–Chudnovsky growth and convergence parameters are then:
$$Q_{\mathrm{inv}} := (\sqrt{M} - \sqrt{m})^2 \, \mu_d(C) = \left(\frac{C}{\sqrt{M} + \sqrt{m}}\right)^2 \mu_d(C), \qquad Q := Q_{\mathrm{inv}}^{-1}, \qquad E := (\sqrt{M} + \sqrt{m})^2 \, \mu_d(C).$$

Padé convergence requires **$Q > 1$** (equivalently $Q_{\mathrm{inv}} < 1$), in which case the resulting effective irrationality measure is
$$\mu_{\mathrm{eff}} = 1 + \frac{\log E}{\log Q}.$$

---

## 2. Computational Probe Results ($q \le 10^{15}$ and Small Coprime Pairs $q \le 80$)

### 2.1 Verified Baseline: $k = 3$ ($25^{1/3}$, proved in [`proofs/k3.lean`](../proofs/k3.lean))

| Candidate | $p / q$ | $C = M - m$ | $|\delta| = C/M$ | $v_3(C)$ | $\mu_d$ | $Q_{\mathrm{inv}}$ | $Q$ | $\mu_{\mathrm{eff}}$ |
| :--- | :--- | ---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $c_{20}$ (used in `k3.lean`) | `700728535 / 239645788` | `402657` | `2.926e-20` | `1` | `1.7321` | `5.101e-15` | `1.960e+14` | **`2.8177 < 3`** |
| $c_{28}$ | `1605847005416726 / 549191950661081` | `6116069318355849` | `1.477e-30` | `1` | `1.7321` | `3.911e-15` | `2.557e+14` | `4.2245` |

### 2.2 Target $k = 5$: $25^{1/5}$ and $5^{1/5}$ (29 and 38 convergents up to $q \le 10^{15}$)

For $25^{1/5}$ and $5^{1/5}$, **$v_5(C) = 0$ identically** for every coprime pair $(p, q)$ (since $5 \nmid p \implies 5 \nmid A, 5 \mid B \implies 5 \nmid C$, while $5 \mid p \implies g = 25$ (or $5$), $5 \mid A/g$, $5 \nmid B/g \implies 5 \nmid C$). Thus $\mu_d = 5^{5/4} \approx 7.476744$ always.

| Target | Candidate | $p / q$ | $C = M - m$ | $|\delta|$ | $v_5(C)$ | $\mu_d$ | $Q_{\mathrm{inv}}$ | $Q$ | Status |
| :--- | :--- | :--- | ---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $25^{1/5}$ | $c_1$ (global min) | `2 / 1` | `7` | `2.188e-1` | `0` | `7.4767` | **`3.2259`** | `0.3100` | Diverges ($Q < 1$) |
| $25^{1/5}$ | $c_3$ | `40 / 21` | `11899` | `2.905e-3` | `0` | `7.4767` | `64.706` | `0.0155` | Diverges ($Q < 1$) |
| $25^{1/5}$ | $c_7$ | `573 / 301` | `88636568` | `1.435e-6` | `0` | `7.4767` | `237.74` | `0.0042` | Diverges ($Q < 1$) |
| $25^{1/5}$ | sharp check | `19 / 10` | `23901` | `9.560e-3` | `0` | `7.4767` | `429.17` | `0.0023` | Diverges ($Q < 1$) |
| $5^{1/5}$ | $c_0$ (global min) | `1 / 1` | `4` | `8.000e-1` | `0` | `7.4767` | **`11.423`** | `0.0875` | Diverges ($Q < 1$) |
| $5^{1/5}$ | $c_2$ | `4 / 3` | `191` | `1.572e-1` | `0` | `7.4767` | `61.022` | `0.0164` | Diverges ($Q < 1$) |

### 2.3 Target $k = 7$: $25^{1/7}$ and $5^{1/7}$ (27 and 29 convergents up to $q \le 10^{15}$)

Unlike $k = 5$, $\gcd(7, 5) = 1$ allows $7$-adic cancellation ($v_7(C) \ge 1$), reducing $\mu_d$ from $7^{7/6} \approx 9.6816$ down to $7^{1/6} \approx 1.3831$ (or $1$ if $49 \mid C$). Even with this cancellation, the growth of $C^2 / (4 M) \asymp q^3$ overwhelms $\mu_d$:

| Target | Candidate | $p / q$ | $C = M - m$ | $|\delta|$ | $v_7(C)$ | $\mu_d$ | $Q_{\mathrm{inv}}$ | $Q$ | Status |
| :--- | :--- | :--- | ---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $25^{1/7}$ | small (global min) | `5 / 3` | `938` | `3.002e-1` | `1` | `1.3831` | **`115.45`** | `0.0087` | Diverges ($Q < 1$) |
| $25^{1/7}$ | $c_0$ | `1 / 1` | `24` | `9.600e-1` | `0` | `9.6816` | `154.91` | `0.0065` | Diverges ($Q < 1$) |
| $25^{1/7}$ | $c_2$ | `3 / 2` | `1013` | `3.166e-1` | `0` | `9.6816` | `930.42` | `0.0011` | Diverges ($Q < 1$) |
| $25^{1/7}$ | $c_4$ | `19 / 12` | `1923461` | `2.147e-3` | `0` | `9.6816` | `10007` | `9.99e-5` | Diverges ($Q < 1$) |
| $5^{1/7}$ | $c_0$ (global min) | `1 / 1` | `4` | `8.000e-1` | `0` | `9.6816` | **`14.792`** | `0.0676` | Diverges ($Q < 1$) |
| $5^{1/7}$ | $c_2$ | `5 / 4` | `759` | `4.633e-2` | `0` | `9.6816` | `87.135` | `0.0115` | Diverges ($Q < 1$) |

### 2.4 Target $k = 9$: $25^{1/9}$ (28 convergents up to $q \le 10^{15}$)

| Target | Candidate | $p / q$ | $C = M - m$ | $|\delta|$ | $v_3(C)$ | $\mu_d$ | $Q_{\mathrm{inv}}$ | $Q$ | Status |
| :--- | :--- | :--- | ---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $25^{1/9}$ | $c_0$ (global min) | `1 / 1` | `24` | `9.600e-1` | `1` | `5.1962` | **`83.138`** | `0.0120` | Diverges ($Q < 1$) |
| $25^{1/9}$ | $c_2$ | `10 / 7` | `353607` | `8.763e-3` | `1` | `5.1962` | `4042.9` | `2.47e-4` | Diverges ($Q < 1$) |

---

## 3. Structural Explanation of the Two Barriers for Odd $k \ge 5$

1. **Hypergeometric Divergence Scaling ($k \ge 5$ vs. $k = 3$):**
   For a continued-fraction convergent $p/q$ with next partial quotient $a_{\mathrm{next}}$, $|p/q - N^{1/k}| \asymp (a_{\mathrm{next}} q^2)^{-1}$, so $M \asymp q^k$ and $C \asymp q^{k - 2} / a_{\mathrm{next}}$. Consequently:
   $$Q_{\mathrm{inv}} \asymp \frac{C^2}{4 M} \mu_d \asymp \frac{q^{k - 4}}{4 a_{\mathrm{next}}^2} \mu_d.$$
   - At **$k = 3$**, $q^{k - 4} = q^{-1} \to 0$, so sufficiently deep convergents automatically yield $Q_{\mathrm{inv}} \ll 1$ and $\mu_{\mathrm{eff}} < 3$.
   - At **$k \ge 5$**, $q^{k - 4} \ge q^{+1}$ **grows polynomially with $q$** ($q^{+1}$ for $k = 5$, $q^{+3}$ for $k = 7$, $q^{+5}$ for $k = 9$). Making $Q_{\mathrm{inv}} < 1$ would require an anomalously gigantic partial quotient $a_{\mathrm{next}} \gg q^{(k - 4)/2}$.

2. **The Fundamental Dirichlet / Roth Approximation Ceiling ($\beta = 2 \le \mu(\alpha)$):**
   Even if a convergent yielded $Q > 1$, every Padé construction satisfies
   $$\frac{E}{Q} = (M - m)^2 \, \mu_d^2 \ge \mu_d^2 > 1 \implies \mu_{\mathrm{eff}} = 1 + \frac{\log E}{\log Q} > 2,$$
   consistent with Dirichlet's theorem ($\mu(\alpha) \ge 2$ for every irrational $\alpha$). Meanwhile, as formally proved in [`proofs/general_odd_k.lean`](../proofs/general_odd_k.lean) (`odd_k_diophantine_approx_rat` and `k5_sharp_diophantine_bound`), the equation $P_{\mathrm{odd}}(r, x) = 25 P_{\mathrm{odd}}(r, y)$ for any odd $k = 2r + 1 \ge 5$ yields an $O(1 / y^2)$ rational approximation:
   $$\left|\left(\frac{x}{y}\right)^{2r+1} - 25\right| \le \frac{C(r)}{y^2} \qquad \left(\text{and } 0 < 25 y^5 - x^5 < 91 y^3 \text{ for } k = 5\right).$$
   Because the second leading term $-S_1(r) x^{2r-1}$ prevents $D = \gcd(x, y)$ descent from eliminating the degree-$(2r - 1)$ term (unlike $k = 3$, where $x^3 - x = 25(y^3 - y)$ drops directly to degree $1$ and upgrades $\beta = 2 \to 3$), **no** effective irrationality measure $\mu_{\mathrm{eff}}(25^{1/k}) > 2$ can by itself bound $y$ for odd $k \ge 5$.

---

## 4. What Is Unconditionally Proved in Lean 4 (`proofs/general_odd_k.lean`)

Despite the Padé divergence barrier for closing $k = 5, 7, \dots$, [`proofs/general_odd_k.lean`](../proofs/general_odd_k.lean) establishes the full universal odd-$k$ structural, Diophantine, and $5$-adic toolkit in Lean 4 with 0 `sorry` and strictly standard axioms `[propext, Classical.choice, Quot.sound]`:

- Exact symmetric midpoint reduction `midpoint_prod_odd` & `odd_k_iff_P_odd` for all odd $k = 2r + 1 \ge 3$.
- Exact sum-of-squares identity `six_mul_S1` and pure-integer Bernoulli/Weierstrass sandwich `P_odd_ge_sub_S1` & `P_odd_le_sub_pow`.
- Universal linear ratio bounds `odd_k_x_lt_three_y` ($x < 3y$ for all odd $k \ge 3$) and `odd_k_x_lt_two_y` ($x < 2y$ for all odd $k \ge 5$).
- Universal effective $O(1/y^2)$ Diophantine inequalities `odd_k_thue_bound`, `odd_k_diophantine_approx`, and `odd_k_diophantine_approx_rat`.
- Universal $5$-adic shift `odd_k_five_valuation`, universal divisibility obstruction `odd_k_exists_dvd_25` ($\exists i, 25 \mid m + i$ for every odd $k \ge 3$), and the exact $k = 5$ modular law `k5_five_adic_structure` (unique multiple of $5$ in $[m + 1, m + 5]$ is divisible by $125$).
- Sharp $k = 5$ instantiation `k5_sharp_diophantine_bound`: $y \ge 23$, $19 y < 10 x$, $x < 2 y$, $0 < 25 y^5 - x^5 < 91 y^3$, and unique $125 \mid (m + i)$.
