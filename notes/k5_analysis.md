# Technical Analysis of the Odd Case $k = 5$ for Erdős Problem #686 ($N = 25$)

**Status:** Genuine theoretical obstruction to an unconditional elementary / Padé / Chabauty closure. Per repository integrity standards, no partial or `sorry`-containing `proofs/k5.lean` file was created.

---

## 1. Problem Formulation & Asymptotic Laurent Expansion

With midpoint coordinates $u = m + 3$ and $v = n + 3$ ($u \ge v + 5 \ge 8$), the $k = 5$ case of Erdős Problem #686 ($N = 25$),

$$\prod_{i=1}^{5} (m + i) = 25 \prod_{i=1}^{5} (n + i) \qquad (m \ge n + 5),$$

is equivalent to integral points $(u, v) \in \mathbb{Z}^2$ ($u \ge v + 5 \ge 8$) on the smooth projective curve of genus $g = 6$:

$$C : P_5(u) = 25 \, P_5(v), \qquad P_5(x) := x(x^2 - 1)(x^2 - 4) = x^5 - 5x^3 + 4x.$$

Let $\alpha := 25^{1/5} = 5^{2/5} = 1.903653938715878489896\ldots$ Expanding $u$ as a Laurent series in $v^{-1}$ along $C$ at infinity yields:

$$u = \alpha v + \left(\frac{1}{\alpha} - \alpha\right) \frac{1}{v} + \left(-\frac{6}{5}\alpha + \frac{1}{125}\alpha^2 + \frac{1}{25}\alpha^4\right)\frac{1}{v^3} + O\!\left(\frac{1}{v^5}\right),$$

where $\alpha - \alpha^{-1} = 1.3783483790\ldots > 0$. In particular, for every integer solution with $v \ge 5$,

$$0 < \alpha v - u < \frac{1.5}{v}, \qquad \left|\frac{u}{v} - 25^{1/5}\right| = \frac{\alpha - \alpha^{-1}}{v^2} + O\!\left(\frac{1}{v^4}\right) \asymp \frac{1.37835}{v^2}.$$

---

## 2. Barrier 1 — The Fundamental Approximation Exponent Ceiling ($\beta = 2 \le \mu(\alpha)$)

### 2.1 Why the `k = 3` Thue–Padé Strategy and Even-$k$ Runge Method Both Fail

1. **Contrast with $k = 3$ (`proofs/k3.lean`):**
   For $k = 3$, $x^3 - x = 25(y^3 - y)$ has only two homogeneous components (degrees $3$ and $1$). Dividing by $D = \gcd(x, y)$ ($x = D x_1$, $y = D y_1$, $\gcd(x_1, y_1) = 1$) forces
   $$D^2 (25 y_1^3 - x_1^3) = 25 y_1 - x_1 \implies d := 25 y_1^3 - x_1^3 \mid 15600,$$
   reducing the equation to finitely many **Thue equations** of degree $3$ and upgrading the approximation exponent from $2$ to **$\beta = 3 > 2$** ($|x_1 / y_1 - 25^{1/3}| \le C / y_1^3$). Because $\mu_{\mathrm{eff}}(25^{1/3}) \approx 2.817710 < 3$, Padé approximants unconditionally bound $y_1$.

2. **Failure of $D$-descent for $k = 5$:**
   Writing $u = D u_1$, $v = D v_1$ ($\gcd(u_1, v_1) = 1$) yields
   $$D^4 (25 v_1^5 - u_1^5) - 5 D^2 (25 v_1^3 - u_1^3) + 4 (25 v_1 - u_1) = 0.$$
   When $D = O(1)$ (which has no local obstruction modulo any prime power), the middle term forces $25 v_1^5 - u_1^5 = \Theta(v_1^3 / D^2)$ rather than $O(1)$. No Thue equation is obtained, and the approximation exponent remains stuck at **$\beta = 2$**.

3. **Failure of Runge's method (contrast with even $k = 2r$):**
   For even $k = 2r$ (`k6`, `k14`, `k16`, `k18`, `k20`, `k22`, `k24`), $\sqrt{25} = 5 \in \mathbb{Q}$ splits $P_{2r}(u) - 25 P_{2r}(v) = 0$ into two conjugate branches $Q_r(u) \approx \pm 5 Q_r(v)$ over $\mathbb{Q}$, satisfying **Runge's condition** and producing integer gap decay $|5 Q_r(v) - Q_r(u)| = O(v^{-1})$ or $O(v^{-2})$. For odd $k = 5$, the top homogeneous form $u^5 - 25 v^5$ is **irreducible over $\mathbb{Q}$**, giving a single degree-$5$ Galois orbit of places at infinity; Runge's condition fails.

4. **No higher-degree polynomial transformation on $C$ beats $\beta = 2$:**
   Since $\mathbb{Q}(5^{1/5})$ has prime degree $5$, every irrational $\beta \in \mathbb{Q}(5^{1/5}) \setminus \mathbb{Q}$ has degree $5$ over $\mathbb{Q}$. For any pair of polynomials $A(u, v), B(u, v) \in \mathbb{Q}[u, v]$ of total degree $d$ on $C$ (preserving parity under $\sigma(u, v) = (-u, -v)$), vanishing of the first $k$ Laurent terms in $t = v^{-2}$ of $A(u, v) - \beta B(u, v)$ imposes $5k$ rational linear equations on $2 \dim H^0(\cdot) \approx 10 d$ (for even $d = 2m$, $10m - 2$) coefficients, restricting $2k/d \le 2$. Direct exact linear algebra over $\mathbb{Q}$ on the Puiseux expansion of $C$ confirms the exact maximum exponent $\beta$ in $|A(u, v)/B(u, v) - \alpha^r| = O(B^{-\beta})$ for $d = 1, 2, 3, 4$:

   | Target $\alpha^r = 25^{r/5}$ | $d = 1$ | $d = 2$ | $d = 3$ | $d = 4$ |
   | :--- | :---: | :---: | :---: | :---: |
   | $\alpha = 25^{1/5}$ | `2.000` ($u/v$) | `1.000` | `1.333` | `1.500` |
   | $\alpha^2 = 25^{2/5}$ | `0.000` | `2.000` ($(u^2-2)/(v^2-2)$) | `1.333` | `1.500` |
   | $\alpha^3 = 25^{3/5}$ | `0.000` | `2.000` | `1.333` | `1.500` |
   | $\alpha^4 = 25^{4/5}$ | `2.000` ($25v/u$) | `1.000` | `1.333` | `1.500` |

   Even the near-5th-power identity $P_5(x)^2 - (x^2 - 2)^5 = -7x^6 + O(x^4)$ gives $|(u^2 - 2)/(v^2 - 2) - 25^{2/5}| \asymp 1/(v^2 - 2)^2$, which is still **$\beta = 2$** in the denominator $Y = v^2 - 2$.

5. **Dirichlet / Roth ceiling:**
   By Dirichlet's Approximation Theorem, every irrational number $\alpha$ satisfies $\mu(\alpha) \ge 2$ (and $\mu(25^{1/5}) = 2$ by Roth's theorem). Consequently, **no effective irrationality measure** $\mu_{\mathrm{eff}}(25^{1/5}) > 2$ (whether from Padé, Bennett, Rickert, Thue–Siegel, or Baker) can ever derive an upper bound on $v$ from an $O(v^{-2})$ rational approximation alone.

---

## 3. Barrier 2 — Exact Padé / Hypergeometric Divergence for $25^{1/5}$ Itself

Even independently of Barrier 1 (e.g., for testing whether classical Padé approximants yield any $\mu_{\mathrm{eff}}(25^{1/5}) < 5$ as in `proofs/k3.lean`), the Type-$(n, n)$ Padé approximants

$$P_n(z) = \binom{2n}{n}{}_2F_1\!\left(-n, -n - \frac{s}{5}; -2n; z\right), \qquad Q_n(z) = \binom{2n}{n}{}_2F_1\!\left(-n, -n + \frac{s}{5}; -2n; z\right)$$

to $(1 - z)^{s/5}$ ($s \in \{1, 2\}$) fail to converge at **every** continued-fraction convergent of $25^{1/5}$:

1. **Exact $5$-adic denominator growth:** Verified symbolically for $n = 1, \dots, 20$ ($s \in \{1, 2\}$), the denominator clearing factor is strictly a power of $5$,
   $$D_n = 5^{n + v_5(n!)} \quad (\text{e.g., } D_{20} = 5^{24}), \qquad \mu_5 := \lim_{n \to \infty} D_n^{1/n} = 5^{5/4} \approx 7.4767439.$$

2. **Universal zero $5$-adic cancellation ($v_5(C) = 0$):**
   For any coprime integers $p, q \ge 1$, let $A = p^5$, $B = 25 q^5$, $g = \gcd(A, B)$, $M = \max(A/g, B/g)$, $m = \min(A/g, B/g)$, and $C = M - m$:
   - If $5 \nmid p$: $g = 1$, $5 \nmid A$, $5 \mid B \implies 5 \nmid C$.
   - If $5 \mid p$: write $p = 5 p_1$ ($5 \nmid q$); then $g = 25$, $A/g = 125 p_1^5 \equiv 0 \pmod 5$, $B/g = q^5 \not\equiv 0 \pmod 5 \implies 5 \nmid C$.

   Thus $v_5(C) = 0$ **identically** for every coprime pair $(p, q)$ (unlike $k = 3$, where $\gcd(3, 5) = 1$ permitted $3 \parallel C$ and reduced $\mu_3 = 3^{3/2}$ by a factor of $3$ to $\sqrt{3}$).

3. **Degree-$5$ convergence scaling failure:**
   Padé convergence requires
   $$Q_{\mathrm{inv}} := (\sqrt{M} - \sqrt{m})^2 \cdot \mu_5 = \left(\frac{C}{\sqrt{M} + \sqrt{m}}\right)^2 \cdot 5^{5/4} < 1.$$
   For a convergent $p/q$ of a degree-$d$ algebraic number, $M \asymp q^d$ and $C \asymp q^{d-2} / a_{\mathrm{next}}$, so $C^2 / (4 M) \asymp q^{d - 4} / (4 a_{\mathrm{next}}^2)$. While $d = 3$ decays as $q^{-1} \to 0$, at $d = 5$ this **grows** as $q^{+1} / (4 a_{\mathrm{next}}^2)$, requiring $a_{\mathrm{next}} \gg q^{3/2}$.

4. **Exhaustive check of convergents:**
   - Across all **206 continued-fraction convergents** of $25^{1/5}$ up to $q_{205} \approx 1.70 \times 10^{101}$ (and all coprime pairs $q \le 5000$), **zero** pairs satisfy $Q_{\mathrm{inv}} < 1$.
   - The global minimum is attained at $(p, q) = (2, 1)$ ($2^5 = 32$, $25 \cdot 1^5 = 25$, $C = 7$):
     $$Q_{\mathrm{inv}}(2, 1) = (\sqrt{32} - 5)^2 \cdot 5^{5/4} \approx 3.225897 > 1 \qquad (\log Q_{\mathrm{inv}} \approx +1.17121).$$
   - The same failure holds for $5^{1/5}$ ($\min Q_{\mathrm{inv}} \approx 61.022$ at $4/3$), $5^{3/5}$ ($\min Q_{\mathrm{inv}} \approx 3.226$ at $5/2$), and $5^{4/5}$ ($\min Q_{\mathrm{inv}} \approx 88.487$ at $29/8$).

---

## 4. Barrier 3 — Arithmetic-Geometric, Chabauty–Coleman, and Baker Obstructions

Summarizing the companion PARI/GP & C++ computations from `erdos686_n25/phase7` and `phase8`:

1. **No local obstructions:** $C(\mathbb{Q})$ contains four non-trivial rational points $(\pm 77/24, \pm 53/24)$ and $(\pm 73/26, \mp 47/26)$ (from overlapping shifts), guaranteeing coprime solutions modulo every prime power.
2. **Genus-$2$ quotient $H = C / \langle \sigma \rangle$ fails both classical and quadratic Chabauty:**
   In $\sigma$-invariant coordinates $u = x/y$, $v = y^2$, completing the square gives the smooth genus-$2$ hyperelliptic curve
   $$H : W^2 = f(u) := 9u^6 + 400u^5 - 1250u^3 + 400u + 5625,$$
   with $\mathrm{Gal}(f/\mathbb{Q}) \cong S_6$, $\mathrm{End}_{\overline{\mathbb{Q}}}(\mathrm{Jac}(H)) \cong \mathbb{Z}$ (Picard number $\rho = 1$), $\mathrm{Jac}(H)(\mathbb{Q})_{\mathrm{tors}} = 0$, and GRH-free unconditional rank
   $$\mathrm{rk}(\mathrm{Jac}(H)(\mathbb{Q})) \ge 5 \qquad (5 \le \mathrm{rk} \le 6 \text{ via fake } 2\text{-Selmer}).$$
   Since classical Chabauty requires $r < g = 2$ and quadratic Chabauty requires $r < g + \rho - 1 = 2$, both fail decisively ($5 \not< 2$).
3. **No lower-dimensional abelian quotients:** Frobenius $L$-polynomials at $p \in \{7, 11, 17, 19\}$ show $\mathrm{Prym}(C/H)$ is irreducible of dimension $4$ with full Weyl Galois group $[2^4]S_4$ even over $\mathbb{Q}(\zeta_5)$ (where $11$ splits completely), ruling out any elliptic-curve or abelian-surface quotient of $C$ over $\mathbb{Q}$ or $\mathbb{Q}(\zeta_5)$.
4. **Baker / Bilu–Tichy ineffectiveness:**
   - Baker's method for hyperelliptic curves bounds *integral* points $(u, W) \in \mathbb{Z}^2$ on $H$, whereas integral points $(x, y) \in \mathbb{Z}^2$ on $C$ map to *rational* points $u = x/y \in H(\mathbb{Q})$ with unbounded denominator $y$ (and non-integral rational points on $H(\mathbb{Q})$ exist up to height $227$).
   - Bilu–Tichy (2000) proves that $P_5(x) = 25 P_5(y)$ has only finitely many integer solutions, but via **Siegel's theorem / Faltings' theorem**, which are ineffective.

---

## 5. Exhaustive Finite Verification Bound Reached ($0 \le n \le 10^{200}$)

Although an unconditional asymptotic upper bound $v \le V_{\max}$ remains open, the continued-fraction lattice elimination technique developed in [`proofs/k22.lean`](../proofs/k22.lean) extends the finite search for $k = 5$ dramatically beyond direct brute force:

- For all $v \ge 5$, $P_5(u) = 25 P_5(v)$ implies $0 < \alpha v - u < 1.5 / v$.
- On every consecutive convergent interval $v \in [q_k, q_{k+1}]$ of $\alpha = 25^{1/5}$, the integer $b := q_k u - p_k v$ satisfies $-2 \le b \le 0$ (checked conservatively over $b \in \{-3, -2, -1, 0, 1\}$), leaving only $O(a_{k+1})$ lattice candidates $(u, v) = A(p_k, q_k) + B(p_{k+1}, q_{k+1})$ per interval.
- **Result:**
  - Direct verification for $3 \le v < 100$: **0 solutions**.
  - Exhaustive continued-fraction lattice sweep across the first **391 convergents** of $25^{1/5}$, covering all $31 = q_4 \le v \le q_{390} \approx 2.76 \times 10^{200}$ (`59,057` total lattice points evaluated in exact arbitrary-precision integer arithmetic): **0 solutions** (extending the prior Phase 7 C++ bound $n \le 10^{11}$ by **189 orders of magnitude**).
  - Closest near-miss up to $v \le 10^{101}$: $v \approx 1.70 \times 10^{101}$ (`rel_err = 1.479e-202`).

Whenever an unconditional effective upper bound $v \le V_{\max}$ is established for $C$ (e.g., via Chabauty–Coleman on an étale cover of $C$ whose Prym rank drops below its dimension, or an effective Siegel/Faltings method for variable-separated genus-$6$ curves), the finite range $v \le V_{\max}$ can be formalized directly in Lean 4 with zero `sorry` and zero `native_decide` using the exact `checkChain` architecture from [`proofs/k22.lean`](../proofs/k22.lean).
