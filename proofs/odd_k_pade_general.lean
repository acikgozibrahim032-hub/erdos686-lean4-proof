import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Parametric Padé / Euler Beta-Integral Remainder for `(1 - z)^(2 / k)` (All Odd `k = 2*r + 1 ≥ 3`)

Generalizes the Padé / hypergeometric / Euler Beta-integral machinery of `proofs/k3.lean`
from `k = 3` (`(1 - z)^(1/3)`) to arbitrary real exponent `β ∈ (0, 1)` and specifically to
`(1 - z)^(2 / k)` for arbitrary odd `k = 2 * r + 1 ≥ 3` (`r ≥ 1`).

## Main Results
1. **Discrete 3-Term Recurrence & Wronskian Non-Vanishing (All `β ∈ (0, 1)` & Odd `k ≥ 3`):**
   * `Xtilde_rec`: Exact 3-term hypergeometric recurrence via creative telescoping.
   * `Wtilde_ne_zero`, `Wtilde_neg_of_pos`, `Ppoly_Qpoly_det_ne_zero`: Non-vanishing (and sign)
     of the Padé Wronskian determinant for all `n` and `z ≠ 0`.
   * `odd_k_wronskian_ne_zero`, `odd_k_wronskian_neg`: Specialization to `β = 2 / k` for odd `k ≥ 3`.
2. **Exact Euler Beta-Integral Remainder `R_n(k, z)` & Positivity / Bounds on `(0, 1)`:**
   * `Erem_eq_Ppoly_sub_Qpoly` & `R_k_eq_P_k_sub_Q_k`:
     `R_k k n z = P_k k n z - (1 - z) ^ (2 / k) * Q_k k n z`.
   * `Erem_pos` & `R_k_pos`: Strict positivity `0 < R_k k n z` for all `z ∈ (0, 1)`.
   * `Erem_bounds` & `R_k_bounds`: Explicit two-sided bounds on `(0, 1)`:
     `0 < R_k k n z ≤ (2 / k) * z ^ (2 * n + 1) / (4 ^ n * (1 - z) ^ (n + 1))`.
3. **Degree, Archimedean Magnitude, and Odd-`k` Denominator Clearing:**
   * `Ppoly_eq_sum`, `Qpoly_eq_sum`, `Pcoeff_leading_ne_zero`, `Qcoeff_leading_ne_zero`:
     Exact degree-`n` polynomial expansions with explicit non-zero leading coefficients.
   * `Ppoly_abs_le`, `Qpoly_abs_le`, `P_k_abs_le`, `Q_k_abs_le`:
     `|P_k k n z| ≤ 4 ^ n * (1 + |z|) ^ (n + 1)` and `|Q_k k n z| ≤ 4 ^ n * (1 + |z|) ^ n`.
   * `prime_sub_one_mul_padicVal_factorial_le`, `factorial_dvd_odd_k_pow_mul_prod`:
     General Legendre + composite-`k` Bézout clearing for arbitrary odd `k ≥ 3` (prime or composite).
   * `exists_int_odd_k_pow_mul_gbinom`, `exists_int_P_k_at_rat`, `exists_int_Q_k_at_rat`,
     `exists_int_P_k_at_k_mul_rat`, `exists_int_Q_k_at_k_mul_rat`:
     Explicit integer denominator bounds `k ^ (n / 2) * (k * B) ^ n` (or `k ^ (n / 2) * B ^ n`
     when `k ∣ A`) clearing all denominators of `P_k k n (A / B)` and `Q_k k n (A / B)`.
-/

namespace Contribution.Erdos686OddKPade

/-! ## 1. Falling Factorials, Padé Polynomials, and Discrete Recurrence (General `β ∈ (0, 1)`) -/

noncomputable def fall (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => fall x j * (x - (j : ℝ))

noncomputable def gbinom (x : ℝ) (j : ℕ) : ℝ :=
  fall x j / (j.factorial : ℝ)

noncomputable def cRatio (m j : ℕ) : ℝ :=
  (Nat.choose (2 * m - j) m : ℝ) / (Nat.choose (2 * m) m : ℝ)

noncomputable def padeTerm (n j : ℕ) (β z : ℝ) : ℝ :=
  if j ≤ n then gbinom ((n : ℝ) + β) j * cRatio n j * (-z) ^ j else 0

noncomputable def Xtilde (n : ℕ) (β z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), padeTerm n j β z

noncomputable def Ptilde (β : ℝ) (n : ℕ) (z : ℝ) : ℝ := Xtilde n β z

noncomputable def Qtilde (β : ℝ) (n : ℕ) (z : ℝ) : ℝ := Xtilde n (-β) z

noncomputable def Ppoly (β : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  (Nat.choose (2 * n) n : ℝ) * Ptilde β n z

noncomputable def Qpoly (β : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  (Nat.choose (2 * n) n : ℝ) * Qtilde β n z

private lemma choose_2n_n_pos (n : ℕ) : 0 < (Nat.choose (2 * n) n : ℝ) := by
  exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * n)

lemma int_add_beta_ne_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (j : ℤ) :
    (j : ℝ) + β ≠ 0 := by
  intro h
  have h1 : (-1 : ℝ) < (j : ℝ) := by linarith
  have h2 : (j : ℝ) < 0 := by linarith
  have hj1 : (-1 : ℤ) < j := by exact_mod_cast h1
  have hj2 : j < 0 := by exact_mod_cast h2
  omega

lemma int_sub_beta_ne_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (j : ℤ) :
    (j : ℝ) + (-β) ≠ 0 := by
  intro h
  have h1 : (0 : ℝ) < (j : ℝ) := by linarith
  have h2 : (j : ℝ) < 1 := by linarith
  have hj1 : (0 : ℤ) < j := by exact_mod_cast h1
  have hj2 : j < 1 := by exact_mod_cast h2
  omega

private lemma beta_sub_nat_ne_zero {β : ℝ} (hβ : ∀ j : ℤ, (j : ℝ) + β ≠ 0) (n j : ℕ) :
    (n : ℝ) + β - (j : ℝ) ≠ 0 := by
  have h := hβ ((n : ℤ) - (j : ℤ))
  push_cast at h
  intro h0
  apply h
  linarith

private lemma fall_succ_left (x : ℝ) : ∀ j : ℕ, fall (x + 1) j * (x + 1 - j) = (x + 1) * fall x j
  | 0 => by simp [fall]
  | j + 1 => by
    have ih := fall_succ_left x j
    dsimp [fall]
    push_cast
    calc (fall (x + 1) j * (x + 1 - j)) * (x + 1 - (j + 1))
        = ((x + 1) * fall x j) * (x - j) := by rw [ih]; ring
      _ = (x + 1) * (fall x j * (x - j)) := by ring

private lemma gbinom_succ_left {x : ℝ} {j : ℕ} (hj : x + 1 - j ≠ 0) :
    gbinom (x + 1) j = ((x + 1) / (x + 1 - j)) * gbinom x j := by
  dsimp [gbinom]
  have h := fall_succ_left x j
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hj, hfac]
  linarith

private lemma gbinom_step_right (x : ℝ) (j : ℕ) :
    gbinom x (j + 1) = ((x - j) / (j + 1 : ℝ)) * gbinom x j := by
  dsimp [gbinom, fall]
  rw [Nat.factorial_succ]
  push_cast
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hfac, hj1]

private lemma choose_succ_sub_eq {a m : ℕ} (hm : m ≤ a) :
    (a + 1) * a.choose m = (a + 1).choose m * (a + 1 - m) := by
  rw [← Nat.choose_symm hm, Nat.add_one_mul_choose_eq, show a - m + 1 = a + 1 - m by omega,
    Nat.choose_symm (by omega : m ≤ a + 1)]

private lemma cRatio_zero (m : ℕ) : cRatio m 0 = 1 := by
  dsimp [cRatio]
  simp [div_self (choose_2n_n_pos m).ne']

private lemma cRatio_step {m j : ℕ} (hj : j < m) :
    (2 * m - j : ℝ) * cRatio m (j + 1) = (m - j : ℝ) * cRatio m j := by
  dsimp [cRatio]
  have hpos : (Nat.choose (2 * m) m : ℝ) ≠ 0 := (choose_2n_n_pos m).ne'
  have hnat := choose_succ_sub_eq (a := 2 * m - (j + 1)) (m := m) (by omega)
  have ha1 : 2 * m - (j + 1) + 1 = 2 * m - j := by omega
  have ha2 : 2 * m - j - m = m - j := by omega
  rw [ha1] at hnat
  rw [ha2] at hnat
  have hcast : ((2 * m - j : ℕ) : ℝ) * (Nat.choose (2 * m - (j + 1)) m : ℝ) =
      (Nat.choose (2 * m - j) m : ℝ) * ((m - j : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_sub (by omega : j ≤ 2 * m), Nat.cast_sub (by omega : j ≤ m)] at hcast
  push_cast at hcast
  field_simp [hpos]
  linarith [hcast]

private lemma cRatio_succ_rel (n : ℕ) :
    ∀ j ≤ n, 2 * (n + 1 - j : ℝ) * (2 * n + 1 : ℝ) * cRatio (n + 1) j =
      (2 * n + 2 - j : ℝ) * (2 * n + 1 - j : ℝ) * cRatio n j
  | 0, _ => by
    simp only [Nat.cast_zero, sub_zero, cRatio_zero]
    ring
  | j + 1, hj => by
    have ih := cRatio_succ_rel n j (by omega)
    have hstep1 := cRatio_step (m := n + 1) (j := j) (by omega)
    have hstep0 := cRatio_step (m := n) (j := j) (by omega)
    have hj0r : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hj1r : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hnz1 : (2 * (n : ℝ) + 2 - j) ≠ 0 := by linarith
    have hnz0 : (2 * (n : ℝ) - j) ≠ 0 := by linarith
    have hstep1' : (2 * (n : ℝ) + 2 - j) * cRatio (n + 1) (j + 1) =
        ((n : ℝ) + 1 - j) * cRatio (n + 1) j := by
      push_cast at hstep1; linear_combination hstep1
    have hstep0' : (2 * (n : ℝ) - j) * cRatio n (j + 1) = ((n : ℝ) - j) * cRatio n j := hstep0
    push_cast at ih ⊢
    apply mul_left_cancel₀ (mul_ne_zero hnz1 hnz0)
    calc (2 * (n : ℝ) + 2 - j) * (2 * (n : ℝ) - j) *
          (2 * ((n : ℝ) + 1 - ((j : ℝ) + 1)) * (2 * (n : ℝ) + 1) * cRatio (n + 1) (j + 1))
        = (2 * (n : ℝ) - j) * (2 * ((n : ℝ) - j) * (2 * (n : ℝ) + 1)) *
            ((2 * (n : ℝ) + 2 - j) * cRatio (n + 1) (j + 1)) := by ring
      _ = (2 * (n : ℝ) - j) * (2 * ((n : ℝ) - j) * (2 * (n : ℝ) + 1)) *
            (((n : ℝ) + 1 - j) * cRatio (n + 1) j) := by rw [hstep1']
      _ = (2 * (n : ℝ) - j) * ((n : ℝ) - j) *
            (2 * ((n : ℝ) + 1 - j) * (2 * (n : ℝ) + 1) * cRatio (n + 1) j) := by ring
      _ = (2 * (n : ℝ) - j) * ((n : ℝ) - j) *
            ((2 * (n : ℝ) + 2 - j) * (2 * (n : ℝ) + 1 - j) * cRatio n j) := by rw [ih]
      _ = (2 * (n : ℝ) + 2 - j) * (2 * (n : ℝ) + 1 - j) * (2 * (n : ℝ) - j) *
            (((n : ℝ) - j) * cRatio n j) := by ring
      _ = (2 * (n : ℝ) + 2 - j) * (2 * (n : ℝ) + 1 - j) * (2 * (n : ℝ) - j) *
            ((2 * (n : ℝ) - j) * cRatio n (j + 1)) := by rw [← hstep0']
      _ = (2 * (n : ℝ) + 2 - j) * (2 * (n : ℝ) - j) *
            ((2 * (n : ℝ) + 2 - ((j : ℝ) + 1)) * (2 * (n : ℝ) + 1 - ((j : ℝ) + 1)) * cRatio n (j + 1)) := by ring

private lemma cRatio_pred_rel {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n - 1) :
    (2 * n - j : ℝ) * (2 * n - 1 - j : ℝ) * cRatio (n - 1) j =
      2 * (n - j : ℝ) * (2 * n - 1 : ℝ) * cRatio n j := by
  have h := cRatio_succ_rel (n - 1) j hj
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; norm_num
  have h1 : n - 1 + 1 = n := by omega
  rw [h1] at h
  rw [hn1] at h
  linarith [h]

private noncomputable def Snum (j n : ℕ) (β z : ℝ) : ℝ :=
  (j : ℝ) * (β^2*j*z - β^2*n*z - β^2*z - β*j^2*z - β*j^2 + β*j*n*z + 2*β*j*n + 2*β*j*z + β*j
      - β*n*z - 2*β*n - β*z + j^2*n*z + 3*j^2*n + j^2 - 2*j*n^2*z - 10*j*n^2
      - 2*j*n*z - 7*j*n - j + n^3*z + 8*n^3 + 2*n^2*z + 10*n^2 + n*z + 2*n)

private noncomputable def Sdisc (n j : ℕ) (β z : ℝ) : ℝ :=
  Snum j n β z /
    (((j : ℝ) - 2*n) * (β + n + 1) * ((j : ℝ) - 2*n - 2) * ((j : ℝ) - 2*n - 1))

private lemma Sdisc_eq_div (n j : ℕ) (β z : ℝ) :
    Sdisc n j β z = Snum j n β z /
      (((j : ℝ) - 2*n) * (β + n + 1) * ((j : ℝ) - 2*n - 2) * ((j : ℝ) - 2*n - 1)) := rfl

private noncomputable def Gdisc (n j : ℕ) (β z : ℝ) : ℝ :=
  if j = 0 ∨ n + 1 < j then 0 else Sdisc n j β z * padeTerm (n + 1) j β z

private lemma Sdisc_self_succ {n : ℕ} (hn : 2 ≤ n) {β z : ℝ} (hβ : ∀ j : ℤ, (j : ℝ) + β ≠ 0) :
    Sdisc n (n + 1) β z = -1 := by
  rw [Sdisc_eq_div]
  dsimp only [Snum]
  push_cast
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have d1 : ((n : ℝ) + 1 - 2 * n) ≠ 0 := by linarith
  have d2 : β + (n : ℝ) + 1 ≠ 0 := by
    have h := beta_sub_nat_ne_zero hβ (n + 1) 0
    push_cast at h
    intro h0; apply h; linarith
  have d3 : ((n : ℝ) + 1 - 2 * n - 2) ≠ 0 := by linarith
  have d4 : ((n : ℝ) + 1 - 2 * n - 1) ≠ 0 := by linarith
  have hd_nz := mul_ne_zero (mul_ne_zero (mul_ne_zero d1 d2) d3) d4
  rw [div_eq_iff hd_nz]
  ring

private lemma Xtilde_rec_term {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ n + 1) {β z : ℝ}
    (hβ : ∀ i : ℤ, (i : ℝ) + β ≠ 0) :
    padeTerm (n + 1) j β z - (1 - z / 2) * padeTerm n j β z +
        (((n : ℝ) ^ 2 - β ^ 2) / (4 * (2 * n - 1) * (2 * n + 1))) * z ^ 2 * padeTerm (n - 1) j β z =
      Gdisc n (j + 1) β z - Gdisc n j β z := by
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hz_b1 : β + (n : ℝ) + 1 ≠ 0 := by
    have h := hβ (n + 1); push_cast at h; intro h0; apply h; linarith
  have hz_nb1 : (n : ℝ) + 1 + β ≠ 0 := by
    intro h0; apply hz_b1; linarith
  have hz_b0 : β + (n : ℝ) ≠ 0 := by
    have h := hβ n; push_cast at h; intro h0; apply h; linarith
  have hz_nb0 : (n : ℝ) + β ≠ 0 := by
    intro h0; apply hz_b0; linarith
  have hz_bj : (n : ℝ) + 1 + β - j ≠ 0 := by
    have h := beta_sub_nat_ne_zero hβ (n + 1) j; push_cast at h; intro h0; apply h; linarith
  have hz_2m1 : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have hz_2p1 : 2 * (n : ℝ) + 1 ≠ 0 := by linarith
  by_cases hj0 : j = 0
  · subst hj0
    have hT1 : padeTerm (n + 1) 0 β z = 1 := by simp [padeTerm, gbinom, fall, cRatio_zero]
    have hT0 : padeTerm n 0 β z = 1 := by simp [padeTerm, gbinom, fall, cRatio_zero]
    have hTm : padeTerm (n - 1) 0 β z = 1 := by simp [padeTerm, gbinom, fall, cRatio_zero]
    have hG0 : Gdisc n 0 β z = 0 := by simp [Gdisc]
    have hG1 : Gdisc n 1 β z = Sdisc n 1 β z * padeTerm (n + 1) 1 β z := by
      unfold Gdisc; rw [if_neg (by omega)]
    have hT1_1 : padeTerm (n + 1) 1 β z = ((n : ℝ) + 1 + β) * (1 / 2) * (-z) := by
      have hcr := cRatio_step (m := n + 1) (j := 0) (by omega)
      simp only [Nat.cast_zero, sub_zero, cRatio_zero, mul_one] at hcr
      have hnz : (n : ℝ) + 1 ≠ 0 := by linarith
      have hc1 : cRatio (n + 1) 1 = 1 / 2 := by
        push_cast at hcr
        apply mul_left_cancel₀ hnz
        calc ((n : ℝ) + 1) * cRatio (n + 1) 1
            = (2 * ((n : ℝ) + 1) * cRatio (n + 1) 1) / 2 := by ring
          _ = ((n : ℝ) + 1) / 2 := by rw [hcr]
          _ = ((n : ℝ) + 1) * (1 / 2) := by ring
      simp only [padeTerm, show 1 ≤ n + 1 by omega, ↓reduceIte, gbinom, fall,
        Nat.factorial_one, Nat.cast_one, div_one, pow_one, hc1]
      push_cast
      ring
    rw [hT1, hT0, hTm, hG0, hG1, hT1_1, Sdisc_eq_div]
    push_cast
    have hden_s1 : ((1 : ℝ) - 2 * n) * (β + n + 1) * ((1 : ℝ) - 2 * n - 2) * ((1 : ℝ) - 2 * n - 1) =
        (-2) * n * (β + n + 1) * (2 * n - 1) * (2 * n + 1) := by ring
    rw [hden_s1]
    have hnp : (n : ℝ) ≠ 0 := by linarith
    have hz_2m1' : (n : ℝ) * 2 - 1 ≠ 0 := by linarith
    have hz_2p1' : (n : ℝ) * 2 + 1 ≠ 0 := by linarith
    field_simp [hnp, hz_b1, hz_2m1, hz_2p1, hz_2m1', hz_2p1']
    dsimp only [Snum]
    push_cast
    ring
  · by_cases hjn1 : j = n + 1
    · subst hjn1
      have hTn : padeTerm n (n + 1) β z = 0 := by simp [padeTerm]
      have hTm : padeTerm (n - 1) (n + 1) β z = 0 := by simp [padeTerm]
      have hGn2 : Gdisc n (n + 2) β z = 0 := by simp [Gdisc]
      have hGn1 : Gdisc n (n + 1) β z = Sdisc n (n + 1) β z * padeTerm (n + 1) (n + 1) β z := by
        unfold Gdisc; rw [if_neg (by omega)]
      rw [hTn, hTm, hGn2, hGn1, Sdisc_self_succ hn hβ]
      ring
    · have hj_le_n : j ≤ n := by omega
      have hjr : (j : ℝ) ≤ n := by exact_mod_cast hj_le_n
      have hj1pos : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
      have hz_n1j : (n : ℝ) + 1 - j ≠ 0 := by linarith
      have hz_2nj : 2 * (n : ℝ) - j ≠ 0 := by linarith
      have hz_2nj1 : 2 * (n : ℝ) - 1 - j ≠ 0 := by linarith
      have hz_2nj2 : 2 * (n : ℝ) + 2 - j ≠ 0 := by linarith
      have hjp1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
      set U : ℝ := gbinom ((n : ℝ) + β) j * cRatio n j * (-z) ^ j
      have hTn : padeTerm n j β z = U := by simp [padeTerm, hj_le_n, U]
      have hTp1 : padeTerm (n + 1) j β z =
          (((n + 1 + β) / (n + 1 + β - j)) *
            ((2 * n + 2 - j) * (2 * n + 1 - j) / (2 * (n + 1 - j) * (2 * n + 1)))) * U := by
        simp only [padeTerm, show j ≤ n + 1 by omega, ↓reduceIte]
        have hg := gbinom_succ_left (x := (n : ℝ) + β) (j := j) (by intro h0; apply hz_bj; linarith)
        have hcr := cRatio_succ_rel n j hj_le_n
        have hc : cRatio (n + 1) j =
            ((2 * n + 2 - j) * (2 * n + 1 - j) / (2 * (n + 1 - j) * (2 * n + 1))) * cRatio n j := by
          field_simp [hz_n1j, hz_2p1]
          linarith [hcr]
        rw [show ((n + 1 : ℕ) : ℝ) + β = (n : ℝ) + β + 1 by push_cast; ring, hg, hc]
        dsimp [U]; ring
      have hGj : Gdisc n j β z = Sdisc n j β z * padeTerm (n + 1) j β z := by
        unfold Gdisc; rw [if_neg (by omega)]
      have hGj1 : Gdisc n (j + 1) β z = Sdisc n (j + 1) β z * padeTerm (n + 1) (j + 1) β z := by
        unfold Gdisc; rw [if_neg (by omega)]
      have hTp1_succ : padeTerm (n + 1) (j + 1) β z =
          (-z) * ((n + 1 + β) / (j + 1)) * ((2 * n + 1 - j) / (2 * (2 * n + 1))) * U := by
        simp only [padeTerm, show j + 1 ≤ n + 1 by omega, ↓reduceIte]
        have hg_step := gbinom_step_right (((n + 1 : ℕ) : ℝ) + β) j
        have hcr_step := cRatio_step (m := n + 1) (j := j) (by omega)
        have hc_step : cRatio (n + 1) (j + 1) = (((n : ℝ) + 1 - j) / (2 * (n : ℝ) + 2 - j)) * cRatio (n + 1) j := by
          push_cast at hcr_step
          apply mul_left_cancel₀ hz_2nj2
          calc (2 * (n : ℝ) + 2 - j) * cRatio (n + 1) (j + 1)
              = (2 * ((n : ℝ) + 1) - j) * cRatio (n + 1) (j + 1) := by ring
            _ = ((n : ℝ) + 1 - j) * cRatio (n + 1) j := hcr_step
            _ = (((n : ℝ) + 1 - j) / (2 * (n : ℝ) + 2 - j) * (2 * (n : ℝ) + 2 - j)) * cRatio (n + 1) j := by
                  rw [div_mul_cancel₀ _ hz_2nj2]
            _ = (2 * (n : ℝ) + 2 - j) * ((((n : ℝ) + 1 - j) / (2 * (n : ℝ) + 2 - j)) * cRatio (n + 1) j) := by ring
        rw [hg_step, hc_step, pow_succ]
        calc ((((n + 1 : ℕ) : ℝ) + β - j) / (j + 1) * gbinom (((n + 1 : ℕ) : ℝ) + β) j) *
              ((((n : ℝ) + 1 - j) / (2 * (n : ℝ) + 2 - j)) * cRatio (n + 1) j) * ((-z) ^ j * -z)
            = (-z) * (((((n + 1 : ℕ) : ℝ) + β - j) / (j + 1)) * (((n : ℝ) + 1 - j) / (2 * (n : ℝ) + 2 - j))) *
                padeTerm (n + 1) j β z := by
                simp only [padeTerm, show j ≤ n + 1 by omega, ↓reduceIte]; ring
          _ = (-z) * ((n + 1 + β) / (j + 1)) * ((2 * n + 1 - j) / (2 * (2 * n + 1))) * U := by
                rw [hTp1]
                have hfrac : ((((n + 1 : ℕ) : ℝ) + β - j) / ((j : ℝ) + 1)) * (((n : ℝ) + 1 - j) / (2 * n + 2 - j)) *
                    (((n + 1 + β) / (n + 1 + β - j)) * ((2 * n + 2 - j) * (2 * n + 1 - j) / (2 * (n + 1 - j) * (2 * n + 1)))) =
                    ((n + 1 + β) / (j + 1)) * ((2 * n + 1 - j) / (2 * (2 * n + 1))) := by
                  have hP : (2 * ((n : ℝ) + 1 - j) * (2 * n + 1)) ≠ 0 :=
                    mul_ne_zero (mul_ne_zero (by norm_num) hz_n1j) hz_2p1
                  have hL : (((j : ℝ) + 1) * (2 * n + 2 - j)) * ((n + 1 + β - j) * (2 * (n + 1 - j) * (2 * n + 1))) ≠ 0 :=
                    mul_ne_zero (mul_ne_zero hjp1_ne hz_2nj2) (mul_ne_zero hz_bj hP)
                  have hR : ((j : ℝ) + 1) * (2 * (2 * n + 1)) ≠ 0 :=
                    mul_ne_zero hjp1_ne (mul_ne_zero (by norm_num) hz_2p1)
                  rw [div_mul_div_comm ((n : ℝ) + 1 + β), div_mul_div_comm ((((n + 1 : ℕ) : ℝ) + β - j)),
                    div_mul_div_comm _ (((j : ℝ) + 1) * (2 * n + 2 - j)),
                    div_mul_div_comm ((n : ℝ) + 1 + β), div_eq_div_iff hL hR]
                  push_cast; ring
                calc (-z) * (((((n + 1 : ℕ) : ℝ) + β - j) / (j + 1)) * (((n : ℝ) + 1 - j) / (2 * (n : ℝ) + 2 - j))) *
                      (((n + 1 + β) / (n + 1 + β - j) * ((2 * n + 2 - j) * (2 * n + 1 - j) / (2 * (n + 1 - j) * (2 * n + 1)))) * U)
                    = (-z) * ((((((n + 1 : ℕ) : ℝ) + β - j) / ((j : ℝ) + 1)) * (((n : ℝ) + 1 - j) / (2 * n + 2 - j))) *
                        (((n + 1 + β) / (n + 1 + β - j)) * ((2 * n + 2 - j) * (2 * n + 1 - j) / (2 * (n + 1 - j) * (2 * n + 1))))) * U := by ring
                  _ = (-z) * (((n + 1 + β) / (j + 1)) * ((2 * n + 1 - j) / (2 * (2 * n + 1)))) * U := by rw [hfrac]
                  _ = (-z) * ((n + 1 + β) / (j + 1)) * ((2 * n + 1 - j) / (2 * (2 * n + 1))) * U := by ring
      by_cases hjn : j = n
      · have hTm : padeTerm (n - 1) j β z = 0 := by simp [padeTerm, show ¬ j ≤ n - 1 by omega]
        rw [hTp1, hTn, hTm, hGj1, hGj, hTp1, hTp1_succ, Sdisc_eq_div, Sdisc_eq_div]
        have hLHS_fac :
            ((n + 1 + β) / (n + 1 + β - j) * ((2 * n + 2 - j) * (2 * n + 1 - j) / (2 * (n + 1 - j) * (2 * n + 1))) * U -
              (1 - z / 2) * U + ((n : ℝ) ^ 2 - β ^ 2) / (4 * (2 * n - 1) * (2 * n + 1)) * z ^ 2 * 0) =
            ((n + 1 + β) / (n + 1 + β - j) * ((2 * n + 2 - j) * (2 * n + 1 - j) / (2 * (n + 1 - j) * (2 * n + 1))) -
              (1 - z / 2)) * U := by ring
        have hRHS_fac :
            Snum (j + 1) n β z / (((j + 1 : ℕ) - 2 * n) * (β + n + 1) * ((j + 1 : ℕ) - 2 * n - 2) * ((j + 1 : ℕ) - 2 * n - 1)) *
                (-z * ((n + 1 + β) / (j + 1)) * ((2 * n + 1 - j) / (2 * (2 * n + 1))) * U) -
              Snum j n β z / ((j - 2 * n) * (β + n + 1) * (j - 2 * n - 2) * (j - 2 * n - 1)) *
                ((n + 1 + β) / (n + 1 + β - j) *
                  ((2 * n + 2 - j) * (2 * n + 1 - j) / (2 * (n + 1 - j) * (2 * n + 1))) * U) =
            (Snum (j + 1) n β z / (((j + 1 : ℕ) - 2 * n) * (β + n + 1) * ((j + 1 : ℕ) - 2 * n - 2) * ((j + 1 : ℕ) - 2 * n - 1)) *
                (-z * ((n + 1 + β) / (j + 1)) * ((2 * n + 1 - j) / (2 * (2 * n + 1)))) -
              Snum j n β z / ((j - 2 * n) * (β + n + 1) * (j - 2 * n - 2) * (j - 2 * n - 1)) *
                ((n + 1 + β) / (n + 1 + β - j) *
                  ((2 * n + 2 - j) * (2 * n + 1 - j) / (2 * (n + 1 - j) * (2 * n + 1))))) * U := by ring
        rw [hLHS_fac, hRHS_fac]
        congr 1
        push_cast
        have hjnr : (j : ℝ) = n := by exact_mod_cast hjn
        have d1 : ((j : ℝ) - (n : ℝ) * 2) ≠ 0 := by linarith
        have d2 : ((j : ℝ) - (n : ℝ) * 2 - 2) ≠ 0 := by linarith
        have d3 : ((j : ℝ) - (n : ℝ) * 2 - 1) ≠ 0 := by linarith
        have d4 : ((j : ℝ) + 1 - (n : ℝ) * 2) ≠ 0 := by linarith
        have d5 : ((j : ℝ) + 1 - (n : ℝ) * 2 - 2) ≠ 0 := by linarith
        have d6 : ((j : ℝ) + 1 - (n : ℝ) * 2 - 1) ≠ 0 := by linarith
        have hz_2p1' : (n : ℝ) * 2 + 1 ≠ 0 := by linarith
        field_simp [hz_b1, hz_nb1, hz_bj, hz_n1j, hz_2p1, hz_2p1', hjp1_ne, d1, d2, d3, d4, d5, d6]
        dsimp only [Snum]
        push_cast
        rw [hjnr]
        ring
      · have hj_lt_n : j ≤ n - 1 := by omega
        have hj1r : (j : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : j + 1 ≤ n)
        have hn1c : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
        have hz_nbj : (n : ℝ) + β - j ≠ 0 := beta_sub_nat_ne_zero hβ n j
        have hTm : padeTerm (n - 1) j β z =
            (((n + β - j) / (n + β)) * (2 * (n - j) * (2 * n - 1) / ((2 * n - j) * (2 * n - 1 - j)))) * U := by
          simp only [padeTerm, hj_lt_n, ↓reduceIte]
          have hg' : gbinom ((n : ℝ) + β) j = (((n : ℝ) + β) / ((n : ℝ) + β - j)) * gbinom (((n - 1 : ℕ) : ℝ) + β) j := by
            have hnz_arg : ((n - 1 : ℕ) : ℝ) + β + 1 - j ≠ 0 := by
              rw [hn1c]; intro h0; apply hz_nbj; linarith
            have hg0 := gbinom_succ_left (x := ((n - 1 : ℕ) : ℝ) + β) (j := j) hnz_arg
            rw [show ((n - 1 : ℕ) : ℝ) + β + 1 = (n : ℝ) + β by rw [hn1c]; ring] at hg0
            exact hg0
          have hcr := cRatio_pred_rel (by omega : 1 ≤ n) hj_lt_n
          have hg_inv : gbinom (((n - 1 : ℕ) : ℝ) + β) j = ((n + β - j) / (n + β)) * gbinom (n + β) j := by
            apply mul_left_cancel₀ hz_nb0
            rw [hg']; field_simp [hz_nb0, hz_nbj]
          have hc_inv : cRatio (n - 1) j = (2 * (n - j) * (2 * n - 1) / ((2 * n - j) * (2 * n - 1 - j))) * cRatio n j := by
            have hden : (2 * (n : ℝ) - j) * (2 * n - 1 - j) ≠ 0 := mul_ne_zero hz_2nj hz_2nj1
            apply mul_left_cancel₀ hden
            calc ((2 * (n : ℝ) - j) * (2 * n - 1 - j)) * cRatio (n - 1) j
                = 2 * ((n : ℝ) - j) * (2 * n - 1) * cRatio n j := hcr
              _ = ((2 * ((n : ℝ) - j) * (2 * n - 1) / ((2 * (n : ℝ) - j) * (2 * n - 1 - j))) *
                    ((2 * (n : ℝ) - j) * (2 * n - 1 - j))) * cRatio n j := by
                  rw [div_mul_cancel₀ _ hden]
              _ = ((2 * (n : ℝ) - j) * (2 * n - 1 - j)) *
                    ((2 * (n - j) * (2 * n - 1) / ((2 * n - j) * (2 * n - 1 - j))) * cRatio n j) := by ring
          rw [hg_inv, hc_inv]; dsimp [U]; ring
        rw [hTp1, hTn, hTm, hGj1, hGj, hTp1, hTp1_succ, Sdisc_eq_div, Sdisc_eq_div]
        have hLHS_fac :
            ((n + 1 + β) / (n + 1 + β - j) * ((2 * n + 2 - j) * (2 * n + 1 - j) / (2 * (n + 1 - j) * (2 * n + 1))) * U -
              (1 - z / 2) * U +
              ((n : ℝ) ^ 2 - β ^ 2) / (4 * (2 * n - 1) * (2 * n + 1)) * z ^ 2 *
                ((n + β - j) / (n + β) * (2 * (n - j) * (2 * n - 1) / ((2 * n - j) * (2 * n - 1 - j))) * U)) =
            ((n + 1 + β) / (n + 1 + β - j) * ((2 * n + 2 - j) * (2 * n + 1 - j) / (2 * (n + 1 - j) * (2 * n + 1))) -
              (1 - z / 2) +
              ((n : ℝ) ^ 2 - β ^ 2) / (4 * (2 * n - 1) * (2 * n + 1)) * z ^ 2 *
                ((n + β - j) / (n + β) * (2 * (n - j) * (2 * n - 1) / ((2 * n - j) * (2 * n - 1 - j))))) * U := by ring
        have hRHS_fac :
            Snum (j + 1) n β z / (((j + 1 : ℕ) - 2 * n) * (β + n + 1) * ((j + 1 : ℕ) - 2 * n - 2) * ((j + 1 : ℕ) - 2 * n - 1)) *
                (-z * ((n + 1 + β) / (j + 1)) * ((2 * n + 1 - j) / (2 * (2 * n + 1))) * U) -
              Snum j n β z / ((j - 2 * n) * (β + n + 1) * (j - 2 * n - 2) * (j - 2 * n - 1)) *
                ((n + 1 + β) / (n + 1 + β - j) *
                  ((2 * n + 2 - j) * (2 * n + 1 - j) / (2 * (n + 1 - j) * (2 * n + 1))) * U) =
            (Snum (j + 1) n β z / (((j + 1 : ℕ) - 2 * n) * (β + n + 1) * ((j + 1 : ℕ) - 2 * n - 2) * ((j + 1 : ℕ) - 2 * n - 1)) *
                (-z * ((n + 1 + β) / (j + 1)) * ((2 * n + 1 - j) / (2 * (2 * n + 1)))) -
              Snum j n β z / ((j - 2 * n) * (β + n + 1) * (j - 2 * n - 2) * (j - 2 * n - 1)) *
                ((n + 1 + β) / (n + 1 + β - j) *
                  ((2 * n + 2 - j) * (2 * n + 1 - j) / (2 * (n + 1 - j) * (2 * n + 1))))) * U := by ring
        rw [hLHS_fac, hRHS_fac]
        congr 1
        push_cast
        have d1 : ((j : ℝ) - (n : ℝ) * 2) ≠ 0 := by linarith
        have d2 : ((j : ℝ) - (n : ℝ) * 2 - 2) ≠ 0 := by linarith
        have d3 : ((j : ℝ) - (n : ℝ) * 2 - 1) ≠ 0 := by linarith
        have d4 : ((j : ℝ) + 1 - (n : ℝ) * 2) ≠ 0 := by linarith
        have d5 : ((j : ℝ) + 1 - (n : ℝ) * 2 - 2) ≠ 0 := by linarith
        have d6 : ((j : ℝ) + 1 - (n : ℝ) * 2 - 1) ≠ 0 := by linarith
        have hz_2m1' : (n : ℝ) * 2 - 1 ≠ 0 := by linarith
        have hz_2p1' : (n : ℝ) * 2 + 1 ≠ 0 := by linarith
        have hz_2nj' : (n : ℝ) * 2 - j ≠ 0 := by linarith
        have hz_2nj1' : (n : ℝ) * 2 - 1 - j ≠ 0 := by linarith
        have hz_2nj2' : (n : ℝ) * 2 + 2 - j ≠ 0 := by linarith
        field_simp [hz_bj, hz_n1j, hz_2p1, hz_2p1', hz_2m1, hz_2m1', hz_b0, hz_nb0, hz_b1, hz_nb1,
          hz_2nj, hz_2nj', hz_2nj1, hz_2nj1', hz_2nj2, hz_2nj2', hjp1_ne, d1, d2, d3, d4, d5, d6]
        dsimp only [Snum]
        push_cast
        ring

/-- **Parametric 3-Term Padé Recurrence** for any non-integer real exponent `β`. -/
theorem Xtilde_rec {n : ℕ} (hn : 1 ≤ n) {β z : ℝ} (hβ : ∀ j : ℤ, (j : ℝ) + β ≠ 0) :
    Xtilde (n + 1) β z =
      (1 - z / 2) * Xtilde n β z -
        (((n : ℝ) ^ 2 - β ^ 2) / (4 * (2 * n - 1) * (2 * n + 1))) * z ^ 2 * Xtilde (n - 1) β z := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Xtilde, Xtilde, Xtilde]
    rw [show (1 + 1 + 1 : ℕ) = 3 by rfl, show (1 - 1 : ℕ) = 0 by rfl]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    simp only [padeTerm, Nat.zero_le, le_rfl, show (1 : ℕ) ≤ 2 by omega, ↓reduceIte,
      gbinom, fall, Nat.factorial_zero, Nat.factorial_one,
      cRatio_zero, pow_zero, pow_one, mul_one, one_mul, zero_add]
    have c1_1 : cRatio 1 1 = 1 / 2 := by
      have := cRatio_step (m := 1) (j := 0) (by omega)
      rw [cRatio_zero] at this; norm_num at this; linarith
    have c2_1 : cRatio 2 1 = 1 / 2 := by
      have := cRatio_step (m := 2) (j := 0) (by omega)
      rw [cRatio_zero] at this; norm_num at this; linarith
    have c2_2 : cRatio 2 2 = 1 / 6 := by
      have := cRatio_step (m := 2) (j := 1) (by omega)
      rw [c2_1] at this; norm_num at this; linarith
    rw [c1_1, c2_1, c2_2]
    norm_num
    ring
  · have hsum := Finset.sum_congr (rfl : Finset.range (n + 2) = Finset.range (n + 2))
      fun j hj => Xtilde_rec_term hn2 (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (z := z) hβ
    have htel : ∑ j ∈ Finset.range (n + 2), (Gdisc n (j + 1) β z - Gdisc n j β z) =
        Gdisc n (n + 2) β z - Gdisc n 0 β z :=
      Finset.sum_range_sub (fun j => Gdisc n j β z) (n + 2)
    have hG0 : Gdisc n 0 β z = 0 := by simp [Gdisc]
    have hGn2 : Gdisc n (n + 2) β z = 0 := by simp [Gdisc]
    rw [htel, hG0, hGn2, sub_self] at hsum
    have hsplit1 : ∑ j ∈ Finset.range (n + 2), padeTerm n j β z = Xtilde n β z := by
      rw [Finset.sum_range_succ]
      simp [Xtilde, padeTerm]
    have hsplitm : ∑ j ∈ Finset.range (n + 2), padeTerm (n - 1) j β z = Xtilde (n - 1) β z := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hp1 : padeTerm (n - 1) (n + 1) β z = 0 := by simp [padeTerm, show ¬ n + 1 ≤ n - 1 by omega]
      have hp0 : padeTerm (n - 1) n β z = 0 := by simp [padeTerm, show ¬ n ≤ n - 1 by omega]
      rw [hp1, hp0, add_zero, add_zero, Xtilde, show n - 1 + 1 = n by omega]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    rw [show ∑ j ∈ Finset.range (n + 2), padeTerm (n + 1) j β z = Xtilde (n + 1) β z from rfl,
      hsplit1, hsplitm] at hsum
    linarith

/-- Normalized Padé Wronskian determinant for exponent `β`. -/
noncomputable def Wtilde (β : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  Ptilde β (n + 1) z * Qtilde β n z - Ptilde β n z * Qtilde β (n + 1) z

lemma Xtilde_zero (β z : ℝ) : Xtilde 0 β z = 1 := by
  dsimp only [Xtilde]
  rw [Finset.sum_range_one]
  simp [padeTerm, gbinom, fall, cRatio_zero]

lemma Xtilde_one (β z : ℝ) : Xtilde 1 β z = 1 - ((1 + β) / 2) * z := by
  dsimp only [Xtilde]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [padeTerm, Nat.zero_le, le_rfl, ↓reduceIte, cRatio_zero, gbinom, fall,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, pow_zero, pow_one, mul_one,
    one_mul]
  have hc11 : cRatio 1 1 = 1 / 2 := by
    have := cRatio_step (m := 1) (j := 0) (by omega)
    rw [cRatio_zero] at this; norm_num at this; linarith
  rw [hc11]
  push_cast
  ring

lemma Wtilde_zero (β z : ℝ) : Wtilde β 0 z = -β * z := by
  dsimp only [Wtilde, Ptilde, Qtilde]
  rw [Xtilde_one, Xtilde_zero, Xtilde_zero, Xtilde_one]
  ring

lemma Wtilde_step {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    Wtilde β n z = (((n : ℝ) ^ 2 - β ^ 2) / (4 * (2 * n - 1) * (2 * n + 1))) * z ^ 2 * Wtilde β (n - 1) z := by
  dsimp only [Wtilde]
  have hP := Xtilde_rec hn (β := β) (z := z) (int_add_beta_ne_zero hβ0 hβ1)
  have hQ := Xtilde_rec hn (β := -β) (z := z) (int_sub_beta_ne_zero hβ0 hβ1)
  dsimp only [Ptilde, Qtilde] at *
  have hns : n - 1 + 1 = n := by omega
  rw [hns, hP, hQ]
  ring

theorem Wtilde_ne_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ (n : ℕ) {z : ℝ}, z ≠ 0 → Wtilde β n z ≠ 0
  | 0, z, hz => by rw [Wtilde_zero]; exact mul_ne_zero (neg_ne_zero.mpr hβ0.ne') hz
  | n + 1, z, hz => by
    rw [Wtilde_step hβ0 hβ1 (by omega) z, Nat.add_sub_cancel]
    have ih := Wtilde_ne_zero hβ0 hβ1 n hz
    have hc_pos : ((((n + 1 : ℕ) : ℝ) ^ 2 - β ^ 2) / (4 * (2 * (n + 1 : ℕ) - 1) * (2 * (n + 1 : ℕ) + 1))) ≠ 0 := by
      push_cast
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hnum : ((n : ℝ) + 1) ^ 2 - β ^ 2 > 0 := by nlinarith
      have hden : 4 * (2 * ((n : ℝ) + 1) - 1) * (2 * ((n : ℝ) + 1) + 1) > 0 := by nlinarith
      exact div_ne_zero hnum.ne' hden.ne'
    exact mul_ne_zero (mul_ne_zero hc_pos (pow_ne_zero 2 hz)) ih

theorem Wtilde_neg_of_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ (n : ℕ) {z : ℝ}, 0 < z → Wtilde β n z < 0
  | 0, z, hz => by rw [Wtilde_zero]; nlinarith
  | n + 1, z, hz => by
    rw [Wtilde_step hβ0 hβ1 (by omega) z, Nat.add_sub_cancel]
    have ih := Wtilde_neg_of_pos hβ0 hβ1 n hz
    have hc_pos : 0 < ((((n + 1 : ℕ) : ℝ) ^ 2 - β ^ 2) / (4 * (2 * (n + 1 : ℕ) - 1) * (2 * (n + 1 : ℕ) + 1))) := by
      push_cast
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hnum : 0 < ((n : ℝ) + 1) ^ 2 - β ^ 2 := by nlinarith
      have hden : 0 < 4 * (2 * ((n : ℝ) + 1) - 1) * (2 * ((n : ℝ) + 1) + 1) := by nlinarith
      exact div_pos hnum hden
    have hfac : 0 < ((((n + 1 : ℕ) : ℝ) ^ 2 - β ^ 2) / (4 * (2 * (n + 1 : ℕ) - 1) * (2 * (n + 1 : ℕ) + 1))) * z ^ 2 :=
      mul_pos hc_pos (sq_pos_of_pos hz)
    exact mul_neg_of_pos_of_neg hfac ih

/-- **Parametric Wronskian Non-Vanishing** for `Ppoly β` and `Qpoly β` (`0 < β < 1`, `z ≠ 0`). -/
theorem Ppoly_Qpoly_det_ne_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    Ppoly β (n + 1) z * Qpoly β n z - Ppoly β n z * Qpoly β (n + 1) z ≠ 0 := by
  dsimp only [Ppoly, Qpoly]
  have heq : (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) * Ptilde β (n + 1) z * ((Nat.choose (2 * n) n : ℝ) * Qtilde β n z) -
      (Nat.choose (2 * n) n : ℝ) * Ptilde β n z * ((Nat.choose (2 * (n + 1)) (n + 1) : ℝ) * Qtilde β (n + 1) z) =
      (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) * (Nat.choose (2 * n) n : ℝ) * Wtilde β n z := by
    dsimp [Wtilde]; ring
  rw [heq]
  exact mul_ne_zero (mul_ne_zero (choose_2n_n_pos (n + 1)).ne' (choose_2n_n_pos n).ne')
    (Wtilde_ne_zero hβ0 hβ1 n hz)

theorem Ppoly_Qpoly_det_neg {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (n : ℕ) {z : ℝ} (hz : 0 < z) :
    Ppoly β (n + 1) z * Qpoly β n z - Ppoly β n z * Qpoly β (n + 1) z < 0 := by
  dsimp only [Ppoly, Qpoly]
  have heq : (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) * Ptilde β (n + 1) z * ((Nat.choose (2 * n) n : ℝ) * Qtilde β n z) -
      (Nat.choose (2 * n) n : ℝ) * Ptilde β n z * ((Nat.choose (2 * (n + 1)) (n + 1) : ℝ) * Qtilde β (n + 1) z) =
      (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) * (Nat.choose (2 * n) n : ℝ) * Wtilde β n z := by
    dsimp [Wtilde]; ring
  rw [heq]
  exact mul_neg_of_pos_of_neg (mul_pos (choose_2n_n_pos (n + 1)) (choose_2n_n_pos n))
    (Wtilde_neg_of_pos hβ0 hβ1 n hz)

/-! ## 2. Exact Euler Beta-Integral Remainder and Positivity / Bounds on `(0, 1)` -/

noncomputable def wInt (β : ℝ) (n : ℕ) (z t : ℝ) : ℝ :=
  t ^ n * (1 - t) ^ n * (1 - t * z) ^ (β - (n : ℝ) - 1)

noncomputable def Jint (β : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, wInt β n z t

noncomputable def cPad (β : ℝ) : ℕ → ℝ
  | 0 => β
  | n + 1 => cPad β n * ((((n : ℝ) + 1) ^ 2 - β ^ 2) / ((n : ℝ) + 1) ^ 2)

noncomputable def Erem (β : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  cPad β n * z ^ (2 * n + 1) * Jint β n z

noncomputable def Etilde (β : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  Erem β n z / (Nat.choose (2 * n) n : ℝ)

lemma cPad_bounds {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ n : ℕ, 0 < cPad β n ∧ cPad β n ≤ β
  | 0 => ⟨hβ0, le_rfl⟩
  | n + 1 => by
    obtain ⟨h0, h1⟩ := cPad_bounds hβ0 hβ1 n
    dsimp [cPad]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnum : 0 < ((n : ℝ) + 1) ^ 2 - β ^ 2 := by nlinarith
    have hden : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
    have hratio0 : 0 < (((n : ℝ) + 1) ^ 2 - β ^ 2) / ((n : ℝ) + 1) ^ 2 := div_pos hnum hden
    have hratio1 : (((n : ℝ) + 1) ^ 2 - β ^ 2) / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
      rw [div_le_one hden]
      nlinarith
    exact ⟨mul_pos h0 hratio0, by nlinarith⟩

private lemma one_sub_mul_pos {z t : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - t * z := by
  have htz : t * z ≤ 1 * z := mul_le_mul_of_nonneg_right ht.2 hz0.le
  linarith

private lemma wInt_continuousOn (β : ℝ) (n : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ContinuousOn (wInt β n z) (Set.Icc 0 1) := by
  unfold wInt
  refine ContinuousOn.mul (ContinuousOn.mul (continuousOn_pow n) ((continuousOn_const.sub continuousOn_id).pow n)) ?_
  have hlin : ContinuousOn (fun t : ℝ => 1 - t * z) (Set.Icc 0 1) :=
    continuousOn_const.sub (continuousOn_id.mul continuousOn_const)
  refine hlin.rpow continuousOn_const ?_
  intro t ht
  exact Or.inl (one_sub_mul_pos hz0 hz1 ht).ne'

private lemma wInt_intervalIntegrable (β : ℝ) (n : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    IntervalIntegrable (wInt β n z) MeasureTheory.volume 0 1 := by
  have hc := wInt_continuousOn β n hz0 hz1
  rw [← Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hc
  exact hc.intervalIntegrable

private lemma hlin_deriv (z t : ℝ) : HasDerivAt (fun s => 1 - s * z) (-z) t := by
  simpa using ((hasDerivAt_id t).mul_const z).const_sub 1

private noncomputable def H0 (β z t : ℝ) : ℝ :=
  -(1 / (β * z)) * (1 - t * z) ^ β

private lemma H0_hasDerivAt {β z t : ℝ} (hβ0 : 0 < β) (hz0 : 0 < z) (hz1 : z < 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (H0 β z) (wInt β 0 z t) t := by
  have hpos := one_sub_mul_pos hz0 hz1 ht
  have hrp : HasDerivAt (fun s => -(1 / (β * z)) * (1 - s * z) ^ β)
      (-(1 / (β * z)) * (-z * β * (1 - t * z) ^ (β - 1))) t :=
    ((hlin_deriv z t).rpow_const (Or.inl hpos.ne')).const_mul (-(1 / (β * z)))
  have hze : z ≠ 0 := hz0.ne'
  have hβe : β ≠ 0 := hβ0.ne'
  have hcoef : -(1 / (β * z)) * (-z * β) = 1 := by field_simp [hze, hβe]
  have hexp : β - 1 = β - ((0 : ℕ) : ℝ) - 1 := by simp
  have hval : -(1 / (β * z)) * (-z * β * (1 - t * z) ^ (β - 1)) = wInt β 0 z t := by
    unfold wInt
    rw [← hexp, pow_zero, pow_zero, one_mul, one_mul]
    calc -(1 / (β * z)) * (-z * β * (1 - t * z) ^ (β - 1))
        = (-(1 / (β * z)) * (-z * β)) * (1 - t * z) ^ (β - 1) := by ring
      _ = (1 - t * z) ^ (β - 1) := by rw [hcoef, one_mul]
  exact hval ▸ hrp

private lemma Etilde_zero {β z : ℝ} (hβ0 : 0 < β) (hz0 : 0 < z) (hz1 : z < 1) :
    Etilde β 0 z = Ptilde β 0 z - (1 - z) ^ β * Qtilde β 0 z := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (H0 β z) (wInt β 0 z t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact H0_hasDerivAt hβ0 hz0 hz1 ht
  have hJ : Jint β 0 z = H0 β z 1 - H0 β z 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (wInt_intervalIntegrable β 0 hz0 hz1)
  have hE0 : Erem β 0 z = 1 - (1 - z) ^ β := by
    show cPad β 0 * z ^ (2 * 0 + 1) * Jint β 0 z = _
    rw [hJ]
    unfold H0
    rw [show cPad β 0 = β from rfl, show (1 : ℝ) - 0 * z = 1 by ring, Real.one_rpow,
      show (1 : ℝ) - 1 * z = 1 - z by ring, show 2 * 0 + 1 = 1 by rfl, pow_one]
    have hze : z ≠ 0 := hz0.ne'
    have hβe : β ≠ 0 := hβ0.ne'
    field_simp [hze, hβe]
    ring
  unfold Etilde Ptilde Qtilde
  rw [hE0, Xtilde_zero, Xtilde_zero]
  norm_num

private noncomputable def poly1 (β z t : ℝ) : ℝ :=
  β * (1 - β) * z ^ 2 * t ^ 2 + (1 - β) * (2 * z - (1 + β) * z ^ 2) * t + ((1 + β) * z - 2)

private noncomputable def H1 (β z t : ℝ) : ℝ :=
  poly1 β z t * (1 - t * z) ^ (β - 1)

private lemma H1_hasDerivAt {β z t : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (H1 β z) (β * (1 - β ^ 2) * z ^ 3 * wInt β 1 z t) t := by
  have hpos := one_sub_mul_pos hz0 hz1 ht
  have h1 : HasDerivAt (fun s => β * (1 - β) * z ^ 2 * s ^ 2)
      (β * (1 - β) * z ^ 2 * (↑2 * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_mul _
  have h2 : HasDerivAt (fun s => (1 - β) * (2 * z - (1 + β) * z ^ 2) * s)
      ((1 - β) * (2 * z - (1 + β) * z ^ 2) * 1) t :=
    (hasDerivAt_id t).const_mul _
  have hpol : HasDerivAt (fun s => poly1 β z s)
      (2 * β * (1 - β) * z ^ 2 * t + (1 - β) * (2 * z - (1 + β) * z ^ 2)) t := by
    exact ((h1.add h2).add_const ((1 + β) * z - 2)).congr_deriv (by push_cast; ring)
  have hrp : HasDerivAt (fun s => (1 - s * z) ^ (β - 1))
      (-z * (β - 1) * (1 - t * z) ^ (β - 1 - 1)) t :=
    (hlin_deriv z t).rpow_const (Or.inl hpos.ne')
  have hprod : HasDerivAt (H1 β z)
      ((2 * β * (1 - β) * z ^ 2 * t + (1 - β) * (2 * z - (1 + β) * z ^ 2)) * (1 - t * z) ^ (β - 1) +
        poly1 β z t * (-z * (β - 1) * (1 - t * z) ^ (β - 1 - 1))) t :=
    hpol.mul hrp
  have hpow_rel : (1 - t * z) ^ (β - 1) = (1 - t * z) * (1 - t * z) ^ (β - 2) := by
    have heq : β - 1 = 1 + (β - 2) := by ring
    rw [heq, Real.rpow_add hpos, Real.rpow_one]
  have hpow_e : β - 1 - 1 = β - 2 := by ring
  have hpow_w : β - ((1 : ℕ) : ℝ) - 1 = β - 2 := by push_cast; ring
  have hval : (2 * β * (1 - β) * z ^ 2 * t + (1 - β) * (2 * z - (1 + β) * z ^ 2)) * (1 - t * z) ^ (β - 1) +
      poly1 β z t * (-z * (β - 1) * (1 - t * z) ^ (β - 1 - 1)) =
      β * (1 - β ^ 2) * z ^ 3 * wInt β 1 z t := by
    unfold poly1 wInt
    rw [hpow_e, hpow_w, hpow_rel]
    ring
  exact hval ▸ hprod

private lemma Etilde_one {β z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    Etilde β 1 z = Ptilde β 1 z - (1 - z) ^ β * Qtilde β 1 z := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (H1 β z) (β * (1 - β ^ 2) * z ^ 3 * wInt β 1 z t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact H1_hasDerivAt hz0 hz1 ht
  have hint : IntervalIntegrable (fun t => β * (1 - β ^ 2) * z ^ 3 * wInt β 1 z t) MeasureTheory.volume 0 1 :=
    (wInt_intervalIntegrable β 1 hz0 hz1).const_mul (β * (1 - β ^ 2) * z ^ 3)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have hc1 : cPad β 1 = β * (1 - β ^ 2) := by dsimp [cPad]; ring
  have h1z_pos : 0 < 1 - z := by linarith
  have hrp1 : (1 - z) * (1 - z) ^ (β - 1) = (1 - z) ^ β := by
    have heq : β = 1 + (β - 1) := by ring
    conv_rhs => rw [heq, Real.rpow_add h1z_pos, Real.rpow_one]
  have hJ : β * (1 - β ^ 2) * z ^ 3 * Jint β 1 z = H1 β z 1 - H1 β z 0 := hftc
  have hE1 : Erem β 1 z = (2 - (1 + β) * z) - (1 - z) ^ β * (2 - (1 - β) * z) := by
    show cPad β 1 * z ^ (2 * 1 + 1) * Jint β 1 z = _
    rw [hc1, show 2 * 1 + 1 = 3 by rfl, hJ]
    unfold H1 poly1
    rw [show (1 : ℝ) - 0 * z = 1 by ring, Real.one_rpow, show (1 : ℝ) - 1 * z = 1 - z by ring]
    calc (β * (1 - β) * z ^ 2 * 1 ^ 2 + (1 - β) * (2 * z - (1 + β) * z ^ 2) * 1 + ((1 + β) * z - 2)) *
            (1 - z) ^ (β - 1) -
          (β * (1 - β) * z ^ 2 * 0 ^ 2 + (1 - β) * (2 * z - (1 + β) * z ^ 2) * 0 + ((1 + β) * z - 2)) * 1
        = -(2 - (1 - β) * z) * ((1 - z) * (1 - z) ^ (β - 1)) - ((1 + β) * z - 2) := by ring
      _ = -(2 - (1 - β) * z) * (1 - z) ^ β - ((1 + β) * z - 2) := by rw [hrp1]
      _ = (2 - (1 + β) * z) - (1 - z) ^ β * (2 - (1 - β) * z) := by ring
  unfold Etilde Ptilde Qtilde
  rw [hE1, Xtilde_one, Xtilde_one, show Nat.choose (2 * 1) 1 = 2 by decide]
  norm_num
  ring

private noncomputable def Qcont (β : ℝ) (m : ℕ) (z t : ℝ) : ℝ :=
  ((m : ℝ) + 2) - (2 * ((m : ℝ) + 2) - β * z) * t + ((m : ℝ) + 2 - β) * z * t ^ 2

private noncomputable def QcontDeriv (β : ℝ) (m : ℕ) (z t : ℝ) : ℝ :=
  -(2 * ((m : ℝ) + 2) - β * z) + 2 * ((m : ℝ) + 2 - β) * z * t

private noncomputable def Gcont (β : ℝ) (m : ℕ) (z t : ℝ) : ℝ :=
  wInt β (m + 1) z t * Qcont β m z t

private lemma Gcont_hasDerivAt (β : ℝ) (m : ℕ) {z t : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (Gcont β m z)
      (z ^ 2 * (((m : ℝ) + 2) ^ 2 - β ^ 2) * wInt β (m + 2) z t +
        ((m : ℝ) + 2) * (2 * (m : ℝ) + 3) * (z - 2) * wInt β (m + 1) z t +
        ((m : ℝ) + 1) * ((m : ℝ) + 2) * wInt β m z t) t := by
  have hpos := one_sub_mul_pos hz0 hz1 ht
  have hw1 : HasDerivAt (fun s : ℝ => s ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ (m + 1 - 1)) t :=
    hasDerivAt_pow (m + 1) t
  have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have hw2 : HasDerivAt (fun s : ℝ => (1 - s) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (1 - t) ^ (m + 1 - 1) * (-1)) t :=
    hsub.pow (m + 1)
  have hw3 : HasDerivAt (fun s : ℝ => (1 - s * z) ^ (β - ((m + 1 : ℕ) : ℝ) - 1))
      (-z * (β - ((m + 1 : ℕ) : ℝ) - 1) * (1 - t * z) ^ (β - ((m + 1 : ℕ) : ℝ) - 1 - 1)) t :=
    (hlin_deriv z t).rpow_const (Or.inl hpos.ne')
  have hQ : HasDerivAt (fun s => Qcont β m z s) (QcontDeriv β m z t) t := by
    have h1 : HasDerivAt (fun s : ℝ => (2 * ((m : ℝ) + 2) - β * z) * s)
        ((2 * ((m : ℝ) + 2) - β * z) * 1) t := (hasDerivAt_id t).const_mul _
    have h2 : HasDerivAt (fun s : ℝ => ((m : ℝ) + 2 - β) * z * s ^ 2)
        (((m : ℝ) + 2 - β) * z * (↑2 * t ^ (2 - 1))) t := (hasDerivAt_pow 2 t).const_mul _
    exact ((h1.const_sub ((m : ℝ) + 2)).add h2).congr_deriv (by
      unfold QcontDeriv; push_cast; ring)
  have hG : HasDerivAt (Gcont β m z)
      (((((m + 1 : ℕ) : ℝ) * t ^ (m + 1 - 1) * (1 - t) ^ (m + 1) +
            t ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * (1 - t) ^ (m + 1 - 1) * (-1))) *
          (1 - t * z) ^ (β - ((m + 1 : ℕ) : ℝ) - 1) +
          t ^ (m + 1) * (1 - t) ^ (m + 1) *
            (-z * (β - ((m + 1 : ℕ) : ℝ) - 1) * (1 - t * z) ^ (β - ((m + 1 : ℕ) : ℝ) - 1 - 1))) *
        Qcont β m z t +
        (t ^ (m + 1) * (1 - t) ^ (m + 1) * (1 - t * z) ^ (β - ((m + 1 : ℕ) : ℝ) - 1)) * QcontDeriv β m z t) t :=
    ((hw1.mul hw2).mul hw3).mul hQ
  refine hG.congr_deriv ?_
  set E : ℝ := (1 - t * z) ^ (β - ((m + 1 : ℕ) : ℝ) - 2)
  set T : ℝ := t ^ m * (1 - t) ^ m * E
  have hpm1 : β - ((m + 1 : ℕ) : ℝ) - 1 - 1 = β - ((m + 1 : ℕ) : ℝ) - 2 := by ring
  have hrp1 : (1 - t * z) ^ (β - ((m + 1 : ℕ) : ℝ) - 1) = (1 - t * z) * E := by
    have heq : β - ((m + 1 : ℕ) : ℝ) - 1 = 1 + (β - ((m + 1 : ℕ) : ℝ) - 2) := by ring
    rw [heq, Real.rpow_add hpos, Real.rpow_one]
  have hrp0 : (1 - t * z) ^ (β - (m : ℝ) - 1) = (1 - t * z) ^ 2 * E := by
    have heq : β - (m : ℝ) - 1 = (1 + 1 : ℝ) + (β - ((m + 1 : ℕ) : ℝ) - 2) := by push_cast; ring
    rw [heq, Real.rpow_add hpos, Real.rpow_add hpos, Real.rpow_one]
    dsimp only [E]
    ring
  have hrp2 : (1 - t * z) ^ (β - ((m + 2 : ℕ) : ℝ) - 1) = E := by
    have heq : β - ((m + 2 : ℕ) : ℝ) - 1 = β - ((m + 1 : ℕ) : ℝ) - 2 := by push_cast; ring
    rw [heq]
  have hw_m2 : wInt β (m + 2) z t = t ^ 2 * (1 - t) ^ 2 * T := by
    unfold wInt
    rw [hrp2]
    calc t ^ (m + 2) * (1 - t) ^ (m + 2) * E
        = (t ^ 2 * t ^ m) * ((1 - t) ^ 2 * (1 - t) ^ m) * E := by rw [pow_add, pow_add]; ring
      _ = t ^ 2 * (1 - t) ^ 2 * T := by dsimp [T]; ring
  have hw_m1 : wInt β (m + 1) z t = t * (1 - t) * (1 - t * z) * T := by
    unfold wInt
    rw [hrp1]
    calc t ^ (m + 1) * (1 - t) ^ (m + 1) * ((1 - t * z) * E)
        = (t * t ^ m) * ((1 - t) * (1 - t) ^ m) * ((1 - t * z) * E) := by rw [pow_succ', pow_succ']
      _ = t * (1 - t) * (1 - t * z) * T := by dsimp [T]; ring
  have hw_m0 : wInt β m z t = (1 - t * z) ^ 2 * T := by
    unfold wInt
    rw [hrp0]
    dsimp [T]; ring
  rw [hpm1, hrp1, hw_m2, hw_m1, hw_m0, Nat.add_sub_cancel]
  have hp_lhs :
      ((((m + 1 : ℕ) : ℝ) * t ^ m * (1 - t) ^ (m + 1) + t ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * (1 - t) ^ m * (-1))) *
          ((1 - t * z) * E) +
        t ^ (m + 1) * (1 - t) ^ (m + 1) * ((-z) * (β - ((m + 1 : ℕ) : ℝ) - 1) * E)) * Qcont β m z t +
      (t ^ (m + 1) * (1 - t) ^ (m + 1) * ((1 - t * z) * E)) * QcontDeriv β m z t =
      ((((m : ℝ) + 1) * (1 - t) * (1 - t * z) - ((m : ℝ) + 1) * t * (1 - t * z) +
          ((m : ℝ) + 2 - β) * z * t * (1 - t)) * Qcont β m z t +
        t * (1 - t) * (1 - t * z) * QcontDeriv β m z t) * T := by
    rw [pow_succ' t m, pow_succ' (1 - t) m]
    dsimp [T]
    push_cast
    ring
  rw [hp_lhs]
  have hpoly :
      ((((m : ℝ) + 1) * (1 - t) * (1 - t * z) - ((m : ℝ) + 1) * t * (1 - t * z) +
          ((m : ℝ) + 2 - β) * z * t * (1 - t)) * Qcont β m z t +
        t * (1 - t) * (1 - t * z) * QcontDeriv β m z t) =
      z ^ 2 * (((m : ℝ) + 2) ^ 2 - β ^ 2) * (t ^ 2 * (1 - t) ^ 2) +
        ((m : ℝ) + 2) * (2 * (m : ℝ) + 3) * (z - 2) * (t * (1 - t) * (1 - t * z)) +
        ((m : ℝ) + 1) * ((m : ℝ) + 2) * (1 - t * z) ^ 2 := by
    unfold Qcont QcontDeriv
    ring
  rw [hpoly]
  ring

private lemma Jint_rec (β : ℝ) (m : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    z ^ 2 * (((m : ℝ) + 2) ^ 2 - β ^ 2) * Jint β (m + 2) z +
      ((m : ℝ) + 2) * (2 * (m : ℝ) + 3) * (z - 2) * Jint β (m + 1) z +
      ((m : ℝ) + 1) * ((m : ℝ) + 2) * Jint β m z = 0 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (Gcont β m z)
      (z ^ 2 * (((m : ℝ) + 2) ^ 2 - β ^ 2) * wInt β (m + 2) z t +
        ((m : ℝ) + 2) * (2 * (m : ℝ) + 3) * (z - 2) * wInt β (m + 1) z t +
        ((m : ℝ) + 1) * ((m : ℝ) + 2) * wInt β m z t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact Gcont_hasDerivAt β m hz0 hz1 ht
  have i2 := (wInt_intervalIntegrable β (m + 2) hz0 hz1).const_mul
    (z ^ 2 * (((m : ℝ) + 2) ^ 2 - β ^ 2))
  have i1 := (wInt_intervalIntegrable β (m + 1) hz0 hz1).const_mul
    (((m : ℝ) + 2) * (2 * (m : ℝ) + 3) * (z - 2))
  have i0 := (wInt_intervalIntegrable β m hz0 hz1).const_mul
    (((m : ℝ) + 1) * ((m : ℝ) + 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((i2.add i1).add i0)
  have hG0 : Gcont β m z 0 = 0 := by
    unfold Gcont wInt
    simp
  have hG1 : Gcont β m z 1 = 0 := by
    unfold Gcont wInt
    simp
  rw [hG0, hG1, sub_self] at hftc
  rw [intervalIntegral.integral_add (i2.add i1) i0, intervalIntegral.integral_add i2 i1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  exact hftc

private lemma choose_two_mul_succ (m : ℕ) :
    (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
  have h1 : (2 * m + 2) * Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 2) (m + 1) * (m + 1) :=
    Nat.add_one_mul_choose_eq (2 * m + 1) m
  have h2 : (2 * m + 1) * Nat.choose (2 * m) m = Nat.choose (2 * m + 1) m * (m + 1) := by
    have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
      rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
      congr 1; omega
    have hstep := Nat.add_one_mul_choose_eq (2 * m) m
    rw [hsym] at hstep; exact hstep
  rw [show 2 * (m + 1) = 2 * m + 2 by omega, mul_comm (m + 1)]
  calc Nat.choose (2 * m + 2) (m + 1) * (m + 1)
      = (2 * m + 2) * Nat.choose (2 * m + 1) m := h1.symm
    _ = 2 * (Nat.choose (2 * m + 1) m * (m + 1)) := by ring
    _ = 2 * ((2 * m + 1) * Nat.choose (2 * m) m) := by rw [← h2]
    _ = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by ring

private lemma Etilde_rec {β : ℝ} (m : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    Etilde β (m + 2) z =
      (1 - z / 2) * Etilde β (m + 1) z -
        ((((m + 1 : ℕ) : ℝ) ^ 2 - β ^ 2) / (4 * (2 * (m + 1 : ℕ) - 1) * (2 * (m + 1 : ℕ) + 1))) *
          z ^ 2 * Etilde β m z := by
  have hrec := Jint_rec β m hz0 hz1
  have hc1 : cPad β (m + 1) =
      cPad β m * ((((m : ℝ) + 1) ^ 2 - β ^ 2) / ((m : ℝ) + 1) ^ 2) := rfl
  have hc2 : cPad β (m + 2) =
      cPad β (m + 1) * (((((m + 1 : ℕ) : ℝ) + 1) ^ 2 - β ^ 2) / (((m + 1 : ℕ) : ℝ) + 1) ^ 2) := rfl
  have hch1 : ((m + 1 : ℝ) * Nat.choose (2 * (m + 1)) (m + 1)) =
      2 * (2 * (m : ℝ) + 1) * Nat.choose (2 * m) m := by
    exact_mod_cast choose_two_mul_succ m
  have hch2 : ((m + 2 : ℝ) * Nat.choose (2 * (m + 2)) (m + 2)) =
      2 * (2 * ((m + 1 : ℕ) : ℝ) + 1) * Nat.choose (2 * (m + 1)) (m + 1) := by
    exact_mod_cast choose_two_mul_succ (m + 1)
  have hch0 : (Nat.choose (2 * m) m : ℝ) ≠ 0 := (choose_2n_n_pos m).ne'
  have hp_m1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hp_m2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hp_2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have hp_2m3 : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
  have hch1' : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
      2 * (2 * (m : ℝ) + 1) * Nat.choose (2 * m) m / (m + 1) := by
    apply mul_left_cancel₀ hp_m1
    calc (m + 1 : ℝ) * Nat.choose (2 * (m + 1)) (m + 1)
        = 2 * (2 * (m : ℝ) + 1) * Nat.choose (2 * m) m := hch1
      _ = (m + 1 : ℝ) * (2 * (2 * (m : ℝ) + 1) * Nat.choose (2 * m) m / (m + 1)) :=
            (mul_div_cancel₀ _ hp_m1).symm
  have hch2' : (Nat.choose (2 * (m + 2)) (m + 2) : ℝ) =
      2 * (2 * (m : ℝ) + 3) * Nat.choose (2 * (m + 1)) (m + 1) / (m + 2) := by
    apply mul_left_cancel₀ hp_m2
    calc (m + 2 : ℝ) * Nat.choose (2 * (m + 2)) (m + 2)
        = 2 * (2 * ((m + 1 : ℕ) : ℝ) + 1) * Nat.choose (2 * (m + 1)) (m + 1) := hch2
      _ = (m + 2 : ℝ) * (2 * (2 * (m : ℝ) + 3) * Nat.choose (2 * (m + 1)) (m + 1) / (m + 2)) := by
            push_cast; rw [mul_div_cancel₀ _ hp_m2]; ring
  have hE2_rat : Etilde β (m + 2) z =
      (cPad β m * z ^ (2 * m + 1) / Nat.choose (2 * m) m) *
        (((((m : ℝ) + 1) ^ 2 - β ^ 2) / (2 * (m + 1) * (2 * m + 1))) *
          ((((m : ℝ) + 2) ^ 2 - β ^ 2) / (2 * (m + 2) * (2 * m + 3))) * z ^ 4 * Jint β (m + 2) z) := by
    unfold Etilde Erem
    rw [hc2, hc1, hch2', hch1', show 2 * (m + 2) + 1 = (2 * m + 1) + 4 by omega, pow_add]
    push_cast
    field_simp [hch0, hp_m1, hp_m2, hp_2m1, hp_2m3]
    ring
  have hE1_rat : Etilde β (m + 1) z =
      (cPad β m * z ^ (2 * m + 1) / Nat.choose (2 * m) m) *
        (((((m : ℝ) + 1) ^ 2 - β ^ 2) / (2 * (m + 1) * (2 * m + 1))) * z ^ 2 * Jint β (m + 1) z) := by
    unfold Etilde Erem
    rw [hc1, hch1', show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]
    field_simp [hch0, hp_m1, hp_2m1]
  have hE0_rat : Etilde β m z = (cPad β m * z ^ (2 * m + 1) / Nat.choose (2 * m) m) * Jint β m z := by
    unfold Etilde Erem; ring
  rw [hE2_rat, hE1_rat, hE0_rat]
  set C : ℝ := cPad β m * z ^ (2 * m + 1) / Nat.choose (2 * m) m
  have h_num :
      (((((m : ℝ) + 1) ^ 2 - β ^ 2) / (2 * (m + 1) * (2 * m + 1))) *
        ((((m : ℝ) + 2) ^ 2 - β ^ 2) / (2 * (m + 2) * (2 * m + 3))) * z ^ 4 * Jint β (m + 2) z) -
      (1 - z / 2) *
        (((((m : ℝ) + 1) ^ 2 - β ^ 2) / (2 * (m + 1) * (2 * m + 1))) * z ^ 2 * Jint β (m + 1) z) +
      ((((m + 1 : ℕ) : ℝ) ^ 2 - β ^ 2) / (4 * (2 * (m + 1 : ℕ) - 1) * (2 * (m + 1 : ℕ) + 1))) * z ^ 2 * Jint β m z =
      (((((m : ℝ) + 1) ^ 2 - β ^ 2) * z ^ 2) / (4 * (m + 1) * (m + 2) * (2 * m + 1) * (2 * m + 3))) *
        (z ^ 2 * (((m : ℝ) + 2) ^ 2 - β ^ 2) * Jint β (m + 2) z +
          ((m : ℝ) + 2) * (2 * (m : ℝ) + 3) * (z - 2) * Jint β (m + 1) z +
          ((m : ℝ) + 1) * ((m : ℝ) + 2) * Jint β m z) := by
    push_cast
    rw [show 2 * ((m : ℝ) + 1) - 1 = 2 * m + 1 by ring, show 2 * ((m : ℝ) + 1) + 1 = 2 * m + 3 by ring]
    have hd1 : 2 * ((m : ℝ) + 1) * (2 * m + 1) ≠ 0 := by positivity
    have hd2 : 2 * ((m : ℝ) + 2) * (2 * m + 3) ≠ 0 := by positivity
    have hd3 : 4 * (2 * (m : ℝ) + 1) * (2 * m + 3) ≠ 0 := by positivity
    have hd4 : 4 * ((m : ℝ) + 1) * (m + 2) * (2 * m + 1) * (2 * m + 3) ≠ 0 := by positivity
    have hp1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hp2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hp3 : 1 + (m : ℝ) * 2 ≠ 0 := by positivity
    have hp4 : 3 + (m : ℝ) * 2 ≠ 0 := by positivity
    field_simp [hd1, hd2, hd3, hd4, hp1, hp2, hp3, hp4, hp_2m1, hp_2m3]
    ring
  rw [hrec, mul_zero] at h_num
  linear_combination C * h_num

private lemma Etilde_eq_Ptilde_sub_Qtilde {β z : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hz0 : 0 < z) (hz1 : z < 1) :
    ∀ n : ℕ, Etilde β n z = Ptilde β n z - (1 - z) ^ β * Qtilde β n z ∧
      Etilde β (n + 1) z = Ptilde β (n + 1) z - (1 - z) ^ β * Qtilde β (n + 1) z
  | 0 => ⟨Etilde_zero hβ0 hz0 hz1, Etilde_one hz0 hz1⟩
  | m + 1 => by
    obtain ⟨ih0, ih1⟩ := Etilde_eq_Ptilde_sub_Qtilde hβ0 hβ1 hz0 hz1 m
    refine ⟨ih1, ?_⟩
    rw [Etilde_rec m hz0 hz1, ih1, ih0]
    have hP := Xtilde_rec (show 1 ≤ m + 1 by omega) (β := β) (z := z) (int_add_beta_ne_zero hβ0 hβ1)
    have hQ := Xtilde_rec (show 1 ≤ m + 1 by omega) (β := -β) (z := z) (int_sub_beta_ne_zero hβ0 hβ1)
    dsimp only [Ptilde, Qtilde] at hP hQ ⊢
    rw [show m + 1 + 1 = m + 2 by omega, show m + 1 - 1 = m by omega] at hP hQ
    rw [hP, hQ]
    ring

/-- **Exact Euler Beta-Integral Remainder Identity** for `(1 - z)^β` (`0 < β < 1`, `0 < z < 1`). -/
theorem Erem_eq_Ppoly_sub_Qpoly {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (n : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    Erem β n z = Ppoly β n z - (1 - z) ^ β * Qpoly β n z := by
  have h := (Etilde_eq_Ptilde_sub_Qtilde hβ0 hβ1 hz0 hz1 n).1
  unfold Etilde at h
  have hpos : (Nat.choose (2 * n) n : ℝ) ≠ 0 := (choose_2n_n_pos n).ne'
  unfold Ppoly Qpoly
  calc Erem β n z = (Nat.choose (2 * n) n : ℝ) * (Erem β n z / (Nat.choose (2 * n) n : ℝ)) :=
        (mul_div_cancel₀ _ hpos).symm
    _ = (Nat.choose (2 * n) n : ℝ) * (Ptilde β n z - (1 - z) ^ β * Qtilde β n z) := by rw [h]
    _ = (Nat.choose (2 * n) n : ℝ) * Ptilde β n z -
          (1 - z) ^ β * ((Nat.choose (2 * n) n : ℝ) * Qtilde β n z) := by ring

/-- **Strict Positivity and Explicit Lower Bound** for `Jint β n z` on `(0, 1)`. -/
theorem Jint_pos_lower {β : ℝ} (hβ1 : β < 1) (n : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    (1 / 2 : ℝ) * (3 / 16 : ℝ) ^ n ≤ Jint β n z := by
  have hw_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ wInt β n z t := by
    intro t ht
    unfold wInt
    have h1t : 0 ≤ 1 - t := by linarith [ht.2]
    have htz := (one_sub_mul_pos hz0 hz1 ht).le
    exact mul_nonneg (mul_nonneg (pow_nonneg ht.1 n) (pow_nonneg h1t n)) (Real.rpow_nonneg htz _)
  have hw_int : IntervalIntegrable (wInt β n z) MeasureTheory.volume 0 1 :=
    wInt_intervalIntegrable β n hz0 hz1
  have hI1 : IntervalIntegrable (wInt β n z) MeasureTheory.volume 0 (1 / 4) :=
    hw_int.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hI2 : IntervalIntegrable (wInt β n z) MeasureTheory.volume (1 / 4) (3 / 4) :=
    hw_int.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hI3 : IntervalIntegrable (wInt β n z) MeasureTheory.volume (3 / 4) 1 :=
    hw_int.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hsplit : Jint β n z =
      (∫ t in (0 : ℝ)..(1 / 4), wInt β n z t) +
      (∫ t in (1 / 4 : ℝ)..(3 / 4), wInt β n z t) +
      (∫ t in (3 / 4 : ℝ)..1, wInt β n z t) := by
    unfold Jint
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI1.trans hI2) hI3,
      ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
  have h1_nn : 0 ≤ ∫ t in (0 : ℝ)..(1 / 4), wInt β n z t := by
    have := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 4)
      intervalIntegrable_const hI1 fun t ht => hw_nonneg t ⟨ht.1, by linarith [ht.2]⟩
    simpa using this
  have h3_nn : 0 ≤ ∫ t in (3 / 4 : ℝ)..1, wInt β n z t := by
    have := intervalIntegral.integral_mono_on (by norm_num : (3 / 4 : ℝ) ≤ 1)
      intervalIntegrable_const hI3 fun t ht => hw_nonneg t ⟨by linarith [ht.1], ht.2⟩
    simpa using this
  have hmid : (1 / 2 : ℝ) * (3 / 16 : ℝ) ^ n ≤ ∫ t in (1 / 4 : ℝ)..(3 / 4), wInt β n z t := by
    have hlow : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), (3 / 16 : ℝ) ^ n ≤ wInt β n z t := by
      intro t ht
      unfold wInt
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have htz_pos : 0 < 1 - t * z := one_sub_mul_pos hz0 hz1 ht01
      have htz_le1 : 1 - t * z ≤ 1 := by nlinarith [ht01.1, hz0]
      have hexp_neg : β - (n : ℝ) - 1 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hrp_ge1 : (1 : ℝ) ≤ (1 - t * z) ^ (β - (n : ℝ) - 1) := by
        calc (1 : ℝ) = (1 : ℝ) ^ (β - (n : ℝ) - 1) := (Real.one_rpow _).symm
          _ ≤ (1 - t * z) ^ (β - (n : ℝ) - 1) :=
            Real.rpow_le_rpow_of_nonpos htz_pos htz_le1 hexp_neg
      have hprod_ge : (3 / 16 : ℝ) ≤ t * (1 - t) := by nlinarith [ht.1, ht.2]
      have hpow_ge : (3 / 16 : ℝ) ^ n ≤ t ^ n * (1 - t) ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by norm_num) hprod_ge n
      calc (3 / 16 : ℝ) ^ n = (3 / 16 : ℝ) ^ n * 1 := (mul_one _).symm
        _ ≤ (t ^ n * (1 - t) ^ n) * (1 - t * z) ^ (β - (n : ℝ) - 1) :=
          mul_le_mul hpow_ge hrp_ge1 (by norm_num)
            (mul_nonneg (pow_nonneg ht01.1 n) (pow_nonneg (by linarith [ht01.2]) n))
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
      intervalIntegrable_const hI2 hlow
    have hconst : ∫ _ in (1 / 4 : ℝ)..(3 / 4), ((3 / 16 : ℝ) ^ n) = (1 / 2 : ℝ) * (3 / 16 : ℝ) ^ n := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith [hmono, hconst]
  linarith

/-- **Strict Positivity and Two-Sided Bounds** for `Erem β n z` on `(0, 1)`. -/
theorem Erem_bounds {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (n : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    0 < Erem β n z ∧ Erem β n z ≤ β * z ^ (2 * n + 1) / (4 ^ n * (1 - z) ^ (n + 1)) := by
  have h1z : 0 < 1 - z := by linarith
  have hw_upper : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      wInt β n z t ≤ 1 / (4 ^ n * (1 - z) ^ (n + 1)) := by
    intro t ht
    unfold wInt
    have h1t : 0 ≤ 1 - t := by linarith [ht.2]
    have hprod_nonneg : 0 ≤ t * (1 - t) := mul_nonneg ht.1 h1t
    have hprod_le : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * t - 1)]
    have hpow_le : t ^ n * (1 - t) ^ n ≤ 1 / 4 ^ n := by
      calc t ^ n * (1 - t) ^ n = (t * (1 - t)) ^ n := (mul_pow t (1 - t) n).symm
        _ ≤ (1 / 4 : ℝ) ^ n := pow_le_pow_left₀ hprod_nonneg hprod_le n
        _ = 1 / 4 ^ n := by rw [one_div, one_div, inv_pow]
    have htz_ge : 1 - z ≤ 1 - t * z := by
      have := mul_le_mul_of_nonneg_right ht.2 hz0.le
      linarith
    have hrp_le1 : (1 - t * z) ^ (β - (n : ℝ) - 1) ≤ (1 - z) ^ (β - (n : ℝ) - 1) :=
      Real.rpow_le_rpow_of_nonpos h1z htz_ge (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hrp_le2 : (1 - z) ^ (β - (n : ℝ) - 1) ≤ (1 - z) ^ (-(n : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_ge h1z (by linarith) (by linarith)
    have hrp_eq : (1 - z) ^ (-(n : ℝ) - 1) = 1 / (1 - z) ^ (n + 1) := by
      rw [show -(n : ℝ) - 1 = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg h1z.le, Real.rpow_natCast, one_div]
    have hrp_le : (1 - t * z) ^ (β - (n : ℝ) - 1) ≤ 1 / (1 - z) ^ (n + 1) :=
      le_trans hrp_le1 (hrp_le2.trans_eq hrp_eq)
    calc t ^ n * (1 - t) ^ n * (1 - t * z) ^ (β - (n : ℝ) - 1)
        ≤ (1 / 4 ^ n) * (1 / (1 - z) ^ (n + 1)) :=
          mul_le_mul hpow_le hrp_le (Real.rpow_nonneg (one_sub_mul_pos hz0 hz1 ht).le _) (by positivity)
      _ = 1 / (4 ^ n * (1 - z) ^ (n + 1)) := by rw [one_div_mul_one_div]
  have hJ_pos : 0 < Jint β n z := lt_of_lt_of_le (by positivity) (Jint_pos_lower hβ1 n hz0 hz1)
  have hJ1 : Jint β n z ≤ 1 / (4 ^ n * (1 - z) ^ (n + 1)) := by
    unfold Jint
    have hic : IntervalIntegrable (fun _ : ℝ => 1 / (4 ^ n * (1 - z) ^ (n + 1))) MeasureTheory.volume 0 1 :=
      intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (wInt_intervalIntegrable β n hz0 hz1) hic hw_upper
    simpa using hmono
  obtain ⟨hc_pos, hc_le⟩ := cPad_bounds hβ0 hβ1 n
  have hzpow : 0 < z ^ (2 * n + 1) := pow_pos hz0 _
  unfold Erem
  refine ⟨mul_pos (mul_pos hc_pos hzpow) hJ_pos, ?_⟩
  calc cPad β n * z ^ (2 * n + 1) * Jint β n z
      ≤ (β * z ^ (2 * n + 1)) * (1 / (4 ^ n * (1 - z) ^ (n + 1))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc_le hzpow.le) hJ1 hJ_pos.le (by positivity)
    _ = β * z ^ (2 * n + 1) / (4 ^ n * (1 - z) ^ (n + 1)) := by ring

/-! ## 3. Polynomial Expansions, Exact Degree, and Archimedean Magnitude Bounds -/

private lemma choose_2n_n_mul_cRatio (n j : ℕ) :
    (Nat.choose (2 * n) n : ℝ) * cRatio n j = (Nat.choose (2 * n - j) n : ℝ) := by
  dsimp [cRatio]
  exact mul_div_cancel₀ _ (choose_2n_n_pos n).ne'

/-- Explicit `j`-th coefficient of `Ppoly β n z` as a degree-`n` polynomial in `z`. -/
noncomputable def Pcoeff (β : ℝ) (n j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * gbinom ((n : ℝ) + β) j * (Nat.choose (2 * n - j) n : ℝ)

/-- Explicit `j`-th coefficient of `Qpoly β n z` as a degree-`n` polynomial in `z`. -/
noncomputable def Qcoeff (β : ℝ) (n j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * gbinom ((n : ℝ) - β) j * (Nat.choose (2 * n - j) n : ℝ)

theorem Ppoly_eq_sum (β : ℝ) (n : ℕ) (z : ℝ) :
    Ppoly β n z = ∑ j ∈ Finset.range (n + 1), Pcoeff β n j * z ^ j := by
  unfold Ppoly Ptilde Xtilde Pcoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [padeTerm, hj_le, ↓reduceIte]
  rw [← choose_2n_n_mul_cRatio n j, show (-z) ^ j = (-1 : ℝ) ^ j * z ^ j by rw [← mul_pow]; ring_nf]
  ring

theorem Qpoly_eq_sum (β : ℝ) (n : ℕ) (z : ℝ) :
    Qpoly β n z = ∑ j ∈ Finset.range (n + 1), Qcoeff β n j * z ^ j := by
  unfold Qpoly Qtilde Xtilde Qcoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [padeTerm, hj_le, ↓reduceIte]
  rw [← choose_2n_n_mul_cRatio n j, show (n : ℝ) + (-β) = (n : ℝ) - β by ring,
    show (-z) ^ j = (-1 : ℝ) ^ j * z ^ j by rw [← mul_pow]; ring_nf]
  ring

private lemma fall_ne_zero_of_non_int {x : ℝ} (hx : ∀ j : ℕ, x - (j : ℝ) ≠ 0) :
    ∀ k : ℕ, fall x k ≠ 0
  | 0 => by simp [fall]
  | k + 1 => mul_ne_zero (fall_ne_zero_of_non_int hx k) (hx k)

/-- Exact degree `n`: the leading (`z^n`) coefficient of `Ppoly β n` is non-zero for `0 < β < 1`. -/
theorem Pcoeff_leading_ne_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    Pcoeff β n n ≠ 0 := by
  unfold Pcoeff gbinom
  have h1 : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h2 : fall ((n : ℝ) + β) n ≠ 0 :=
    fall_ne_zero_of_non_int (fun j => beta_sub_nat_ne_zero (int_add_beta_ne_zero hβ0 hβ1) n j) n
  have h3 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h4 : (Nat.choose (2 * n - n) n : ℝ) ≠ 0 := by
    rw [show 2 * n - n = n by omega, Nat.choose_self]
    norm_num
  exact mul_ne_zero (mul_ne_zero h1 (div_ne_zero h2 h3)) h4

/-- Exact degree `n`: the leading (`z^n`) coefficient of `Qpoly β n` is non-zero for `0 < β < 1`. -/
theorem Qcoeff_leading_ne_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    Qcoeff β n n ≠ 0 := by
  unfold Qcoeff gbinom
  have h1 : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h2 : fall ((n : ℝ) - β) n ≠ 0 := by
    rw [show (n : ℝ) - β = (n : ℝ) + (-β) by ring]
    exact fall_ne_zero_of_non_int (fun j => beta_sub_nat_ne_zero (int_sub_beta_ne_zero hβ0 hβ1) n j) n
  have h3 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h4 : (Nat.choose (2 * n - n) n : ℝ) ≠ 0 := by
    rw [show 2 * n - n = n by omega, Nat.choose_self]
    norm_num
  exact mul_ne_zero (mul_ne_zero h1 (div_ne_zero h2 h3)) h4

private lemma gbinom_add_beta_nonneg_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    ∀ j ≤ n, 0 ≤ gbinom ((n : ℝ) + β) j ∧ gbinom ((n : ℝ) + β) j ≤ (Nat.choose (n + 1) j : ℝ)
  | 0, _ => by simp [gbinom, fall]
  | j + 1, hj => by
    obtain ⟨h0, hle⟩ := gbinom_add_beta_nonneg_le hβ0 hβ1 n j (by omega)
    rw [gbinom_step_right]
    have hjr : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hfac_nonneg : 0 ≤ ((n : ℝ) + β - j) / (j + 1) := by
      have : (0 : ℝ) ≤ n + β - j := by linarith
      positivity
    have hfac_le : ((n : ℝ) + β - j) / (j + 1) ≤ ((n + 1 : ℝ) - j) / (j + 1) := by
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hch : (((n + 1 : ℝ) - j) / (j + 1)) * (Nat.choose (n + 1) j : ℝ) =
        (Nat.choose (n + 1) (j + 1) : ℝ) := by
      have hnat := Nat.choose_succ_right_eq (n + 1) j
      have hcast : (Nat.choose (n + 1) (j + 1) : ℝ) * ((j : ℝ) + 1) =
          (Nat.choose (n + 1) j : ℝ) * ((n + 1 : ℝ) - j) := by
        have hj1 : j ≤ n + 1 := by omega
        have h := congr_arg (Nat.cast : ℕ → ℝ) hnat
        push_cast at h
        rw [Nat.cast_sub hj1] at h
        push_cast at h
        exact h
      have hj1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
      apply mul_left_cancel₀ hj1_ne
      calc ((j : ℝ) + 1) * ((((n + 1 : ℝ) - j) / (j + 1)) * Nat.choose (n + 1) j)
          = (Nat.choose (n + 1) j : ℝ) * ((n + 1 : ℝ) - j) * (((j : ℝ) + 1) / ((j : ℝ) + 1)) := by ring
        _ = (Nat.choose (n + 1) j : ℝ) * ((n + 1 : ℝ) - j) * 1 := by rw [div_self hj1_ne]
        _ = (Nat.choose (n + 1) (j + 1) : ℝ) * ((j : ℝ) + 1) := by rw [← hcast, mul_one]
        _ = ((j : ℝ) + 1) * Nat.choose (n + 1) (j + 1) := by ring
    refine ⟨mul_nonneg hfac_nonneg h0, ?_⟩
    calc (((n : ℝ) + β - j) / (j + 1)) * gbinom ((n : ℝ) + β) j
        ≤ (((n + 1 : ℝ) - j) / (j + 1)) * (Nat.choose (n + 1) j : ℝ) :=
          mul_le_mul hfac_le hle h0 (div_nonneg (by linarith) (by positivity))
      _ = (Nat.choose (n + 1) (j + 1) : ℝ) := hch

private lemma gbinom_sub_beta_nonneg_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    ∀ j ≤ n, 0 ≤ gbinom ((n : ℝ) - β) j ∧ gbinom ((n : ℝ) - β) j ≤ (Nat.choose n j : ℝ)
  | 0, _ => by simp [gbinom, fall]
  | j + 1, hj => by
    obtain ⟨h0, hle⟩ := gbinom_sub_beta_nonneg_le hβ0 hβ1 n j (by omega)
    rw [gbinom_step_right]
    have hjr : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hfac_nonneg : 0 ≤ ((n : ℝ) - β - j) / (j + 1) := by
      have : (0 : ℝ) ≤ n - β - j := by linarith
      positivity
    have hfac_le : ((n : ℝ) - β - j) / (j + 1) ≤ ((n : ℝ) - j) / (j + 1) := by
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hch : (((n : ℝ) - j) / (j + 1)) * (Nat.choose n j : ℝ) =
        (Nat.choose n (j + 1) : ℝ) := by
      have hnat := Nat.choose_succ_right_eq n j
      have hcast : (Nat.choose n (j + 1) : ℝ) * ((j : ℝ) + 1) =
          (Nat.choose n j : ℝ) * ((n : ℝ) - j) := by
        have hj1 : j ≤ n := by omega
        have h := congr_arg (Nat.cast : ℕ → ℝ) hnat
        push_cast at h
        rw [Nat.cast_sub hj1] at h
        exact h
      have hj1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
      apply mul_left_cancel₀ hj1_ne
      calc ((j : ℝ) + 1) * ((((n : ℝ) - j) / (j + 1)) * Nat.choose n j)
          = (Nat.choose n j : ℝ) * ((n : ℝ) - j) * (((j : ℝ) + 1) / ((j : ℝ) + 1)) := by ring
        _ = (Nat.choose n j : ℝ) * ((n : ℝ) - j) * 1 := by rw [div_self hj1_ne]
        _ = (Nat.choose n (j + 1) : ℝ) * ((j : ℝ) + 1) := by rw [← hcast, mul_one]
        _ = ((j : ℝ) + 1) * Nat.choose n (j + 1) := by ring
    refine ⟨mul_nonneg hfac_nonneg h0, ?_⟩
    calc (((n : ℝ) - β - j) / (j + 1)) * gbinom ((n : ℝ) - β) j
        ≤ (((n : ℝ) - j) / (j + 1)) * (Nat.choose n j : ℝ) :=
          mul_le_mul hfac_le hle h0 (div_nonneg (by linarith) (by positivity))
      _ = (Nat.choose n (j + 1) : ℝ) := hch

theorem Ppoly_abs_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) (z : ℝ) :
    |Ppoly β n z| ≤ 4 ^ n * (1 + |z|) ^ (n + 1) := by
  rw [Ppoly_eq_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ j ∈ Finset.range (n + 1),
      |Pcoeff β n j * z ^ j| ≤ (4 : ℝ) ^ n * ((Nat.choose (n + 1) j : ℝ) * |z| ^ j) := by
    intro j hj
    have hj_le : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    obtain ⟨hg0, hgle⟩ := gbinom_add_beta_nonneg_le hβ0 hβ1 n j hj_le
    have hch_le : (Nat.choose (2 * n - j) n : ℝ) ≤ (4 : ℝ) ^ n := by
      have h1 : Nat.choose (2 * n - j) n ≤ Nat.choose (2 * n) n :=
        Nat.choose_le_choose n (by omega)
      have h2 : Nat.choose (2 * n) n ≤ 2 ^ (2 * n) := Nat.choose_le_two_pow (2 * n) n
      have h3 : (2 ^ (2 * n) : ℝ) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
      calc (Nat.choose (2 * n - j) n : ℝ) ≤ (Nat.choose (2 * n) n : ℝ) := by exact_mod_cast h1
        _ ≤ (2 ^ (2 * n) : ℝ) := by exact_mod_cast h2
        _ = (4 : ℝ) ^ n := h3
    unfold Pcoeff
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hg0, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    calc gbinom ((n : ℝ) + β) j * (Nat.choose (2 * n - j) n : ℝ) * |z| ^ j
        ≤ (Nat.choose (n + 1) j : ℝ) * (4 : ℝ) ^ n * |z| ^ j :=
          mul_le_mul_of_nonneg_right (mul_le_mul hgle hch_le (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (pow_nonneg (abs_nonneg z) j)
      _ = (4 : ℝ) ^ n * ((Nat.choose (n + 1) j : ℝ) * |z| ^ j) := by ring
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : ∑ j ∈ Finset.range (n + 1), (Nat.choose (n + 1) j : ℝ) * |z| ^ j ≤
      ∑ j ∈ Finset.range (n + 2), |z| ^ j * (1 : ℝ) ^ (n + 1 - j) * (Nat.choose (n + 1) j : ℝ) := by
    conv_rhs => rw [Finset.sum_range_succ]
    have hcongr : ∑ j ∈ Finset.range (n + 1), (Nat.choose (n + 1) j : ℝ) * |z| ^ j =
        ∑ j ∈ Finset.range (n + 1), |z| ^ j * (1 : ℝ) ^ (n + 1 - j) * (Nat.choose (n + 1) j : ℝ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_comm]
    rw [hcongr]
    have hlast : 0 ≤ |z| ^ (n + 1) * (1 : ℝ) ^ (n + 1 - (n + 1)) * (Nat.choose (n + 1) (n + 1) : ℝ) := by
      positivity
    linarith
  have hbin : (|z| + 1 : ℝ) ^ (n + 1) =
      ∑ j ∈ Finset.range (n + 2), |z| ^ j * (1 : ℝ) ^ (n + 1 - j) * (Nat.choose (n + 1) j : ℝ) :=
    add_pow |z| (1 : ℝ) (n + 1)
  linarith [hsub, hbin, show (1 + |z| : ℝ) ^ (n + 1) = (|z| + 1 : ℝ) ^ (n + 1) by ring]

theorem Qpoly_abs_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) (z : ℝ) :
    |Qpoly β n z| ≤ 4 ^ n * (1 + |z|) ^ n := by
  rw [Qpoly_eq_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ j ∈ Finset.range (n + 1),
      |Qcoeff β n j * z ^ j| ≤ (4 : ℝ) ^ n * ((Nat.choose n j : ℝ) * |z| ^ j) := by
    intro j hj
    have hj_le : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    obtain ⟨hg0, hgle⟩ := gbinom_sub_beta_nonneg_le hβ0 hβ1 n j hj_le
    have hch_le : (Nat.choose (2 * n - j) n : ℝ) ≤ (4 : ℝ) ^ n := by
      have h1 : Nat.choose (2 * n - j) n ≤ Nat.choose (2 * n) n :=
        Nat.choose_le_choose n (by omega)
      have h2 : Nat.choose (2 * n) n ≤ 2 ^ (2 * n) := Nat.choose_le_two_pow (2 * n) n
      have h3 : (2 ^ (2 * n) : ℝ) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
      calc (Nat.choose (2 * n - j) n : ℝ) ≤ (Nat.choose (2 * n) n : ℝ) := by exact_mod_cast h1
        _ ≤ (2 ^ (2 * n) : ℝ) := by exact_mod_cast h2
        _ = (4 : ℝ) ^ n := h3
    unfold Qcoeff
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hg0, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    calc gbinom ((n : ℝ) - β) j * (Nat.choose (2 * n - j) n : ℝ) * |z| ^ j
        ≤ (Nat.choose n j : ℝ) * (4 : ℝ) ^ n * |z| ^ j :=
          mul_le_mul_of_nonneg_right (mul_le_mul hgle hch_le (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (pow_nonneg (abs_nonneg z) j)
      _ = (4 : ℝ) ^ n * ((Nat.choose n j : ℝ) * |z| ^ j) := by ring
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcongr : ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * |z| ^ j =
      ∑ j ∈ Finset.range (n + 1), |z| ^ j * (1 : ℝ) ^ (n - j) * (Nat.choose n j : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  rw [hcongr, ← add_pow |z| (1 : ℝ) n]
  rw [show (|z| + 1 : ℝ) ^ n = (1 + |z| : ℝ) ^ n by ring]

/-! ## 4. General Odd-`k` (`k = 2*r + 1 ≥ 3`) `k`-adic Denominator Bounds -/

private lemma prime_sub_one_mul_sum_div_pow_le {p : ℕ} (hp : 2 ≤ p) (j : ℕ) :
    ∀ b : ℕ, (p - 1) * (∑ i ∈ Finset.Ico 1 (b + 1), j / p ^ i) + j / p ^ b ≤ j
  | 0 => by simp
  | b + 1 => by
    have ih := prime_sub_one_mul_sum_div_pow_le hp j b
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ b + 1)]
    have hdiv : j / p ^ (b + 1) = (j / p ^ b) / p := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have hp_le : p * (j / p ^ (b + 1)) ≤ j / p ^ b := by
      rw [hdiv]
      exact Nat.mul_div_le (j / p ^ b) p
    have hsplit : (p - 1) * (j / p ^ (b + 1)) + j / p ^ (b + 1) = p * (j / p ^ (b + 1)) := by
      have : p = (p - 1) + 1 := by omega
      calc (p - 1) * (j / p ^ (b + 1)) + j / p ^ (b + 1)
          = ((p - 1) + 1) * (j / p ^ (b + 1)) := by ring
        _ = p * (j / p ^ (b + 1)) := by rw [← this]
    rw [mul_add]
    omega

/-- Legendre bound for every prime `p`: `(p - 1) * v_p(j!) ≤ j`. -/
theorem prime_sub_one_mul_padicVal_factorial_le {p : ℕ} (hp : Nat.Prime p) (j : ℕ) :
    (p - 1) * padicValNat p j.factorial ≤ j := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hlt : Nat.log p j < j + 1 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have h1 : j < p ^ (j + 1) := lt_trans (Nat.lt_succ_self j) (Nat.lt_pow_self hp.one_lt)
      exact (Nat.log_lt_iff_lt_pow hp.one_lt hj.ne').mpr h1
  rw [padicValNat_factorial hlt]
  exact le_trans (Nat.le_add_right _ _) (prime_sub_one_mul_sum_div_pow_le hp2 j j)

private lemma factorial_dvd_prod_sub (A : ℤ) (j : ℕ) :
    (j.factorial : ℤ) ∣ ∏ i ∈ Finset.range j, (A - (i : ℤ)) := by
  by_cases hA0 : 0 ≤ A
  · set aNat : ℕ := A.toNat
    have ha_eq : (aNat : ℤ) = A := Int.toNat_of_nonneg hA0
    by_cases hjn : j ≤ aNat + 1
    · have hprod : ∏ i ∈ Finset.range j, (A - (i : ℤ)) = (aNat.descFactorial j : ℤ) := by
        rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hi_lt : i < j := Finset.mem_range.mp hi
        have hi_le : i ≤ aNat := by omega
        rw [Nat.cast_sub hi_le, ha_eq]
      rw [hprod]
      exact_mod_cast Nat.factorial_dvd_descFactorial aNat j
    · have ha_lt : aNat ∈ Finset.range j := Finset.mem_range.mpr (by omega)
      have hzero : ∏ i ∈ Finset.range j, (A - (i : ℤ)) = 0 :=
        Finset.prod_eq_zero ha_lt (by rw [← ha_eq]; ring)
      rw [hzero]
      exact dvd_zero _
  · set m : ℕ := (-A).toNat
    have hm_eq : (m : ℤ) = -A := Int.toNat_of_nonneg (by omega)
    have hprod : ∏ i ∈ Finset.range j, (A - (i : ℤ)) = (-1 : ℤ) ^ j * (m.ascFactorial j : ℤ) := by
      rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
      calc ∏ i ∈ Finset.range j, (A - (i : ℤ))
          = ∏ i ∈ Finset.range j, ((-1 : ℤ) * ((m : ℤ) + (i : ℤ))) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [hm_eq]; ring
        _ = (∏ _ ∈ Finset.range j, (-1 : ℤ)) * ∏ i ∈ Finset.range j, ((m : ℤ) + (i : ℤ)) :=
              Finset.prod_mul_distrib
        _ = (-1 : ℤ) ^ j * ∏ i ∈ Finset.range j, ((m + i : ℕ) : ℤ) := by
              simp [Finset.prod_const, Finset.card_range]
    rw [hprod]
    exact dvd_mul_of_dvd_right (by exact_mod_cast Nat.factorial_dvd_ascFactorial m j) _

private lemma prod_sub_mul_dvd {M : ℤ} (f g : ℕ → ℤ) (s : Finset ℕ)
    (h : ∀ i ∈ s, M ∣ f i - g i) : M ∣ (∏ i ∈ s, f i) - ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hid : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

private lemma nat_prod_dvd_of_coprime {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → ℕ} {N : ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ s, f a ∣ N) :
    (∏ a ∈ s, f a) ∣ N := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : f a ∣ N := hdvd a (Finset.mem_insert_self a s)
    have h2 : (∏ b ∈ s, f b) ∣ N :=
      ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
        (fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
    have hc : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    exact hc.mul_dvd_of_dvd_of_dvd h1 h2

/-- **Composite Odd-`k` Factorial Clearing**: for any odd `k ≥ 3` (prime or composite) and `j ≤ n`,
`j! ∣ k ^ (n / 2) * ∏_{i < j} (a - k * i)`. -/
theorem factorial_dvd_odd_k_pow_mul_prod {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (a : ℤ) {n j : ℕ} (hj : j ≤ n) :
    (j.factorial : ℤ) ∣ (k : ℤ) ^ (n / 2) * ∏ i ∈ Finset.range j, (a - (k : ℤ) * (i : ℤ)) := by
  classical
  set S := j.factorial.primeFactors
  set P : ℕ := ∏ p ∈ S.filter (fun p => p ∣ k), p ^ (j.factorial.factorization p)
  set M : ℕ := ∏ p ∈ S.filter (fun p => ¬ p ∣ k), p ^ (j.factorial.factorization p)
  have hPM : P * M = j.factorial := by
    dsimp only [P, M]
    rw [Finset.prod_filter_mul_prod_filter_not]
    have hprod := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero j)
    simpa [Finsupp.prod, S, Nat.support_factorization] using hprod
  have hP_dvd : P ∣ k ^ (n / 2) := by
    dsimp only [P]
    refine nat_prod_dvd_of_coprime ?_ ?_
    · intro p hp q hq hpq
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      exact (hp_prime.coprime_iff_not_dvd.mpr (fun hdvd => hpq ((Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hdvd))).pow _ _
    · intro p hp
      have hp_mem := Finset.mem_filter.mp hp
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem.1
      have hp_dvd_k : p ∣ k := hp_mem.2
      have hp_ne_two : p ≠ 2 := by
        intro h2
        subst h2
        obtain ⟨t, rfl⟩ := hk_odd
        omega
      have hp3 : 3 ≤ p := by
        have := hp_prime.two_le
        omega
      have hleg := prime_sub_one_mul_padicVal_factorial_le hp_prime j
      have hv_eq : j.factorial.factorization p = padicValNat p j.factorial :=
        Nat.factorization_def j.factorial hp_prime
      have hv_le : j.factorial.factorization p ≤ n / 2 := by
        rw [hv_eq]
        have : 2 * padicValNat p j.factorial ≤ (p - 1) * padicValNat p j.factorial :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      exact dvd_trans (Nat.pow_dvd_pow p hv_le) (pow_dvd_pow_of_dvd hp_dvd_k (n / 2))
  have hcop : Nat.Coprime k M := by
    dsimp only [M]
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hp_mem := Finset.mem_filter.mp hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem.1
    exact (hp_prime.coprime_iff_not_dvd.mpr hp_mem.2).symm.pow_right _
  have hM_dvd : (M : ℤ) ∣ ∏ i ∈ Finset.range j, (a - (k : ℤ) * (i : ℤ)) := by
    have hbez := Int.gcd_eq_gcd_ab (k : ℤ) (M : ℤ)
    have hgcd1 : Int.gcd (k : ℤ) (M : ℤ) = 1 := by exact_mod_cast hcop
    rw [hgcd1, Nat.cast_one] at hbez
    set x := Int.gcdA (k : ℤ) (M : ℤ)
    set y := Int.gcdB (k : ℤ) (M : ℤ)
    set A := a * x
    have hcongr : ∀ i ∈ Finset.range j, (M : ℤ) ∣ ((k : ℤ) * (A - (i : ℤ)) - (a - (k : ℤ) * (i : ℤ))) := by
      intro i _
      refine ⟨-(a * y), ?_⟩
      dsimp [A]
      linear_combination -a * hbez
    have hdiff := prod_sub_mul_dvd (fun i => (k : ℤ) * (A - (i : ℤ))) (fun i => a - (k : ℤ) * (i : ℤ))
      (Finset.range j) hcongr
    have hkA : ∏ i ∈ Finset.range j, ((k : ℤ) * (A - (i : ℤ))) =
        (k : ℤ) ^ j * ∏ i ∈ Finset.range j, (A - (i : ℤ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hMdvd_fac : (M : ℤ) ∣ (j.factorial : ℤ) :=
      ⟨(P : ℤ), by exact_mod_cast hPM.symm.trans (mul_comm P M)⟩
    have hMdvd_kA : (M : ℤ) ∣ ∏ i ∈ Finset.range j, ((k : ℤ) * (A - (i : ℤ))) := by
      rw [hkA]
      exact dvd_mul_of_dvd_right (dvd_trans hMdvd_fac (factorial_dvd_prod_sub A j)) _
    have hsub : (∏ i ∈ Finset.range j, (a - (k : ℤ) * (i : ℤ))) =
        (∏ i ∈ Finset.range j, ((k : ℤ) * (A - (i : ℤ)))) -
          ((∏ i ∈ Finset.range j, ((k : ℤ) * (A - (i : ℤ)))) - ∏ i ∈ Finset.range j, (a - (k : ℤ) * (i : ℤ))) := by
      ring
    rw [hsub]
    exact dvd_sub hMdvd_kA hdiff
  rw [← hPM, Nat.cast_mul]
  exact mul_dvd_mul (by exact_mod_cast hP_dvd) hM_dvd

private lemma k_pow_mul_fall_eq (k n : ℕ) (β : ℝ) (s : ℤ) (hβs : (k : ℝ) * β = (s : ℝ)) :
    ∀ j : ℕ, (k : ℝ) ^ j * fall ((n : ℝ) + β) j =
      ((∏ i ∈ Finset.range j, (((k : ℤ) * (n : ℤ) + s) - (k : ℤ) * (i : ℤ)) : ℤ) : ℝ)
  | 0 => by simp [fall]
  | j + 1 => by
    have ih := k_pow_mul_fall_eq k n β s hβs j
    rw [pow_succ', fall, Finset.prod_range_succ, Int.cast_mul]
    push_cast
    calc (k : ℝ) * (k : ℝ) ^ j * (fall ((n : ℝ) + β) j * ((n : ℝ) + β - j))
        = ((k : ℝ) ^ j * fall ((n : ℝ) + β) j) * ((k : ℝ) * (n : ℝ) + (k : ℝ) * β - (k : ℝ) * j) := by ring
      _ = ((∏ i ∈ Finset.range j, (((k : ℤ) * (n : ℤ) + s) - (k : ℤ) * (i : ℤ)) : ℤ) : ℝ) *
            (((k : ℝ) * (n : ℝ) + (s : ℝ)) - (k : ℝ) * (j : ℝ)) := by rw [ih, hβs]
      _ = _ := by push_cast; ring

theorem exists_int_odd_k_pow_mul_gbinom {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (n j : ℕ) (hj : j ≤ n) (β : ℝ) (s : ℤ) (hβs : (k : ℝ) * β = (s : ℝ)) :
    ∃ c : ℤ, (c : ℝ) = (k : ℝ) ^ (n / 2) * (k : ℝ) ^ j * gbinom ((n : ℝ) + β) j := by
  have hdvd := factorial_dvd_odd_k_pow_mul_prod hk_odd hk3 ((k : ℤ) * (n : ℤ) + s) hj
  rcases hdvd with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  have hfac_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hcr : (j.factorial : ℝ) * (c : ℝ) =
      (k : ℝ) ^ (n / 2) *
        ((∏ i ∈ Finset.range j, (((k : ℤ) * (n : ℤ) + s) - (k : ℤ) * (i : ℤ)) : ℤ) : ℝ) := by
    have hc' : ((j.factorial : ℤ) : ℝ) * (c : ℝ) =
        (((k : ℤ) ^ (n / 2) : ℤ) : ℝ) *
          ((∏ i ∈ Finset.range j, (((k : ℤ) * (n : ℤ) + s) - (k : ℤ) * (i : ℤ)) : ℤ) : ℝ) := by
      rw [← Int.cast_mul, ← Int.cast_mul, hc]
    simpa using hc'
  rw [← k_pow_mul_fall_eq k n β s hβs j] at hcr
  apply mul_left_cancel₀ hfac_ne
  unfold gbinom
  calc (j.factorial : ℝ) * (c : ℝ)
      = (k : ℝ) ^ (n / 2) * ((k : ℝ) ^ j * fall ((n : ℝ) + β) j) := hcr
    _ = (k : ℝ) ^ (n / 2) * (k : ℝ) ^ j * ((j.factorial : ℝ) * (fall ((n : ℝ) + β) j / (j.factorial : ℝ))) := by
          rw [mul_div_cancel₀ _ hfac_ne]; ring
    _ = (j.factorial : ℝ) * ((k : ℝ) ^ (n / 2) * (k : ℝ) ^ j * (fall ((n : ℝ) + β) j / (j.factorial : ℝ))) := by ring

/-! ## 5. Specialization to `(1 - z)^(2 / k)` for Arbitrary Odd `k = 2 * r + 1 ≥ 3` -/

/-- Padé numerator polynomial `P_n(k, z)` for `(1 - z) ^ (2 / k)`. -/
noncomputable def P_k (k n : ℕ) (z : ℝ) : ℝ := Ppoly ((2 : ℝ) / (k : ℝ)) n z

/-- Padé denominator polynomial `Q_n(k, z)` for `(1 - z) ^ (2 / k)`. -/
noncomputable def Q_k (k n : ℕ) (z : ℝ) : ℝ := Qpoly ((2 : ℝ) / (k : ℝ)) n z

/-- Euler Beta-integral remainder `R_n(k, z)` for `(1 - z) ^ (2 / k)`. -/
noncomputable def R_k (k n : ℕ) (z : ℝ) : ℝ := Erem ((2 : ℝ) / (k : ℝ)) n z

lemma two_div_k_bounds {k : ℕ} (hk3 : 3 ≤ k) :
    0 < (2 : ℝ) / (k : ℝ) ∧ (2 : ℝ) / (k : ℝ) < 1 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk3r : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  refine ⟨div_pos (by norm_num) hk_pos, ?_⟩
  rw [div_lt_one hk_pos]
  linarith

/-- **Exact Remainder Identity for `(1 - z)^(2 / k)`** (`k = 2*r + 1 ≥ 3`, `z ∈ (0, 1)`). -/
theorem R_k_eq_P_k_sub_Q_k {k : ℕ} (hk3 : 3 ≤ k) (n : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    R_k k n z = P_k k n z - (1 - z) ^ ((2 : ℝ) / (k : ℝ)) * Q_k k n z := by
  obtain ⟨h0, h1⟩ := two_div_k_bounds hk3
  exact Erem_eq_Ppoly_sub_Qpoly h0 h1 n hz0 hz1

/-- **Positivity & Explicit Upper Bound for `R_n(k, z)` on `(0, 1)`** (`k = 2*r + 1 ≥ 3`). -/
theorem R_k_bounds {k : ℕ} (hk3 : 3 ≤ k) (n : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    0 < R_k k n z ∧ R_k k n z ≤ ((2 : ℝ) / (k : ℝ)) * z ^ (2 * n + 1) / (4 ^ n * (1 - z) ^ (n + 1)) := by
  obtain ⟨h0, h1⟩ := two_div_k_bounds hk3
  exact Erem_bounds h0 h1 n hz0 hz1

/-- **Strict Positivity of `R_n(k, z)` on `(0, 1)`** (parametrized by `k = 2 * r + 1`, `r ≥ 1`). -/
theorem R_odd_pos {r : ℕ} (hr : 1 ≤ r) (n : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    0 < R_k (2 * r + 1) n z :=
  (R_k_bounds (by omega : 3 ≤ 2 * r + 1) n hz0 hz1).1

/-- **Wronskian Non-Vanishing for `(1 - z)^(2 / k)`** (`k = 2 * r + 1 ≥ 3`, `z ≠ 0`). -/
theorem odd_k_wronskian_ne_zero {r : ℕ} (hr : 1 ≤ r) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    P_k (2 * r + 1) (n + 1) z * Q_k (2 * r + 1) n z -
      P_k (2 * r + 1) n z * Q_k (2 * r + 1) (n + 1) z ≠ 0 := by
  obtain ⟨h0, h1⟩ := two_div_k_bounds (by omega : 3 ≤ 2 * r + 1)
  exact Ppoly_Qpoly_det_ne_zero h0 h1 n hz

/-- **Wronskian Sign for `(1 - z)^(2 / k)`** (`k = 2 * r + 1 ≥ 3`, `z > 0`). -/
theorem odd_k_wronskian_neg {r : ℕ} (hr : 1 ≤ r) (n : ℕ) {z : ℝ} (hz : 0 < z) :
    P_k (2 * r + 1) (n + 1) z * Q_k (2 * r + 1) n z -
      P_k (2 * r + 1) n z * Q_k (2 * r + 1) (n + 1) z < 0 := by
  obtain ⟨h0, h1⟩ := two_div_k_bounds (by omega : 3 ≤ 2 * r + 1)
  exact Ppoly_Qpoly_det_neg h0 h1 n hz

/-- **Archimedean Magnitude Bounds** for `P_k` and `Q_k`. -/
theorem P_k_abs_le {k : ℕ} (hk3 : 3 ≤ k) (n : ℕ) (z : ℝ) :
    |P_k k n z| ≤ 4 ^ n * (1 + |z|) ^ (n + 1) := by
  obtain ⟨h0, h1⟩ := two_div_k_bounds hk3
  exact Ppoly_abs_le h0 h1 n z

theorem Q_k_abs_le {k : ℕ} (hk3 : 3 ≤ k) (n : ℕ) (z : ℝ) :
    |Q_k k n z| ≤ 4 ^ n * (1 + |z|) ^ n := by
  obtain ⟨h0, h1⟩ := two_div_k_bounds hk3
  exact Qpoly_abs_le h0 h1 n z

/-- **General Rational Denominator Bound for `P_k`**:
for any odd `k ≥ 3` and rational `z = A / B` (`B ≠ 0`),
`k ^ (n / 2) * (k * B) ^ n * P_k k n (A / B) ∈ ℤ`. -/
theorem exists_int_P_k_at_rat {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (n : ℕ) (A B : ℤ) (hB : B ≠ 0) :
    ∃ v : ℤ, (v : ℝ) = (k : ℝ) ^ (n / 2) * ((k : ℝ) * (B : ℝ)) ^ n * P_k k n ((A : ℝ) / (B : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB_ne : (B : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have hβs : (k : ℝ) * ((2 : ℝ) / (k : ℝ)) = ((2 : ℤ) : ℝ) := by
    push_cast; exact mul_div_cancel₀ _ hk_ne
  have hterm : ∀ j ∈ Finset.range (n + 1), ∃ t : ℤ,
      (t : ℝ) = (k : ℝ) ^ (n / 2) * ((k : ℝ) * (B : ℝ)) ^ n *
        (Pcoeff ((2 : ℝ) / (k : ℝ)) n j * ((A : ℝ) / (B : ℝ)) ^ j) := by
    intro j hj
    have hj_le : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    obtain ⟨c, hc⟩ := exists_int_odd_k_pow_mul_gbinom hk_odd hk3 n j hj_le ((2 : ℝ) / (k : ℝ)) 2 hβs
    refine ⟨(-1 : ℤ) ^ j * c * (Nat.choose (2 * n - j) n : ℤ) * A ^ j *
      (k : ℤ) ^ (n - j) * B ^ (n - j), ?_⟩
    have hkpow : (k : ℝ) ^ n = (k : ℝ) ^ j * (k : ℝ) ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    have hBpow : (B : ℝ) ^ n = (B : ℝ) ^ j * (B : ℝ) ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    unfold Pcoeff
    push_cast
    rw [hc, mul_pow, hkpow, hBpow, div_pow]
    field_simp [hB_ne]
  choose tf htf using hterm
  refine ⟨∑ j ∈ (Finset.range (n + 1)).attach, tf j.1 j.2, ?_⟩
  unfold P_k
  rw [Ppoly_eq_sum]
  push_cast
  have hsum : (∑ j ∈ (Finset.range (n + 1)).attach, (tf j.1 j.2 : ℝ)) =
      ∑ j ∈ Finset.range (n + 1),
        (k : ℝ) ^ (n / 2) * ((k : ℝ) * (B : ℝ)) ^ n *
          (Pcoeff ((2 : ℝ) / (k : ℝ)) n j * ((A : ℝ) / (B : ℝ)) ^ j) := by
    calc (∑ j ∈ (Finset.range (n + 1)).attach, (tf j.1 j.2 : ℝ))
        = ∑ j ∈ (Finset.range (n + 1)).attach,
            (k : ℝ) ^ (n / 2) * ((k : ℝ) * (B : ℝ)) ^ n *
              (Pcoeff ((2 : ℝ) / (k : ℝ)) n j.1 * ((A : ℝ) / (B : ℝ)) ^ j.1) :=
          Finset.sum_congr rfl fun j _ => htf j.1 j.2
      _ = _ := by
          simpa using Finset.sum_attach (Finset.range (n + 1)) fun j =>
            (k : ℝ) ^ (n / 2) * ((k : ℝ) * (B : ℝ)) ^ n *
              (Pcoeff ((2 : ℝ) / (k : ℝ)) n j * ((A : ℝ) / (B : ℝ)) ^ j)
  rw [hsum, ← Finset.mul_sum]

/-- **General Rational Denominator Bound for `Q_k`**:
for any odd `k ≥ 3` and rational `z = A / B` (`B ≠ 0`),
`k ^ (n / 2) * (k * B) ^ n * Q_k k n (A / B) ∈ ℤ`. -/
theorem exists_int_Q_k_at_rat {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (n : ℕ) (A B : ℤ) (hB : B ≠ 0) :
    ∃ u : ℤ, (u : ℝ) = (k : ℝ) ^ (n / 2) * ((k : ℝ) * (B : ℝ)) ^ n * Q_k k n ((A : ℝ) / (B : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB_ne : (B : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have hβs : (k : ℝ) * (-((2 : ℝ) / (k : ℝ))) = ((-2 : ℤ) : ℝ) := by
    push_cast; field_simp [hk_ne]
  have hterm : ∀ j ∈ Finset.range (n + 1), ∃ t : ℤ,
      (t : ℝ) = (k : ℝ) ^ (n / 2) * ((k : ℝ) * (B : ℝ)) ^ n *
        (Qcoeff ((2 : ℝ) / (k : ℝ)) n j * ((A : ℝ) / (B : ℝ)) ^ j) := by
    intro j hj
    have hj_le : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    obtain ⟨c, hc⟩ := exists_int_odd_k_pow_mul_gbinom hk_odd hk3 n j hj_le (-((2 : ℝ) / (k : ℝ))) (-2) hβs
    refine ⟨(-1 : ℤ) ^ j * c * (Nat.choose (2 * n - j) n : ℤ) * A ^ j *
      (k : ℤ) ^ (n - j) * B ^ (n - j), ?_⟩
    have hkpow : (k : ℝ) ^ n = (k : ℝ) ^ j * (k : ℝ) ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    have hBpow : (B : ℝ) ^ n = (B : ℝ) ^ j * (B : ℝ) ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    unfold Qcoeff
    rw [show (n : ℝ) - (2 : ℝ) / (k : ℝ) = (n : ℝ) + (-((2 : ℝ) / (k : ℝ))) by ring]
    push_cast
    rw [hc, mul_pow, hkpow, hBpow, div_pow]
    field_simp [hB_ne]
  choose tf htf using hterm
  refine ⟨∑ j ∈ (Finset.range (n + 1)).attach, tf j.1 j.2, ?_⟩
  unfold Q_k
  rw [Qpoly_eq_sum]
  push_cast
  have hsum : (∑ j ∈ (Finset.range (n + 1)).attach, (tf j.1 j.2 : ℝ)) =
      ∑ j ∈ Finset.range (n + 1),
        (k : ℝ) ^ (n / 2) * ((k : ℝ) * (B : ℝ)) ^ n *
          (Qcoeff ((2 : ℝ) / (k : ℝ)) n j * ((A : ℝ) / (B : ℝ)) ^ j) := by
    calc (∑ j ∈ (Finset.range (n + 1)).attach, (tf j.1 j.2 : ℝ))
        = ∑ j ∈ (Finset.range (n + 1)).attach,
            (k : ℝ) ^ (n / 2) * ((k : ℝ) * (B : ℝ)) ^ n *
              (Qcoeff ((2 : ℝ) / (k : ℝ)) n j.1 * ((A : ℝ) / (B : ℝ)) ^ j.1) :=
          Finset.sum_congr rfl fun j _ => htf j.1 j.2
      _ = _ := by
          simpa using Finset.sum_attach (Finset.range (n + 1)) fun j =>
            (k : ℝ) ^ (n / 2) * ((k : ℝ) * (B : ℝ)) ^ n *
              (Qcoeff ((2 : ℝ) / (k : ℝ)) n j * ((A : ℝ) / (B : ℝ)) ^ j)
  rw [hsum, ← Finset.mul_sum]

/-- **Sharpened `k`-Divisible Numerator Clearing for `P_k` and `Q_k`**:
when `z = (k * A1) / B` (`B ≠ 0`), the extra `k ^ n` factor cancels, leaving denominator
`k ^ (n / 2) * B ^ n` (generalizing `Dscale n = 3 ^ (n / 2) * B0 ^ n` from `proofs/k3.lean`). -/
theorem exists_int_P_k_at_k_mul_rat {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (n : ℕ) (A1 B : ℤ) (hB : B ≠ 0) :
    ∃ v : ℤ, (v : ℝ) = (k : ℝ) ^ (n / 2) * (B : ℝ) ^ n *
      P_k k n (((k : ℝ) * (A1 : ℝ)) / (B : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB_ne : (B : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have hβs : (k : ℝ) * ((2 : ℝ) / (k : ℝ)) = ((2 : ℤ) : ℝ) := by
    push_cast; exact mul_div_cancel₀ _ hk_ne
  have hterm : ∀ j ∈ Finset.range (n + 1), ∃ t : ℤ,
      (t : ℝ) = (k : ℝ) ^ (n / 2) * (B : ℝ) ^ n *
        (Pcoeff ((2 : ℝ) / (k : ℝ)) n j * (((k : ℝ) * (A1 : ℝ)) / (B : ℝ)) ^ j) := by
    intro j hj
    have hj_le : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    obtain ⟨c, hc⟩ := exists_int_odd_k_pow_mul_gbinom hk_odd hk3 n j hj_le ((2 : ℝ) / (k : ℝ)) 2 hβs
    refine ⟨(-1 : ℤ) ^ j * c * (Nat.choose (2 * n - j) n : ℤ) * A1 ^ j * B ^ (n - j), ?_⟩
    have hBpow : (B : ℝ) ^ n = (B : ℝ) ^ j * (B : ℝ) ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    unfold Pcoeff
    push_cast
    rw [hc, div_pow, mul_pow, hBpow]
    field_simp [hB_ne]
  choose tf htf using hterm
  refine ⟨∑ j ∈ (Finset.range (n + 1)).attach, tf j.1 j.2, ?_⟩
  unfold P_k
  rw [Ppoly_eq_sum]
  push_cast
  have hsum : (∑ j ∈ (Finset.range (n + 1)).attach, (tf j.1 j.2 : ℝ)) =
      ∑ j ∈ Finset.range (n + 1),
        (k : ℝ) ^ (n / 2) * (B : ℝ) ^ n *
          (Pcoeff ((2 : ℝ) / (k : ℝ)) n j * (((k : ℝ) * (A1 : ℝ)) / (B : ℝ)) ^ j) := by
    calc (∑ j ∈ (Finset.range (n + 1)).attach, (tf j.1 j.2 : ℝ))
        = ∑ j ∈ (Finset.range (n + 1)).attach,
            (k : ℝ) ^ (n / 2) * (B : ℝ) ^ n *
              (Pcoeff ((2 : ℝ) / (k : ℝ)) n j.1 * (((k : ℝ) * (A1 : ℝ)) / (B : ℝ)) ^ j.1) :=
          Finset.sum_congr rfl fun j _ => htf j.1 j.2
      _ = _ := by
          simpa using Finset.sum_attach (Finset.range (n + 1)) fun j =>
            (k : ℝ) ^ (n / 2) * (B : ℝ) ^ n *
              (Pcoeff ((2 : ℝ) / (k : ℝ)) n j * (((k : ℝ) * (A1 : ℝ)) / (B : ℝ)) ^ j)
  rw [hsum, ← Finset.mul_sum]

theorem exists_int_Q_k_at_k_mul_rat {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (n : ℕ) (A1 B : ℤ) (hB : B ≠ 0) :
    ∃ u : ℤ, (u : ℝ) = (k : ℝ) ^ (n / 2) * (B : ℝ) ^ n *
      Q_k k n (((k : ℝ) * (A1 : ℝ)) / (B : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB_ne : (B : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have hβs : (k : ℝ) * (-((2 : ℝ) / (k : ℝ))) = ((-2 : ℤ) : ℝ) := by
    push_cast; field_simp [hk_ne]
  have hterm : ∀ j ∈ Finset.range (n + 1), ∃ t : ℤ,
      (t : ℝ) = (k : ℝ) ^ (n / 2) * (B : ℝ) ^ n *
        (Qcoeff ((2 : ℝ) / (k : ℝ)) n j * (((k : ℝ) * (A1 : ℝ)) / (B : ℝ)) ^ j) := by
    intro j hj
    have hj_le : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    obtain ⟨c, hc⟩ := exists_int_odd_k_pow_mul_gbinom hk_odd hk3 n j hj_le (-((2 : ℝ) / (k : ℝ))) (-2) hβs
    refine ⟨(-1 : ℤ) ^ j * c * (Nat.choose (2 * n - j) n : ℤ) * A1 ^ j * B ^ (n - j), ?_⟩
    have hBpow : (B : ℝ) ^ n = (B : ℝ) ^ j * (B : ℝ) ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    unfold Qcoeff
    rw [show (n : ℝ) - (2 : ℝ) / (k : ℝ) = (n : ℝ) + (-((2 : ℝ) / (k : ℝ))) by ring]
    push_cast
    rw [hc, div_pow, mul_pow, hBpow]
    field_simp [hB_ne]
  choose tf htf using hterm
  refine ⟨∑ j ∈ (Finset.range (n + 1)).attach, tf j.1 j.2, ?_⟩
  unfold Q_k
  rw [Qpoly_eq_sum]
  push_cast
  have hsum : (∑ j ∈ (Finset.range (n + 1)).attach, (tf j.1 j.2 : ℝ)) =
      ∑ j ∈ Finset.range (n + 1),
        (k : ℝ) ^ (n / 2) * (B : ℝ) ^ n *
          (Qcoeff ((2 : ℝ) / (k : ℝ)) n j * (((k : ℝ) * (A1 : ℝ)) / (B : ℝ)) ^ j) := by
    calc (∑ j ∈ (Finset.range (n + 1)).attach, (tf j.1 j.2 : ℝ))
        = ∑ j ∈ (Finset.range (n + 1)).attach,
            (k : ℝ) ^ (n / 2) * (B : ℝ) ^ n *
              (Qcoeff ((2 : ℝ) / (k : ℝ)) n j.1 * (((k : ℝ) * (A1 : ℝ)) / (B : ℝ)) ^ j.1) :=
          Finset.sum_congr rfl fun j _ => htf j.1 j.2
      _ = _ := by
          simpa using Finset.sum_attach (Finset.range (n + 1)) fun j =>
            (k : ℝ) ^ (n / 2) * (B : ℝ) ^ n *
              (Qcoeff ((2 : ℝ) / (k : ℝ)) n j * (((k : ℝ) * (A1 : ℝ)) / (B : ℝ)) ^ j)
  rw [hsum, ← Finset.mul_sum]

/-- **Cleared Integer Wronskian Non-Vanishing** for any odd `k = 2 * r + 1 ≥ 3` and rational `A / B ≠ 0`. -/
theorem odd_k_int_wronskian_ne_zero {r : ℕ} (hr : 1 ≤ r) (n : ℕ) {A B : ℤ}
    (hA : A ≠ 0) (hB : B ≠ 0)
    {v0 v1 u0 u1 : ℤ} {D0 D1 : ℝ} (hD0 : D0 ≠ 0) (hD1 : D1 ≠ 0)
    (hv0 : (v0 : ℝ) = D0 * P_k (2 * r + 1) n ((A : ℝ) / (B : ℝ)))
    (hv1 : (v1 : ℝ) = D1 * P_k (2 * r + 1) (n + 1) ((A : ℝ) / (B : ℝ)))
    (hu0 : (u0 : ℝ) = D0 * Q_k (2 * r + 1) n ((A : ℝ) / (B : ℝ)))
    (hu1 : (u1 : ℝ) = D1 * Q_k (2 * r + 1) (n + 1) ((A : ℝ) / (B : ℝ))) :
    v1 * u0 - v0 * u1 ≠ 0 := by
  intro h0
  have hr_eq : ((v1 * u0 - v0 * u1 : ℤ) : ℝ) = 0 := by rw [h0]; norm_num
  push_cast at hr_eq
  rw [hv0, hv1, hu0, hu1] at hr_eq
  have hfac : D0 * D1 *
      (P_k (2 * r + 1) (n + 1) ((A : ℝ) / (B : ℝ)) * Q_k (2 * r + 1) n ((A : ℝ) / (B : ℝ)) -
        P_k (2 * r + 1) n ((A : ℝ) / (B : ℝ)) * Q_k (2 * r + 1) (n + 1) ((A : ℝ) / (B : ℝ))) = 0 := by
    linarith
  have hz : ((A : ℝ) / (B : ℝ)) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hA) (Int.cast_ne_zero.mpr hB)
  exact mul_ne_zero (mul_ne_zero hD0 hD1) (odd_k_wronskian_ne_zero hr n hz) hfac

end Contribution.Erdos686OddKPade

#print axioms Contribution.Erdos686OddKPade.Xtilde_rec
#print axioms Contribution.Erdos686OddKPade.R_k_eq_P_k_sub_Q_k
#print axioms Contribution.Erdos686OddKPade.R_k_bounds
#print axioms Contribution.Erdos686OddKPade.odd_k_wronskian_ne_zero
#print axioms Contribution.Erdos686OddKPade.odd_k_int_wronskian_ne_zero
#print axioms Contribution.Erdos686OddKPade.Pcoeff_leading_ne_zero
#print axioms Contribution.Erdos686OddKPade.Qcoeff_leading_ne_zero
#print axioms Contribution.Erdos686OddKPade.P_k_abs_le
#print axioms Contribution.Erdos686OddKPade.Q_k_abs_le
#print axioms Contribution.Erdos686OddKPade.exists_int_P_k_at_rat
#print axioms Contribution.Erdos686OddKPade.exists_int_Q_k_at_rat
#print axioms Contribution.Erdos686OddKPade.exists_int_P_k_at_k_mul_rat
#print axioms Contribution.Erdos686OddKPade.exists_int_Q_k_at_k_mul_rat
