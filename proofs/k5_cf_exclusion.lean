import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import proofs.k5_reduction

/-!
# Erdős Problem #686 (`N = 25, k = 5`): Pure-Integer Continued-Fraction Convergent Exclusion up to `v ≤ 2.36 × 10^22`

Builds directly on `proofs/k5_reduction.lean` (`Contribution.Erdos686FiveReductionTwentyFive`)
to exclude every `k = 5` solution `(m, n)` with centered coordinate `v = n + 3 ≤ 23642156918795569469317`
(in particular `v ≤ 10 ^ 22`, i.e., `n ≤ 10 ^ 22 - 3`), using a 100% pure-integer,
floating-point-free, kernel-verified continued-fraction convergent chain for `25^(1/5)`.

## Proof Architecture
1. **Pure-Integer Fifth-Power Difference & Quadratic Convexity Lemmas:**
   * `fifth_diff_ge_65`, `fifth_diff_ge_6565`, `fifth_diff_le_6567`: Sharp pure-integer bounds on
     `a^5 - b^5` around the ratio `25^(1/5) ∈ (1.9036, 1.9037)`.
   * `quad_nonneg_le`, `quad_nonneg_ge`, `quad_nonpos_between`: Elementary integer convexity
     lemmas for upward-opening quadratics.
2. **Unimodular Legendre / Convergent-Bracket Theorems for `25^(1/5)`:**
   * `k5_convergent_bracket_even`: For any even convergent Farey pair `(p, q), (p', q')`
     (`p' * q - p * q' = 1`, `p^5 < 25 * q^5`, `25 * q'^5 < p'^5`), every `k = 5` solution
     with `q ≤ v ≤ q'` has `B := q * u - p * v ∈ {-1, 0}` in the unimodular basis
     `u = A * p + B * p'`, `v = A * q + B * q'`.
   * `k5_convergent_bracket_odd`: For any odd convergent Farey pair `(p, q), (p', q')`
     (`p * q' - p' * q = 1`, `25 * q^5 < p^5`, `p'^5 < 25 * q'^5`), every `k = 5` solution
     with `q ≤ v ≤ q'` has `B := p * v - q * u ∈ {1, 2}` in the unimodular basis
     `u = A * p + B * p'`, `v = A * q + B * q'`.
3. **Reusable Pure-Integer Convergent Step Engines:**
   * `even_conv_step` & `even_conv_step_hit` (discharging the single `k = 22` sandwich hit via
     the `u % 125` obstruction from `k5_five_adic_centered`).
   * `odd_conv_step_disc` (negative-discriminant steps) & `odd_conv_step_split` (6-check
     convexity-split steps).
4. **34-Step Convergent Chain (`q_7 = 301 → q_41 = 23642156918795569469317 > 2.36 × 10^22`):**
   * Combined with `k5_v_ge_504` from `proofs/k5_reduction.lean` into `k5_no_sol_v_le_Vmax`
     and `k5_no_sol_v_le_10_pow_22`.
-/

namespace Contribution.Erdos686FiveCFExclusionTwentyFive

open Finset
open Contribution.Erdos686FiveReductionTwentyFive

/-! ## 1. Pure-Integer Fifth-Power Difference & Quadratic Convexity Lemmas -/

/-- Coarse fifth-power difference lower bound: if `19 * A ≤ 10 * a` and `19 * A ≤ 10 * b`
with `0 ≤ A` and `b ≤ a`, then `65 * A^4 * (a - b) ≤ a^5 - b^5`. -/
lemma fifth_diff_ge_65 {a b A : ℤ} (hA : 0 ≤ A) (hba : b ≤ a)
    (ha : 19 * A ≤ 10 * a) (hb : 19 * A ≤ 10 * b) :
    65 * A ^ 4 * (a - b) ≤ a ^ 5 - b ^ 5 := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have h1 : (19 * A) ^ 4 ≤ (10 * a) ^ 4 := pow_le_pow_left₀ (by linarith) ha 4
  have h5 : (19 * A) ^ 4 ≤ (10 * b) ^ 4 := pow_le_pow_left₀ (by linarith) hb 4
  have h2 : (19 * A) ^ 4 ≤ (10 * a) ^ 3 * (10 * b) := by
    have h3a : (19 * A) ^ 3 ≤ (10 * a) ^ 3 := pow_le_pow_left₀ (by linarith) ha 3
    have hmul := mul_le_mul h3a hb (by linarith) (pow_nonneg (by linarith) 3)
    linarith [show (19 * A) ^ 3 * (19 * A) = (19 * A) ^ 4 by ring]
  have h3 : (19 * A) ^ 4 ≤ (10 * a) ^ 2 * (10 * b) ^ 2 := by
    have h2a : (19 * A) ^ 2 ≤ (10 * a) ^ 2 := pow_le_pow_left₀ (by linarith) ha 2
    have h2b : (19 * A) ^ 2 ≤ (10 * b) ^ 2 := pow_le_pow_left₀ (by linarith) hb 2
    have hmul := mul_le_mul h2a h2b (pow_nonneg (by linarith) 2) (pow_nonneg (by linarith) 2)
    linarith [show (19 * A) ^ 2 * (19 * A) ^ 2 = (19 * A) ^ 4 by ring]
  have h4 : (19 * A) ^ 4 ≤ (10 * a) * (10 * b) ^ 3 := by
    have h3b : (19 * A) ^ 3 ≤ (10 * b) ^ 3 := pow_le_pow_left₀ (by linarith) hb 3
    have hmul := mul_le_mul ha h3b (pow_nonneg (by linarith) 3) (by linarith)
    linarith [show (19 * A) * (19 * A) ^ 3 = (19 * A) ^ 4 by ring]
  have hsum : 65 * A ^ 4 ≤ a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 := by
    have hA4 : 0 ≤ A ^ 4 := pow_nonneg hA 4
    have h1' : 130321 * A ^ 4 ≤ 10000 * a ^ 4 := by linarith [show (19 * A) ^ 4 = 130321 * A ^ 4 by ring, show (10 * a) ^ 4 = 10000 * a ^ 4 by ring]
    have h2' : 130321 * A ^ 4 ≤ 10000 * (a ^ 3 * b) := by linarith [show (19 * A) ^ 4 = 130321 * A ^ 4 by ring, show (10 * a) ^ 3 * (10 * b) = 10000 * (a ^ 3 * b) by ring]
    have h3' : 130321 * A ^ 4 ≤ 10000 * (a ^ 2 * b ^ 2) := by linarith [show (19 * A) ^ 4 = 130321 * A ^ 4 by ring, show (10 * a) ^ 2 * (10 * b) ^ 2 = 10000 * (a ^ 2 * b ^ 2) by ring]
    have h4' : 130321 * A ^ 4 ≤ 10000 * (a * b ^ 3) := by linarith [show (19 * A) ^ 4 = 130321 * A ^ 4 by ring, show (10 * a) * (10 * b) ^ 3 = 10000 * (a * b ^ 3) by ring]
    have h5' : 130321 * A ^ 4 ≤ 10000 * b ^ 4 := by linarith [show (19 * A) ^ 4 = 130321 * A ^ 4 by ring, show (10 * b) ^ 4 = 10000 * b ^ 4 by ring]
    linarith
  have hid : a ^ 5 - b ^ 5 = (a - b) * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) := by ring
  rw [hid]
  have hmul := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hba)
  linarith

/-- Sharp fifth-power difference lower bound around `25^(1/5)`:
if `19036 * A ≤ 10000 * a` and `19036 * A ≤ 10000 * b` with `0 ≤ A` and `b ≤ a`,
then `6565 * A^4 * (a - b) ≤ 100 * (a^5 - b^5)`. -/
lemma fifth_diff_ge_6565 {a b A : ℤ} (hA : 0 ≤ A) (hba : b ≤ a)
    (ha : 19036 * A ≤ 10000 * a) (hb : 19036 * A ≤ 10000 * b) :
    6565 * A ^ 4 * (a - b) ≤ 100 * (a ^ 5 - b ^ 5) := by
  have h1 : (19036 * A) ^ 4 ≤ (10000 * a) ^ 4 := pow_le_pow_left₀ (by linarith) ha 4
  have h5 : (19036 * A) ^ 4 ≤ (10000 * b) ^ 4 := pow_le_pow_left₀ (by linarith) hb 4
  have h2 : (19036 * A) ^ 4 ≤ (10000 * a) ^ 3 * (10000 * b) := by
    have h3a : (19036 * A) ^ 3 ≤ (10000 * a) ^ 3 := pow_le_pow_left₀ (by linarith) ha 3
    have hmul := mul_le_mul h3a hb (by linarith) (pow_nonneg (by linarith) 3)
    linarith [show (19036 * A) ^ 3 * (19036 * A) = (19036 * A) ^ 4 by ring]
  have h3 : (19036 * A) ^ 4 ≤ (10000 * a) ^ 2 * (10000 * b) ^ 2 := by
    have h2a : (19036 * A) ^ 2 ≤ (10000 * a) ^ 2 := pow_le_pow_left₀ (by linarith) ha 2
    have h2b : (19036 * A) ^ 2 ≤ (10000 * b) ^ 2 := pow_le_pow_left₀ (by linarith) hb 2
    have hmul := mul_le_mul h2a h2b (pow_nonneg (by linarith) 2) (pow_nonneg (by linarith) 2)
    linarith [show (19036 * A) ^ 2 * (19036 * A) ^ 2 = (19036 * A) ^ 4 by ring]
  have h4 : (19036 * A) ^ 4 ≤ (10000 * a) * (10000 * b) ^ 3 := by
    have h3b : (19036 * A) ^ 3 ≤ (10000 * b) ^ 3 := pow_le_pow_left₀ (by linarith) hb 3
    have hmul := mul_le_mul ha h3b (pow_nonneg (by linarith) 3) (by linarith)
    linarith [show (19036 * A) * (19036 * A) ^ 3 = (19036 * A) ^ 4 by ring]
  have hsum : 6565 * A ^ 4 ≤ 100 * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) := by
    have hA4 : 0 ≤ A ^ 4 := pow_nonneg hA 4
    have h1' : 19036 ^ 4 * A ^ 4 ≤ 10000 ^ 4 * a ^ 4 := by
      linarith [show (19036 * A) ^ 4 = 19036 ^ 4 * A ^ 4 by ring,
                show (10000 * a) ^ 4 = 10000 ^ 4 * a ^ 4 by ring]
    have h2' : 19036 ^ 4 * A ^ 4 ≤ 10000 ^ 4 * (a ^ 3 * b) := by
      linarith [show (19036 * A) ^ 4 = 19036 ^ 4 * A ^ 4 by ring,
                show (10000 * a) ^ 3 * (10000 * b) = 10000 ^ 4 * (a ^ 3 * b) by ring]
    have h3' : 19036 ^ 4 * A ^ 4 ≤ 10000 ^ 4 * (a ^ 2 * b ^ 2) := by
      linarith [show (19036 * A) ^ 4 = 19036 ^ 4 * A ^ 4 by ring,
                show (10000 * a) ^ 2 * (10000 * b) ^ 2 = 10000 ^ 4 * (a ^ 2 * b ^ 2) by ring]
    have h4' : 19036 ^ 4 * A ^ 4 ≤ 10000 ^ 4 * (a * b ^ 3) := by
      linarith [show (19036 * A) ^ 4 = 19036 ^ 4 * A ^ 4 by ring,
                show (10000 * a) * (10000 * b) ^ 3 = 10000 ^ 4 * (a * b ^ 3) by ring]
    have h5' : 19036 ^ 4 * A ^ 4 ≤ 10000 ^ 4 * b ^ 4 := by
      linarith [show (19036 * A) ^ 4 = 19036 ^ 4 * A ^ 4 by ring,
                show (10000 * b) ^ 4 = 10000 ^ 4 * b ^ 4 by ring]
    have hnum : (6565 : ℤ) * 10000 ^ 4 ≤ 500 * 19036 ^ 4 := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hnum hA4
    linarith
  have hid : 100 * (a ^ 5 - b ^ 5) =
      (a - b) * (100 * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4)) := by ring
  rw [hid]
  have hmul := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hba)
  linarith

/-- Sharp fifth-power difference upper bound around `25^(1/5)`:
if `0 ≤ b ≤ a`, `10000 * a ≤ 19037 * A`, and `10000 * b ≤ 19037 * A`,
then `100 * (a^5 - b^5) ≤ 6567 * A^4 * (a - b)`. -/
lemma fifth_diff_le_6567 {a b A : ℤ} (hb0 : 0 ≤ b) (hba : b ≤ a)
    (ha : 10000 * a ≤ 19037 * A) (hb : 10000 * b ≤ 19037 * A) :
    100 * (a ^ 5 - b ^ 5) ≤ 6567 * A ^ 4 * (a - b) := by
  have ha0 : 0 ≤ a := le_trans hb0 hba
  have hA0 : 0 ≤ A := by linarith
  have h1 : (10000 * a) ^ 4 ≤ (19037 * A) ^ 4 := pow_le_pow_left₀ (by linarith) ha 4
  have h5 : (10000 * b) ^ 4 ≤ (19037 * A) ^ 4 := pow_le_pow_left₀ (by linarith) hb 4
  have h2 : (10000 * a) ^ 3 * (10000 * b) ≤ (19037 * A) ^ 4 := by
    have h3a : (10000 * a) ^ 3 ≤ (19037 * A) ^ 3 := pow_le_pow_left₀ (by linarith) ha 3
    have hmul := mul_le_mul h3a hb (by linarith) (pow_nonneg (by linarith) 3)
    linarith [show (19037 * A) ^ 3 * (19037 * A) = (19037 * A) ^ 4 by ring]
  have h3 : (10000 * a) ^ 2 * (10000 * b) ^ 2 ≤ (19037 * A) ^ 4 := by
    have h2a : (10000 * a) ^ 2 ≤ (19037 * A) ^ 2 := pow_le_pow_left₀ (by linarith) ha 2
    have h2b : (10000 * b) ^ 2 ≤ (19037 * A) ^ 2 := pow_le_pow_left₀ (by linarith) hb 2
    have hmul := mul_le_mul h2a h2b (pow_nonneg (by linarith) 2) (pow_nonneg (by linarith) 2)
    linarith [show (19037 * A) ^ 2 * (19037 * A) ^ 2 = (19037 * A) ^ 4 by ring]
  have h4 : (10000 * a) * (10000 * b) ^ 3 ≤ (19037 * A) ^ 4 := by
    have h3b : (10000 * b) ^ 3 ≤ (19037 * A) ^ 3 := pow_le_pow_left₀ (by linarith) hb 3
    have hmul := mul_le_mul ha h3b (pow_nonneg (by linarith) 3) (by linarith)
    linarith [show (19037 * A) * (19037 * A) ^ 3 = (19037 * A) ^ 4 by ring]
  have hsum : 100 * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) ≤ 6567 * A ^ 4 := by
    have hA4 : 0 ≤ A ^ 4 := pow_nonneg hA0 4
    have h1' : 10000 ^ 4 * a ^ 4 ≤ 19037 ^ 4 * A ^ 4 := by
      linarith [show (19037 * A) ^ 4 = 19037 ^ 4 * A ^ 4 by ring,
                show (10000 * a) ^ 4 = 10000 ^ 4 * a ^ 4 by ring]
    have h2' : 10000 ^ 4 * (a ^ 3 * b) ≤ 19037 ^ 4 * A ^ 4 := by
      linarith [show (19037 * A) ^ 4 = 19037 ^ 4 * A ^ 4 by ring,
                show (10000 * a) ^ 3 * (10000 * b) = 10000 ^ 4 * (a ^ 3 * b) by ring]
    have h3' : 10000 ^ 4 * (a ^ 2 * b ^ 2) ≤ 19037 ^ 4 * A ^ 4 := by
      linarith [show (19037 * A) ^ 4 = 19037 ^ 4 * A ^ 4 by ring,
                show (10000 * a) ^ 2 * (10000 * b) ^ 2 = 10000 ^ 4 * (a ^ 2 * b ^ 2) by ring]
    have h4' : 10000 ^ 4 * (a * b ^ 3) ≤ 19037 ^ 4 * A ^ 4 := by
      linarith [show (19037 * A) ^ 4 = 19037 ^ 4 * A ^ 4 by ring,
                show (10000 * a) * (10000 * b) ^ 3 = 10000 ^ 4 * (a * b ^ 3) by ring]
    have h5' : 10000 ^ 4 * b ^ 4 ≤ 19037 ^ 4 * A ^ 4 := by
      linarith [show (19037 * A) ^ 4 = 19037 ^ 4 * A ^ 4 by ring,
                show (10000 * b) ^ 4 = 10000 ^ 4 * b ^ 4 by ring]
    have hnum : (500 : ℤ) * 19037 ^ 4 ≤ 6567 * 10000 ^ 4 := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hnum hA4
    linarith
  have hid : 100 * (a ^ 5 - b ^ 5) =
      (a - b) * (100 * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4)) := by ring
  rw [hid]
  have hmul := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hba)
  linarith

private lemma quad_nonneg_le {a b d r0 r : ℤ} (ha : 0 < a) (hr : r ≤ r0)
    (hf : 0 ≤ a * r0 ^ 2 - b * r0 + d) (hslope : 2 * a * r0 ≤ b) :
    0 ≤ a * r ^ 2 - b * r + d := by
  have hid : (a * r ^ 2 - b * r + d) - (a * r0 ^ 2 - b * r0 + d) =
      (r0 - r) * (b - a * (r + r0)) := by ring
  have h1 : 0 ≤ r0 - r := by linarith
  have h2 : 0 ≤ b - a * (r + r0) := by nlinarith
  have hmul : 0 ≤ (r0 - r) * (b - a * (r + r0)) := mul_nonneg h1 h2
  linarith

private lemma quad_nonneg_ge {a b d r1 r : ℤ} (ha : 0 < a) (hr : r1 ≤ r)
    (hf : 0 ≤ a * r1 ^ 2 - b * r1 + d) (hslope : b ≤ 2 * a * r1) :
    0 ≤ a * r ^ 2 - b * r + d := by
  have hid : (a * r ^ 2 - b * r + d) - (a * r1 ^ 2 - b * r1 + d) =
      (r - r1) * (a * (r + r1) - b) := by ring
  have h1 : 0 ≤ r - r1 := by linarith
  have h2 : 0 ≤ a * (r + r1) - b := by nlinarith
  have hmul : 0 ≤ (r - r1) * (a * (r + r1) - b) := mul_nonneg h1 h2
  linarith

private lemma quad_nonpos_between {a b d r0 r1 r : ℤ} (ha : 0 < a) (h0 : r0 ≤ r) (h1 : r ≤ r1)
    (hf0 : a * r0 ^ 2 - b * r0 + d ≤ 0) (hf1 : a * r1 ^ 2 - b * r1 + d ≤ 0) :
    a * r ^ 2 - b * r + d ≤ 0 := by
  rcases eq_or_lt_of_le (le_trans h0 h1) with heq | hlt
  · have : r = r0 := by omega
    rwa [this]
  · have hspan : 0 < r1 - r0 := by linarith
    have hid : (r1 - r0) * (a * r ^ 2 - b * r + d) =
        (r1 - r) * (a * r0 ^ 2 - b * r0 + d) + (r - r0) * (a * r1 ^ 2 - b * r1 + d) -
          a * (r1 - r0) * (r - r0) * (r1 - r) := by ring
    have ht1 : (r1 - r) * (a * r0 ^ 2 - b * r0 + d) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hf0
    have ht2 : (r - r0) * (a * r1 ^ 2 - b * r1 + d) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hf1
    have ht3 : 0 ≤ a * (r1 - r0) * (r - r0) * (r1 - r) :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt ha) (by linarith)) (by linarith)) (by linarith)
    have hprod : (r1 - r0) * (a * r ^ 2 - b * r + d) ≤ 0 := by linarith
    nlinarith

/-! ## 2. Unimodular Legendre / Convergent-Bracket Theorems for `25^(1/5)` -/

/-- **Pure-Integer Legendre / Convergent-Bracket Theorem (Even Convergent Pair)**:
For any even convergent Farey pair `(p, q), (p', q')` of `25^(1/5)`
(`p' * q - p * q' = 1`, `p^5 < 25 * q^5`, `25 * q'^5 < p'^5`, `19 * q ≤ 10 * p`),
every `k = 5` solution `(m, n)` with `q ≤ v ≤ q'` (`u = m + 3`, `v = n + 3`) satisfies
`B := q * u - p * v ∈ {-1, 0}` in the unimodular basis `u = A * p + B * p'`, `v = A * q + B * q'`. -/
theorem k5_convergent_bracket_even {p q p' q' : ℤ} {m n : ℕ}
    (hq : 0 < q) (hq' : 0 < q') (hdet : p' * q - p * q' = 1)
    (hp_lt : p ^ 5 < 25 * q ^ 5) (hp'_gt : 25 * q' ^ 5 < p' ^ 5)
    (hratio : 19 * q ≤ 10 * p)
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : q ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ q') :
    let u : ℤ := (m : ℤ) + 3
    let v : ℤ := (n : ℤ) + 3
    let A : ℤ := p' * v - q' * u
    let B : ℤ := q * u - p * v
    u = A * p + B * p' ∧ v = A * q + B * q' ∧ (B = 0 ∨ (B = -1 ∧ 5 * v < 7 * q)) := by
  have ⟨hs_lo, hs_hi⟩ := k5_diophantine_sandwich heq
  have ⟨_, hu_lo⟩ := k5_lower_ratio_sharp heq
  set u : ℤ := (m : ℤ) + 3
  set v : ℤ := (n : ℤ) + 3
  set A : ℤ := p' * v - q' * u
  set B : ℤ := q * u - p * v
  have hu_eq : u = A * p + B * p' := by dsimp [A, B]; linear_combination -u * hdet
  have hv_eq : v = A * q + B * q' := by dsimp [A, B]; linear_combination -v * hdet
  have hv_pos : 0 < v := lt_of_lt_of_le hq hlo
  have hu_pos : 0 < u := by omega
  have hu5_lt : u ^ 5 < 25 * v ^ 5 := by
    have hv3_pos : 0 < v ^ 3 := pow_pos hv_pos 3
    linarith
  have hB_le : B ≤ 0 := by
    by_contra hgt
    have hB1 : 1 ≤ B := by omega
    have hAq : A * q ≤ 0 := by nlinarith
    have hA_le : A ≤ 0 := by nlinarith
    have hle : p' * v ≤ q' * u := by dsimp [A] at hA_le; linarith
    have hp'_pos : 0 < p' := by
      by_contra hnp
      have hp'0 : p' ≤ 0 := by omega
      have hodd : p' ^ 5 ≤ 0 := by
        have hsq : 0 ≤ p' ^ 4 := by positivity
        nlinarith [show p' ^ 5 = p' * p' ^ 4 by ring]
      have hq'5 : 0 < 25 * q' ^ 5 := by positivity
      linarith
    have hpow : (p' * v) ^ 5 ≤ (q' * u) ^ 5 := pow_le_pow_left₀ (by positivity) hle 5
    have hL : (p' * v) ^ 5 = p' ^ 5 * v ^ 5 := by ring
    have hR : (q' * u) ^ 5 = q' ^ 5 * u ^ 5 := by ring
    have hv5_pos : 0 < v ^ 5 := pow_pos hv_pos 5
    have hq'5_pos : 0 < q' ^ 5 := pow_pos hq' 5
    have h1 : 25 * q' ^ 5 * v ^ 5 < p' ^ 5 * v ^ 5 :=
      mul_lt_mul_of_pos_right hp'_gt hv5_pos
    have h2 : q' ^ 5 * u ^ 5 < q' ^ 5 * (25 * v ^ 5) :=
      mul_lt_mul_of_pos_left hu5_lt hq'5_pos
    linarith
  rcases eq_or_lt_of_le hB_le with hB0 | hB_neg
  · exact ⟨hu_eq, hv_eq, Or.inl hB0⟩
  · have hpv_gt : q * u < p * v := by dsimp [B] at hB_neg; linarith
    have h19u : 19 * v ≤ 10 * u := by omega
    have hdiff := fifth_diff_ge_65 (a := p * v) (b := q * u) (A := q * v)
      (by positivity) (le_of_lt hpv_gt)
      (by nlinarith) (by nlinarith)
    have hid : (p * v) ^ 5 - (q * u) ^ 5 =
        q ^ 5 * (25 * v ^ 5 - u ^ 5) - v ^ 5 * (25 * q ^ 5 - p ^ 5) := by ring
    have hv5_pos : 0 < v ^ 5 := pow_pos hv_pos 5
    have hq5_pos : 0 < q ^ 5 := pow_pos hq 5
    have hterm1 : q ^ 5 * (25 * v ^ 5 - u ^ 5) < q ^ 5 * (91 * v ^ 3) :=
      mul_lt_mul_of_pos_left hs_hi hq5_pos
    have hterm2 : 0 < v ^ 5 * (25 * q ^ 5 - p ^ 5) :=
      mul_pos hv5_pos (by linarith)
    have hbound : 65 * (q * v) ^ 4 * (-B) < 91 * q ^ 5 * v ^ 3 := by
      have hnegB : p * v - q * u = -B := by dsimp [B]; ring
      linarith
    have hq4v3_pos : 0 < q ^ 4 * v ^ 3 := mul_pos (pow_pos hq 4) (pow_pos hv_pos 3)
    have hcancel : 65 * v * (-B) < 91 * q := by
      have h1 : 65 * (q * v) ^ 4 * (-B) = (65 * v * (-B)) * (q ^ 4 * v ^ 3) := by ring
      have h2 : 91 * q ^ 5 * v ^ 3 = (91 * q) * (q ^ 4 * v ^ 3) := by ring
      rw [h1, h2] at hbound
      exact lt_of_mul_lt_mul_right hbound (le_of_lt hq4v3_pos)
    have hB_eq : B = -1 := by
      by_contra hne
      have hge2 : 2 ≤ -B := by omega
      have : 130 * q ≤ 65 * v * (-B) := by nlinarith
      linarith
    have h5v : 5 * v < 7 * q := by rw [hB_eq] at hcancel; linarith
    exact ⟨hu_eq, hv_eq, Or.inr ⟨hB_eq, h5v⟩⟩

/-- **Pure-Integer Legendre / Convergent-Bracket Theorem (Odd Convergent Pair)**:
For any odd convergent Farey pair `(p, q), (p', q')` of `25^(1/5)`
(`p * q' - p' * q = 1`, `25 * q^5 < p^5`, `(p^5 - 25 * q^5) * q' < 66 * q^4`, `19 * q ≤ 10 * p`),
every `k = 5` solution `(m, n)` with `q ≤ v ≤ q'` satisfies `B := p * v - q * u ∈ {1, 2}`
in the unimodular basis `u = A * p + B * p'`, `v = A * q + B * q'`. -/
theorem k5_convergent_bracket_odd {p q p' q' : ℤ} {m n : ℕ}
    (hq : 0 < q) (_hq' : 0 < q') (hdet : p * q' - p' * q = 1)
    (hp_gt : 25 * q ^ 5 < p ^ 5) (hcq' : (p ^ 5 - 25 * q ^ 5) * q' < 66 * q ^ 4)
    (hratio : 19 * q ≤ 10 * p)
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : q ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ q') :
    let u : ℤ := (m : ℤ) + 3
    let v : ℤ := (n : ℤ) + 3
    let A : ℤ := q' * u - p' * v
    let B : ℤ := p * v - q * u
    u = A * p + B * p' ∧ v = A * q + B * q' ∧ (B = 1 ∨ (B = 2 ∧ 64 * v < 91 * q)) := by
  have ⟨hs_lo, hs_hi⟩ := k5_diophantine_sandwich heq
  have ⟨_, hu_lo⟩ := k5_lower_ratio_sharp heq
  set u : ℤ := (m : ℤ) + 3
  set v : ℤ := (n : ℤ) + 3
  set A : ℤ := q' * u - p' * v
  set B : ℤ := p * v - q * u
  have hu_eq : u = A * p + B * p' := by dsimp [A, B]; linear_combination -u * hdet
  have hv_eq : v = A * q + B * q' := by dsimp [A, B]; linear_combination -v * hdet
  have hv_pos : 0 < v := lt_of_lt_of_le hq hlo
  have hu_pos : 0 < u := by omega
  have hu5_lt : u ^ 5 < 25 * v ^ 5 := by
    have hv3_pos : 0 < v ^ 3 := pow_pos hv_pos 3
    linarith
  have hB_pos : 1 ≤ B := by
    have hv5_pos : 0 < v ^ 5 := pow_pos hv_pos 5
    have hq5_pos : 0 < q ^ 5 := pow_pos hq 5
    have h1 : q ^ 5 * u ^ 5 < q ^ 5 * (25 * v ^ 5) := mul_lt_mul_of_pos_left hu5_lt hq5_pos
    have h2 : 25 * q ^ 5 * v ^ 5 < p ^ 5 * v ^ 5 := mul_lt_mul_of_pos_right hp_gt hv5_pos
    have hpow_lt : (q * u) ^ 5 < (p * v) ^ 5 := by
      have hL : (q * u) ^ 5 = q ^ 5 * u ^ 5 := by ring
      have hR : (p * v) ^ 5 = p ^ 5 * v ^ 5 := by ring
      linarith
    by_contra hle
    have hge : p * v ≤ q * u := by dsimp [B] at hle; omega
    have hp0 : 0 ≤ p := by linarith
    have hpow_le : (p * v) ^ 5 ≤ (q * u) ^ 5 := pow_le_pow_left₀ (by positivity) hge 5
    linarith
  have hpv_gt : q * u < p * v := by dsimp [B] at hB_pos; linarith
  have h19u : 19 * v ≤ 10 * u := by omega
  have hdiff := fifth_diff_ge_65 (a := p * v) (b := q * u) (A := q * v)
    (by positivity) (le_of_lt hpv_gt)
    (by nlinarith) (by nlinarith)
  have hid : (p * v) ^ 5 - (q * u) ^ 5 =
      v ^ 5 * (p ^ 5 - 25 * q ^ 5) + q ^ 5 * (25 * v ^ 5 - u ^ 5) := by ring
  have hv4_pos : 0 < v ^ 4 := pow_pos hv_pos 4
  have hq5_pos : 0 < q ^ 5 := pow_pos hq 5
  have hc_pos : 0 < p ^ 5 - 25 * q ^ 5 := by linarith
  have hterm1 : v ^ 5 * (p ^ 5 - 25 * q ^ 5) < 66 * q ^ 4 * v ^ 4 := by
    have h1 : (p ^ 5 - 25 * q ^ 5) * v ≤ (p ^ 5 - 25 * q ^ 5) * q' :=
      mul_le_mul_of_nonneg_left hhi (le_of_lt hc_pos)
    have h2 : (p ^ 5 - 25 * q ^ 5) * v < 66 * q ^ 4 := lt_of_le_of_lt h1 hcq'
    have h3 := mul_lt_mul_of_pos_right h2 hv4_pos
    linarith [show (p ^ 5 - 25 * q ^ 5) * v * v ^ 4 = v ^ 5 * (p ^ 5 - 25 * q ^ 5) by ring]
  have hterm2 : q ^ 5 * (25 * v ^ 5 - u ^ 5) < 91 * q ^ 5 * v ^ 3 := by
    have h := mul_lt_mul_of_pos_left hs_hi hq5_pos
    linarith
  have hbound : 65 * (q * v) ^ 4 * B < 66 * q ^ 4 * v ^ 4 + 91 * q ^ 5 * v ^ 3 := by
    have hBeq : p * v - q * u = B := rfl
    linarith
  have hq4v3_pos : 0 < q ^ 4 * v ^ 3 := mul_pos (pow_pos hq 4) (pow_pos hv_pos 3)
  have hcancel : 65 * v * B < 66 * v + 91 * q := by
    have h1 : 65 * (q * v) ^ 4 * B = (65 * v * B) * (q ^ 4 * v ^ 3) := by ring
    have h2 : 66 * q ^ 4 * v ^ 4 + 91 * q ^ 5 * v ^ 3 = (66 * v + 91 * q) * (q ^ 4 * v ^ 3) := by ring
    rw [h1, h2] at hbound
    exact lt_of_mul_lt_mul_right hbound (le_of_lt hq4v3_pos)
  have hB_le2 : B ≤ 2 := by
    by_contra hgt
    have hB3 : 3 ≤ B := by omega
    have h1 : 195 * v ≤ 65 * v * B := by nlinarith
    have h2 : 66 * v + 91 * q ≤ 157 * v := by linarith
    linarith
  rcases eq_or_lt_of_le hB_le2 with hB2 | hB1
  · have h64 : 64 * v < 91 * q := by rw [hB2] at hcancel; linarith
    exact ⟨hu_eq, hv_eq, Or.inr ⟨hB2, h64⟩⟩
  · exact ⟨hu_eq, hv_eq, Or.inl (by omega)⟩

/-! ## 3. Reusable Pure-Integer Convergent Step Engines -/

/-- Even convergent exclusion step (zero `B = 0` sandwich hits). -/
private theorem even_conv_step {p q p' q' c A0 A1 : ℤ} {m n : ℕ}
    (hq : 0 < q) (hq' : 0 < q') (hdet : p' * q - p * q' = 1)
    (hc_eq : 25 * q ^ 5 - p ^ 5 = c) (hc_pos : 0 < c) (hp'_gt : 25 * q' ^ 5 < p' ^ 5)
    (hratio : 19 * q ≤ 10 * p)
    (hA0_lo : A0 ^ 2 * c ≤ 90 * q ^ 3) (hA0_hi : 91 * q ^ 3 ≤ (A0 + 1) ^ 2 * c)
    (hA1_bound : (A1 - 1) * q < q + q' ∧ q + q' ≤ A1 * q)
    (hBneg1 : 7 * q + 5 * q' ≤ 5 * A1 * q ∨
      25 * (A1 * q - q') ^ 5 - (A1 * p - p') ^ 5 ≤ 90 * (A1 * q - q') ^ 3 ∨
      91 * (A1 * q - q') ^ 3 ≤ 25 * (A1 * q - q') ^ 5 - (A1 * p - p') ^ 5)
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : q ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ q') : False := by
  have hp_lt : p ^ 5 < 25 * q ^ 5 := by linarith
  have ⟨hs_lo, hs_hi⟩ := k5_diophantine_sandwich heq
  have ⟨hu_eq, hv_eq, hB⟩ := k5_convergent_bracket_even hq hq' hdet hp_lt hp'_gt hratio heq hlo hhi
  set u : ℤ := (m : ℤ) + 3
  set v : ℤ := (n : ℤ) + 3
  set A : ℤ := p' * v - q' * u
  clear_value A
  rcases hB with hB0 | ⟨hBm1, h5v⟩
  · rw [hB0, zero_mul, add_zero] at hu_eq hv_eq
    have hA_pos : 0 < A := by nlinarith
    have hA3_pos : 0 < A ^ 3 := pow_pos hA_pos 3
    have hid : 25 * v ^ 5 - u ^ 5 = A ^ 3 * (A ^ 2 * c) := by
      rw [hu_eq, hv_eq]; linear_combination A ^ 5 * hc_eq
    have hv3 : v ^ 3 = A ^ 3 * q ^ 3 := by rw [hv_eq]; ring
    have hloA : 90 * q ^ 3 < A ^ 2 * c := by
      have h1 : A ^ 3 * (90 * q ^ 3) < A ^ 3 * (A ^ 2 * c) := by linarith
      exact lt_of_mul_lt_mul_left h1 (le_of_lt hA3_pos)
    have hhiA : A ^ 2 * c < 91 * q ^ 3 := by
      have h1 : A ^ 3 * (A ^ 2 * c) < A ^ 3 * (91 * q ^ 3) := by linarith
      exact lt_of_mul_lt_mul_left h1 (le_of_lt hA3_pos)
    have hA0_nn : 0 ≤ A0 := by
      by_contra hlt
      have hsq : (A0 + 1) ^ 2 ≤ A0 ^ 2 := by nlinarith
      have hmul : (A0 + 1) ^ 2 * c ≤ A0 ^ 2 * c := mul_le_mul_of_nonneg_right hsq (le_of_lt hc_pos)
      have hq3_pos : 0 < q ^ 3 := pow_pos hq 3
      linarith
    by_cases hle : A ≤ A0
    · have hsq : A ^ 2 ≤ A0 ^ 2 := pow_le_pow_left₀ (le_of_lt hA_pos) hle 2
      have hmul : A ^ 2 * c ≤ A0 ^ 2 * c := mul_le_mul_of_nonneg_right hsq (le_of_lt hc_pos)
      linarith
    · have hge : A0 + 1 ≤ A := by omega
      have hsq : (A0 + 1) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by omega) hge 2
      have hmul : (A0 + 1) ^ 2 * c ≤ A ^ 2 * c := mul_le_mul_of_nonneg_right hsq (le_of_lt hc_pos)
      linarith
  · rw [hBm1] at hu_eq hv_eq
    have hAq_lo : q + q' ≤ A * q := by linarith
    have hAq_hi : 5 * A * q < 7 * q + 5 * q' := by linarith
    have hA_ge : A1 ≤ A := by
      by_contra hlt
      have : A ≤ A1 - 1 := by omega
      have : A * q ≤ (A1 - 1) * q := mul_le_mul_of_nonneg_right this (le_of_lt hq)
      linarith [hA1_bound.1]
    have hA_le : A ≤ A1 := by
      by_contra hgt
      have : A1 + 1 ≤ A := by omega
      have h1 : (A1 + 1) * q ≤ A * q := mul_le_mul_of_nonneg_right this (le_of_lt hq)
      linarith [hA1_bound.2]
    have hA_eq : A = A1 := by omega
    subst hA_eq
    have hu' : u = A * p - p' := by linarith
    have hv' : v = A * q - q' := by linarith
    rcases hBneg1 with h1 | h2 | h3
    · linarith
    · rw [hu', hv'] at hs_lo; linarith
    · rw [hu', hv'] at hs_hi; linarith

/-- Even convergent exclusion step with one `B = 0` sandwich hit (`A = Ahit`),
discharged by the `u % 125 ∈ {0, 1, 2, 123, 124}` obstruction from `k5_five_adic_centered`. -/
private theorem even_conv_step_hit {p q p' q' c Ahit A1 : ℤ} {m n : ℕ}
    (hq : 0 < q) (hq' : 0 < q') (hdet : p' * q - p * q' = 1)
    (hc_eq : 25 * q ^ 5 - p ^ 5 = c) (hc_pos : 0 < c) (hp'_gt : 25 * q' ^ 5 < p' ^ 5)
    (hratio : 19 * q ≤ 10 * p)
    (hAhit_lo : (Ahit - 1) ^ 2 * c ≤ 90 * q ^ 3) (hAhit_hi : 91 * q ^ 3 ≤ (Ahit + 1) ^ 2 * c)
    (hmod125 : ¬ ((Ahit * p) % 125 = 0 ∨ (Ahit * p) % 125 = 1 ∨ (Ahit * p) % 125 = 2 ∨
      (Ahit * p) % 125 = 123 ∨ (Ahit * p) % 125 = 124))
    (hA1_bound : (A1 - 1) * q < q + q' ∧ q + q' ≤ A1 * q)
    (hBneg1 : 7 * q + 5 * q' ≤ 5 * A1 * q ∨
      25 * (A1 * q - q') ^ 5 - (A1 * p - p') ^ 5 ≤ 90 * (A1 * q - q') ^ 3 ∨
      91 * (A1 * q - q') ^ 3 ≤ 25 * (A1 * q - q') ^ 5 - (A1 * p - p') ^ 5)
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : q ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ q') : False := by
  have hp_lt : p ^ 5 < 25 * q ^ 5 := by linarith
  have ⟨hs_lo, hs_hi⟩ := k5_diophantine_sandwich heq
  have ⟨_, hu_mod125, _, _, _, _⟩ := k5_five_adic_centered heq
  have ⟨hu_eq, hv_eq, hB⟩ := k5_convergent_bracket_even hq hq' hdet hp_lt hp'_gt hratio heq hlo hhi
  set u : ℤ := (m : ℤ) + 3
  set v : ℤ := (n : ℤ) + 3
  set A : ℤ := p' * v - q' * u
  clear_value A
  rcases hB with hB0 | ⟨hBm1, h5v⟩
  · rw [hB0, zero_mul, add_zero] at hu_eq hv_eq
    have hA_pos : 0 < A := by nlinarith
    have hA3_pos : 0 < A ^ 3 := pow_pos hA_pos 3
    have hid : 25 * v ^ 5 - u ^ 5 = A ^ 3 * (A ^ 2 * c) := by
      rw [hu_eq, hv_eq]; linear_combination A ^ 5 * hc_eq
    have hv3 : v ^ 3 = A ^ 3 * q ^ 3 := by rw [hv_eq]; ring
    have hloA : 90 * q ^ 3 < A ^ 2 * c := by
      have h1 : A ^ 3 * (90 * q ^ 3) < A ^ 3 * (A ^ 2 * c) := by linarith
      exact lt_of_mul_lt_mul_left h1 (le_of_lt hA3_pos)
    have hhiA : A ^ 2 * c < 91 * q ^ 3 := by
      have h1 : A ^ 3 * (A ^ 2 * c) < A ^ 3 * (91 * q ^ 3) := by linarith
      exact lt_of_mul_lt_mul_left h1 (le_of_lt hA3_pos)
    have hAhit_pos : 1 ≤ Ahit := by
      by_contra hlt
      have hsq : (Ahit + 1) ^ 2 ≤ (Ahit - 1) ^ 2 := by nlinarith
      have hmul : (Ahit + 1) ^ 2 * c ≤ (Ahit - 1) ^ 2 * c :=
        mul_le_mul_of_nonneg_right hsq (le_of_lt hc_pos)
      have hq3_pos : 0 < q ^ 3 := pow_pos hq 3
      linarith
    have hA_ge : Ahit ≤ A := by
      by_contra hlt
      have hle : A ≤ Ahit - 1 := by omega
      have hsq : A ^ 2 ≤ (Ahit - 1) ^ 2 := pow_le_pow_left₀ (le_of_lt hA_pos) hle 2
      have hmul : A ^ 2 * c ≤ (Ahit - 1) ^ 2 * c := mul_le_mul_of_nonneg_right hsq (le_of_lt hc_pos)
      linarith
    have hA_le : A ≤ Ahit := by
      by_contra hgt
      have hge : Ahit + 1 ≤ A := by omega
      have hsq : (Ahit + 1) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by omega) hge 2
      have hmul : (Ahit + 1) ^ 2 * c ≤ A ^ 2 * c := mul_le_mul_of_nonneg_right hsq (le_of_lt hc_pos)
      linarith
    have hA_eq : A = Ahit := by omega
    rw [hA_eq] at hu_eq
    rw [hu_eq] at hu_mod125
    exact hmod125 hu_mod125
  · rw [hBm1] at hu_eq hv_eq
    have hAq_lo : q + q' ≤ A * q := by linarith
    have hAq_hi : 5 * A * q < 7 * q + 5 * q' := by linarith
    have hA_ge : A1 ≤ A := by
      by_contra hlt
      have : A ≤ A1 - 1 := by omega
      have : A * q ≤ (A1 - 1) * q := mul_le_mul_of_nonneg_right this (le_of_lt hq)
      linarith [hA1_bound.1]
    have hA_le : A ≤ A1 := by
      by_contra hgt
      have : A1 + 1 ≤ A := by omega
      have h1 : (A1 + 1) * q ≤ A * q := mul_le_mul_of_nonneg_right this (le_of_lt hq)
      linarith [hA1_bound.2]
    have hA_eq : A = A1 := by omega
    subst hA_eq
    have hu' : u = A * p - p' := by linarith
    have hv' : v = A * q - q' := by linarith
    rcases hBneg1 with h1 | h2 | h3
    · linarith
    · rw [hu', hv'] at hs_lo; linarith
    · rw [hu', hv'] at hs_hi; linarith

/-- Shared `B = 1` quadratic inequalities for odd convergent steps. -/
private lemma odd_B1_quads {p q c u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hc_eq : p ^ 5 - 25 * q ^ 5 = c)
    (_hratio_lo : 19036 * q ≤ 10000 * p) (hratio_hi : 10000 * p ≤ 19037 * q)
    (hu_lo : 19036 * v < 10000 * u) (hu_hi : 10000 * u < 19037 * v)
    (hs_lo : 90 * v ^ 3 < 25 * v ^ 5 - u ^ 5) (hs_hi : 25 * v ^ 5 - u ^ 5 < 91 * v ^ 3)
    (hB1 : p * v - q * u = 1) :
    100 * c * v ^ 2 - 6567 * q ^ 4 * v + 9000 * q ^ 5 < 0 ∧
    0 < 100 * c * v ^ 2 - 6565 * q ^ 4 * v + 9100 * q ^ 5 := by
  have hu_pos : 0 < u := by linarith
  have hpv_le : q * u ≤ p * v := by linarith
  have hlo5 := fifth_diff_ge_6565 (a := p * v) (b := q * u) (A := q * v)
    (by positivity) hpv_le (by nlinarith) (by nlinarith)
  have hhi5 := fifth_diff_le_6567 (a := p * v) (b := q * u) (A := q * v)
    (by positivity) hpv_le (by nlinarith) (by nlinarith)
  rw [hB1, mul_one] at hlo5 hhi5
  have hid : (p * v) ^ 5 - (q * u) ^ 5 =
      v ^ 5 * c + q ^ 5 * (25 * v ^ 5 - u ^ 5) := by
    linear_combination v ^ 5 * hc_eq
  have hq5_pos : 0 < q ^ 5 := pow_pos hq 5
  have hv3_pos : 0 < v ^ 3 := pow_pos hv 3
  have h1 : 100 * (v ^ 5 * c + 90 * q ^ 5 * v ^ 3) < 6567 * (q * v) ^ 4 := by
    have hmul : q ^ 5 * (90 * v ^ 3) < q ^ 5 * (25 * v ^ 5 - u ^ 5) :=
      mul_lt_mul_of_pos_left hs_lo hq5_pos
    linarith
  have h2 : 6565 * (q * v) ^ 4 < 100 * (v ^ 5 * c + 91 * q ^ 5 * v ^ 3) := by
    have hmul : q ^ 5 * (25 * v ^ 5 - u ^ 5) < q ^ 5 * (91 * v ^ 3) :=
      mul_lt_mul_of_pos_left hs_hi hq5_pos
    linarith
  constructor
  · have hf : (100 * c * v ^ 2 - 6567 * q ^ 4 * v + 9000 * q ^ 5) * v ^ 3 < 0 := by
      have hrew : (100 * c * v ^ 2 - 6567 * q ^ 4 * v + 9000 * q ^ 5) * v ^ 3 =
          100 * (v ^ 5 * c + 90 * q ^ 5 * v ^ 3) - 6567 * (q * v) ^ 4 := by ring
      linarith
    nlinarith
  · have hf : 0 < (100 * c * v ^ 2 - 6565 * q ^ 4 * v + 9100 * q ^ 5) * v ^ 3 := by
      have hrew : (100 * c * v ^ 2 - 6565 * q ^ 4 * v + 9100 * q ^ 5) * v ^ 3 =
          100 * (v ^ 5 * c + 91 * q ^ 5 * v ^ 3) - 6565 * (q * v) ^ 4 := by ring
      linarith
    nlinarith

/-- Shared `B = 2` elimination for odd convergent steps. -/
private lemma odd_B2_elim {p q p' q' r2 u v r : ℤ} (hq : 0 < q)
    (hs_lo : 90 * v ^ 3 < 25 * v ^ 5 - u ^ 5) (hs_hi : 25 * v ^ 5 - u ^ 5 < 91 * v ^ 3)
    (hr2_bound : 64 * r2 * q ≤ 128 * q' - 64 * q ∧ 128 * q' - 64 * q < 64 * (r2 + 1) * q)
    (hB2 : 64 * r2 * q ≤ 128 * q' - 91 * q ∨
      25 * (2 * q' - r2 * q) ^ 5 - (2 * p' - r2 * p) ^ 5 ≤ 90 * (2 * q' - r2 * q) ^ 3 ∨
      91 * (2 * q' - r2 * q) ^ 3 ≤ 25 * (2 * q' - r2 * q) ^ 5 - (2 * p' - r2 * p) ^ 5)
    (hlo : q ≤ v) (h64 : 64 * v < 91 * q)
    (hur : u = 2 * p' - r * p) (hvr : v = 2 * q' - r * q) : False := by
  have hr_le : r ≤ r2 := by
    by_contra hgt
    have hge : r2 + 1 ≤ r := by omega
    have hmul : 64 * (r2 + 1) * q ≤ 64 * r * q := by nlinarith
    linarith [hr2_bound.2]
  have hr_ge : r2 ≤ r := by
    by_contra hlt
    have hle : r ≤ r2 - 1 := by omega
    have hmul : 64 * r * q ≤ 64 * (r2 - 1) * q := by nlinarith
    linarith [hr2_bound.1]
  have hr_eq : r = r2 := by omega
  subst hr_eq
  rcases hB2 with h1 | h2 | h3
  · linarith
  · rw [hur, hvr] at hs_lo; linarith
  · rw [hur, hvr] at hs_hi; linarith

/-- Odd convergent exclusion step (negative discriminant case `43125489 * q^3 ≤ 3600000 * c`). -/
private theorem odd_conv_step_disc {p q p' q' c r2 : ℤ} {m n : ℕ}
    (hq : 0 < q) (hq' : 0 < q') (hdet : p * q' - p' * q = 1)
    (hc_eq : p ^ 5 - 25 * q ^ 5 = c) (hc_pos : 0 < c)
    (hratio_lo : 19036 * q ≤ 10000 * p) (hratio_hi : 10000 * p ≤ 19037 * q)
    (hcq' : c * q' < 66 * q ^ 4)
    (hr2_bound : 64 * r2 * q ≤ 128 * q' - 64 * q ∧ 128 * q' - 64 * q < 64 * (r2 + 1) * q)
    (hdisc : 43125489 * q ^ 3 ≤ 3600000 * c)
    (hB2 : 64 * r2 * q ≤ 128 * q' - 91 * q ∨
      25 * (2 * q' - r2 * q) ^ 5 - (2 * p' - r2 * p) ^ 5 ≤ 90 * (2 * q' - r2 * q) ^ 3 ∨
      91 * (2 * q' - r2 * q) ^ 3 ≤ 25 * (2 * q' - r2 * q) ^ 5 - (2 * p' - r2 * p) ^ 5)
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : q ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ q') : False := by
  have hp_gt : 25 * q ^ 5 < p ^ 5 := by linarith
  have hcq'' : (p ^ 5 - 25 * q ^ 5) * q' < 66 * q ^ 4 := by rwa [hc_eq]
  have h19 : 19 * q ≤ 10 * p := by linarith
  have ⟨hs_lo, hs_hi⟩ := k5_diophantine_sandwich heq
  have ⟨_, hu_lo⟩ := k5_lower_ratio_sharp heq
  have ⟨_, hu_hi⟩ := k5_upper_ratio_sharp heq
  have ⟨hu_eq, hv_eq, hB⟩ := k5_convergent_bracket_odd hq hq' hdet hp_gt hcq'' h19 heq hlo hhi
  set u : ℤ := (m : ℤ) + 3
  set v : ℤ := (n : ℤ) + 3
  set A : ℤ := q' * u - p' * v
  have hv_pos : 0 < v := lt_of_lt_of_le hq hlo
  rcases hB with hB1 | ⟨hB2_eq, h64⟩
  · have ⟨hP1, _⟩ := odd_B1_quads hq hv_pos hc_eq hratio_lo hratio_hi hu_lo hu_hi hs_lo hs_hi hB1
    have hcomp : 0 ≤ (200 * c * v - 6567 * q ^ 4) ^ 2 := sq_nonneg _
    have hq5_nn : 0 ≤ q ^ 5 := pow_nonneg (le_of_lt hq) 5
    have hdisc_mul : 0 ≤ (3600000 * c - 43125489 * q ^ 3) * q ^ 5 :=
      mul_nonneg (by linarith) hq5_nn
    have hid : 400 * c * (100 * c * v ^ 2 - 6567 * q ^ 4 * v + 9000 * q ^ 5) =
        (200 * c * v - 6567 * q ^ 4) ^ 2 + (3600000 * c - 43125489 * q ^ 3) * q ^ 5 := by ring
    have hneg : 400 * c * (100 * c * v ^ 2 - 6567 * q ^ 4 * v + 9000 * q ^ 5) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hP1
    linarith
  · rw [hB2_eq] at hu_eq hv_eq
    exact odd_B2_elim (r := -A) hq hs_lo hs_hi hr2_bound hB2 hlo h64 (by linarith) (by linarith)

/-- Odd convergent exclusion step (positive discriminant case, discharged by the 6-check
convexity split on `P1(r)` and `P2(r)` at `(rlo, rhi)`). -/
private theorem odd_conv_step_split {p q p' q' c r2 rlo rhi : ℤ} {m n : ℕ}
    (hq : 0 < q) (hq' : 0 < q') (hdet : p * q' - p' * q = 1)
    (hc_eq : p ^ 5 - 25 * q ^ 5 = c) (hc_pos : 0 < c)
    (hratio_lo : 19036 * q ≤ 10000 * p) (hratio_hi : 10000 * p ≤ 19037 * q)
    (hcq' : c * q' < 66 * q ^ 4)
    (hr2_bound : 64 * r2 * q ≤ 128 * q' - 64 * q ∧ 128 * q' - 64 * q < 64 * (r2 + 1) * q)
    (hP1_lo : 0 ≤ 100 * c * (q' - rlo * q) ^ 2 - 6567 * q ^ 4 * (q' - rlo * q) + 9000 * q ^ 5)
    (hS1_lo : 2 * (100 * c * q ^ 2) * rlo ≤ 200 * c * q * q' - 6567 * q ^ 5)
    (hP2_lo : 100 * c * (q' - (rlo + 1) * q) ^ 2 - 6565 * q ^ 4 * (q' - (rlo + 1) * q) + 9100 * q ^ 5 ≤ 0)
    (hP2_hi : 100 * c * (q' - rhi * q) ^ 2 - 6565 * q ^ 4 * (q' - rhi * q) + 9100 * q ^ 5 ≤ 0)
    (hP1_hi : 0 ≤ 100 * c * (q' - (rhi + 1) * q) ^ 2 - 6567 * q ^ 4 * (q' - (rhi + 1) * q) + 9000 * q ^ 5)
    (hS1_hi : 200 * c * q * q' - 6567 * q ^ 5 ≤ 2 * (100 * c * q ^ 2) * (rhi + 1))
    (hB2 : 64 * r2 * q ≤ 128 * q' - 91 * q ∨
      25 * (2 * q' - r2 * q) ^ 5 - (2 * p' - r2 * p) ^ 5 ≤ 90 * (2 * q' - r2 * q) ^ 3 ∨
      91 * (2 * q' - r2 * q) ^ 3 ≤ 25 * (2 * q' - r2 * q) ^ 5 - (2 * p' - r2 * p) ^ 5)
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : q ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ q') : False := by
  have hp_gt : 25 * q ^ 5 < p ^ 5 := by linarith
  have hcq'' : (p ^ 5 - 25 * q ^ 5) * q' < 66 * q ^ 4 := by rwa [hc_eq]
  have h19 : 19 * q ≤ 10 * p := by linarith
  have ⟨hs_lo, hs_hi⟩ := k5_diophantine_sandwich heq
  have ⟨_, hu_lo⟩ := k5_lower_ratio_sharp heq
  have ⟨_, hu_hi⟩ := k5_upper_ratio_sharp heq
  have ⟨hu_eq, hv_eq, hB⟩ := k5_convergent_bracket_odd hq hq' hdet hp_gt hcq'' h19 heq hlo hhi
  set u : ℤ := (m : ℤ) + 3
  set v : ℤ := (n : ℤ) + 3
  set A : ℤ := q' * u - p' * v
  have hv_pos : 0 < v := lt_of_lt_of_le hq hlo
  rcases hB with hB1 | ⟨hB2_eq, h64⟩
  · have ⟨hP1, hP2⟩ := odd_B1_quads hq hv_pos hc_eq hratio_lo hratio_hi hu_lo hu_hi hs_lo hs_hi hB1
    set r : ℤ := -A
    have hv_r : v = q' - r * q := by rw [hB1, one_mul] at hv_eq; dsimp [r]; linarith
    set a : ℤ := 100 * c * q ^ 2
    set b1 : ℤ := 200 * c * q * q' - 6567 * q ^ 5
    set d1 : ℤ := 100 * c * q' ^ 2 - 6567 * q ^ 4 * q' + 9000 * q ^ 5
    set b2 : ℤ := 200 * c * q * q' - 6565 * q ^ 5
    set d2 : ℤ := 100 * c * q' ^ 2 - 6565 * q ^ 4 * q' + 9100 * q ^ 5
    have ha_pos : 0 < a := by positivity
    have hrew1 (t : ℤ) :
        100 * c * (q' - t * q) ^ 2 - 6567 * q ^ 4 * (q' - t * q) + 9000 * q ^ 5 =
          a * t ^ 2 - b1 * t + d1 := by dsimp [a, b1, d1]; ring
    have hrew2 (t : ℤ) :
        100 * c * (q' - t * q) ^ 2 - 6565 * q ^ 4 * (q' - t * q) + 9100 * q ^ 5 =
          a * t ^ 2 - b2 * t + d2 := by dsimp [a, b2, d2]; ring
    rw [hv_r, hrew1 r] at hP1
    rw [hv_r, hrew2 r] at hP2
    rw [hrew1 rlo] at hP1_lo
    rw [hrew2 (rlo + 1)] at hP2_lo
    rw [hrew2 rhi] at hP2_hi
    rw [hrew1 (rhi + 1)] at hP1_hi
    by_cases h1 : r ≤ rlo
    · have := quad_nonneg_le (r := r) ha_pos h1 hP1_lo hS1_lo; linarith
    · by_cases h2 : r ≤ rhi
      · have := quad_nonpos_between (r := r) ha_pos (by omega) h2 hP2_lo hP2_hi; linarith
      · have := quad_nonneg_ge (r := r) ha_pos (by omega) hP1_hi hS1_hi; linarith
  · rw [hB2_eq] at hu_eq hv_eq
    exact odd_B2_elim (r := -A) hq hs_lo hs_hi hr2_bound hB2 hlo h64 (by linarith) (by linarith)

/-! ## 4. Explicit 34-Convergent Pure-Integer Chain (`v = 301 → 2.36 × 10^22`) -/

private theorem excl_k5_conv_7 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (301 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 5802) : False :=
  odd_conv_step_split
    (p := 573) (q := 301) (p' := 11045) (q' := 5802) (c := 88636568) (r2 := 37) (rlo := 0) (rhi := 17)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_8 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (5802 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 6103) : False :=
  even_conv_step
    (p := 11045) (q := 5802) (p' := 11618) (q' := 6103) (c := 11342322697675) (A0 := 1) (A1 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_9 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (6103 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 79038) : False :=
  odd_conv_step_split
    (p := 11618) (q := 6103) (p' := 150461) (q' := 79038) (c := 1094690428993) (r2 := 24) (rlo := 0) (rhi := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_10 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (79038 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 85141) : False :=
  even_conv_step
    (p := 150461) (q := 79038) (p' := 162079) (q' := 85141) (c := 21078202972250899) (A0 := 1) (A1 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_11 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (85141 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 249320) : False :=
  odd_conv_step_disc
    (p := 162079) (q := 85141) (p' := 474619) (q' := 249320) (c := 13082037821123874) (r2 := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_12 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (249320 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 1331741) : False :=
  even_conv_step
    (p := 474619) (q := 249320) (p' := 2535174) (q' := 1331741) (c := 163096000341390901) (A0 := 2) (A1 := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_13 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (1331741 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 1581061) : False :=
  odd_conv_step_disc
    (p := 2535174) (q := 1331741) (p' := 3009793) (q' := 1581061) (c := 119227258494216127099) (r2 := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num))) heq hlo hhi

private theorem excl_k5_conv_14 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (1581061 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 13980229) : False :=
  even_conv_step
    (p := 3009793) (q := 1581061) (p' := 26613518) (q' := 13980229) (c := 26900653959897100332) (A0 := 3) (A1 := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num))) heq hlo hhi

private theorem excl_k5_conv_15 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (13980229 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 15561290) : False :=
  odd_conv_step_disc
    (p := 26613518) (q := 13980229) (p' := 29623311) (q' := 15561290) (c := 132375628100372083465843) (r2 := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num))) heq hlo hhi

private theorem excl_k5_conv_16 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (15561290 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 76225389) : False :=
  even_conv_step
    (p := 29623311) (q := 15561290) (p' := 145106762) (q' := 76225389) (c := 49231188461089812762449) (A0 := 2) (A1 := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num))) heq hlo hhi

private theorem excl_k5_conv_17 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (76225389 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 549139013) : False :=
  odd_conv_step_split
    (p := 145106762) (q := 76225389) (p' := 1045370645) (q' := 549139013) (c := 3615404462022408034440107) (r2 := 13) (rlo := 0) (rhi := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr (Or.inr (by norm_num))) heq hlo hhi

private theorem excl_k5_conv_18 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (549139013 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 625364402) : False :=
  even_conv_step
    (p := 1045370645) (q := 549139013) (p' := 1190477407) (q' := 625364402) (c := 8177367105946366697814004200) (A0 := 1) (A1 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_19 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (625364402 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 3675961023) : False :=
  odd_conv_step_split
    (p := 1190477407) (q := 625364402) (p' := 6997757680) (q' := 3675961023) (c := 2625516334931902875899203007) (r2 := 10) (rlo := 1) (rhi := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_20 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (3675961023 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 15329208494) : False :=
  even_conv_step
    (p := 6997757680) (q := 3675961023) (p' := 29181508127) (q' := 15329208494) (c := 747394248781272007572229233575) (A0 := 2) (A1 := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_21 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (15329208494 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 80322003493) : False :=
  odd_conv_step_disc
    (p := 29181508127) (q := 15329208494) (p' := 152905298315) (q' := 80322003493) (c := 43820447600289531440580374703807) (r2 := 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_22 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (80322003493 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 497261229452) : False :=
  even_conv_step_hit
    (p := 152905298315) (q := 80322003493) (p' := 946613298017) (q' := 497261229452) (c := 5213945358172326744244262692070450) (Ahit := 3) (A1 := 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_23 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (497261229452 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 1074844462397) : False :=
  odd_conv_step_disc
    (p := 946613298017) (q := 497261229452) (p' := 2046131894349) (q' := 1074844462397) (c := 2568294285029367334631640478018809057) (r2 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inr (by norm_num))) heq hlo hhi

private theorem excl_k5_conv_24 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (1074844462397 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 1572105691849) : False :=
  even_conv_step
    (p := 2046131894349) (q := 1074844462397) (p' := 2992745192366) (q' := 1572105691849) (c := 55060968494369498684598794237726547176) (A0 := 1) (A1 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_25 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (1572105691849 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 85968551822243) : False :=
  odd_conv_step_split
    (p := 2992745192366) (q := 1572105691849) (p' := 163654372282113) (q' := 85968551822243) (c := 4593326340465146828614954003116040351) (r2 := 108) (rlo := 0) (rhi := 53)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr (Or.inr (by norm_num))) heq hlo hhi

private theorem excl_k5_conv_26 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (85968551822243 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 87540657514092) : False :=
  even_conv_step
    (p := 163654372282113) (q := 85968551822243) (p' := 166647117474479) (q' := 87540657514092) (c := 35349994394057455701238160433457678349624282) (A0 := 1) (A1 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_27 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (87540657514092 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 611212496906795) : False :=
  odd_conv_step_split
    (p := 166647117474479) (q := 87540657514092) (p' := 1163537077128987) (q' := 611212496906795) (c := 6153495407280176537737498136595161346207599) (r2 := 12) (rlo := 1) (rhi := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_28 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (611212496906795 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 3143603142048067) : False :=
  even_conv_step
    (p := 1163537077128987) (q := 611212496906795) (p' := 5984332503119414) (q' := 3143603142048067) (c := 2582254588454764014735899857312830989207198168) (A0 := 2) (A1 := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_29 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (3143603142048067 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 3754815638954862) : False :=
  odd_conv_step_disc
    (p := 5984332503119414) (q := 3143603142048067) (p' := 7147869580248401) (q' := 3754815638954862) (c := 1198133806273523127791380265065653991713104162149) (r2 := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inr (by norm_num))) heq hlo hhi

private theorem excl_k5_conv_30 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (3754815638954862 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 6898418781002929) : False :=
  even_conv_step
    (p := 7147869580248401) (q := 3754815638954862) (p' := 13132202083367815) (q' := 6898418781002929) (c := 1239123544182048667286745502376320819323918078799) (A0 := 1) (A1 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inr (by norm_num))) heq hlo hhi

private theorem excl_k5_conv_31 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (6898418781002929 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 10653234419957791) : False :=
  odd_conv_step_disc
    (p := 13132202083367815) (q := 6898418781002929) (p' := 20280071663616216) (q' := 10653234419957791) (c := 13666348473438746745856555938534222161945675493150) (r2 := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inr (by norm_num))) heq hlo hhi

private theorem excl_k5_conv_32 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (10653234419957791 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 326495451379736659) : False :=
  even_conv_step
    (p := 20280071663616216) (q := 10653234419957791) (p' := 621534351991854295) (q' := 326495451379736659) (c := 2566065486667069998984697229044087326550419384199) (A0 := 6) (A1 := 32)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inr (by norm_num))) heq hlo hhi

private theorem excl_k5_conv_33 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (326495451379736659 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 990139588559167768) : False :=
  odd_conv_step_disc
    (p := 621534351991854295) (q := 326495451379736659) (p' := 1884883127639179101) (q' := 990139588559167768) (c := 658603879860212855140855752921827705804702584610001900) (r2 := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inr (by norm_num))) heq hlo hhi

private theorem excl_k5_conv_34 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (990139588559167768 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 2306774628498072195) : False :=
  even_conv_step
    (p := 1884883127639179101) (q := 990139588559167768) (p' := 4391300607270212497) (q' := 2306774628498072195) (c := 24364004204277979197418240458683022531075859205588743699) (A0 := 1) (A1 := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_35 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (2306774628498072195 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 7910463474053384353) : False :=
  odd_conv_step_disc
    (p := 4391300607270212497) (q := 2306774628498072195) (p' := 15058784949449816592) (q' := 7910463474053384353) (c := 205570680272557746491761930143525033389130185285358015382) (r2 := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_36 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (7910463474053384353 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 18127701576604840901) : False :=
  even_conv_step
    (p := 15058784949449816592) (q := 7910463474053384353) (p' := 34508870506169845681) (q' := 18127701576604840901) (c := 13974802989975629463155891694697525490005928715388626689593) (A0 := 1) (A1 := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_37 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (18127701576604840901 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 533613809195593770482) : False :=
  odd_conv_step_split
    (p := 34508870506169845681) (q := 18127701576604840901) (p' := 1015816029628375341341) (q' := 533613809195593770482) (c := 13196631297341861180958300880845165164365055557394648159876) (r2 := 57) (rlo := 1) (rhi := 27)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_38 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (533613809195593770482 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 2152582938358979922829) : False :=
  even_conv_step
    (p := 1015816029628375341341) (q := 533613809195593770482) (p' := 4097772989019671211045) (q' := 2152582938358979922829) (c := 2023647773696074595435699730699753487869694158963072025326858099) (A0 := 2) (A1 := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_39 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (2152582938358979922829 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 2686196747554573693311) : False :=
  odd_conv_step_disc
    (p := 4097772989019671211045) (q := 2152582938358979922829) (p' := 5113589018648046552386) (q' := 2686196747554573693311) (c := 480292154713492380121460290934909141848091794071408926019277774400) (r2 := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) heq hlo hhi

private theorem excl_k5_conv_40 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)))
    (hlo : (2686196747554573693311 : ℤ) ≤ (n : ℤ) + 3) (hhi : (n : ℤ) + 3 ≤ 23642156918795569469317) : False :=
  even_conv_step
    (p := 5113589018648046552386) (q := 2686196747554573693311) (p' := 45006485138204043630133) (q' := 23642156918795569469317) (c := 134796650557528382346260647744379468597786605416150611056182134599) (A0 := 3) (A1 := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num))) heq hlo hhi

/-- Upper bound `Vmax = q_41 = 23642156918795569469317 > 2.36 × 10^22` of the verified convergent chain. -/
abbrev k5Vmax : ℤ := 23642156918795569469317

/-- **Main Continued-Fraction Exclusion Theorem (`v ≤ 23642156918795569469317`)**:
No `m, n : ℕ` with `v = (n : ℤ) + 3 ≤ k5Vmax` satisfy
`∏ i ∈ Finset.Icc 1 5, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 5, (n + i)`. -/
theorem k5_no_sol_v_le_Vmax {m n : ℕ} (hv : (n : ℤ) + 3 ≤ k5Vmax) :
    (∏ i ∈ Finset.Icc 1 5, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)) := by
  intro heq
  have ⟨_, hv504⟩ := k5_v_ge_504 heq
  if h7 : (n : ℤ) + 3 ≤ 5802 then
    exact excl_k5_conv_7 heq (by omega) h7
  else
  if h8 : (n : ℤ) + 3 ≤ 6103 then
    exact excl_k5_conv_8 heq (by omega) h8
  else
  if h9 : (n : ℤ) + 3 ≤ 79038 then
    exact excl_k5_conv_9 heq (by omega) h9
  else
  if h10 : (n : ℤ) + 3 ≤ 85141 then
    exact excl_k5_conv_10 heq (by omega) h10
  else
  if h11 : (n : ℤ) + 3 ≤ 249320 then
    exact excl_k5_conv_11 heq (by omega) h11
  else
  if h12 : (n : ℤ) + 3 ≤ 1331741 then
    exact excl_k5_conv_12 heq (by omega) h12
  else
  if h13 : (n : ℤ) + 3 ≤ 1581061 then
    exact excl_k5_conv_13 heq (by omega) h13
  else
  if h14 : (n : ℤ) + 3 ≤ 13980229 then
    exact excl_k5_conv_14 heq (by omega) h14
  else
  if h15 : (n : ℤ) + 3 ≤ 15561290 then
    exact excl_k5_conv_15 heq (by omega) h15
  else
  if h16 : (n : ℤ) + 3 ≤ 76225389 then
    exact excl_k5_conv_16 heq (by omega) h16
  else
  if h17 : (n : ℤ) + 3 ≤ 549139013 then
    exact excl_k5_conv_17 heq (by omega) h17
  else
  if h18 : (n : ℤ) + 3 ≤ 625364402 then
    exact excl_k5_conv_18 heq (by omega) h18
  else
  if h19 : (n : ℤ) + 3 ≤ 3675961023 then
    exact excl_k5_conv_19 heq (by omega) h19
  else
  if h20 : (n : ℤ) + 3 ≤ 15329208494 then
    exact excl_k5_conv_20 heq (by omega) h20
  else
  if h21 : (n : ℤ) + 3 ≤ 80322003493 then
    exact excl_k5_conv_21 heq (by omega) h21
  else
  if h22 : (n : ℤ) + 3 ≤ 497261229452 then
    exact excl_k5_conv_22 heq (by omega) h22
  else
  if h23 : (n : ℤ) + 3 ≤ 1074844462397 then
    exact excl_k5_conv_23 heq (by omega) h23
  else
  if h24 : (n : ℤ) + 3 ≤ 1572105691849 then
    exact excl_k5_conv_24 heq (by omega) h24
  else
  if h25 : (n : ℤ) + 3 ≤ 85968551822243 then
    exact excl_k5_conv_25 heq (by omega) h25
  else
  if h26 : (n : ℤ) + 3 ≤ 87540657514092 then
    exact excl_k5_conv_26 heq (by omega) h26
  else
  if h27 : (n : ℤ) + 3 ≤ 611212496906795 then
    exact excl_k5_conv_27 heq (by omega) h27
  else
  if h28 : (n : ℤ) + 3 ≤ 3143603142048067 then
    exact excl_k5_conv_28 heq (by omega) h28
  else
  if h29 : (n : ℤ) + 3 ≤ 3754815638954862 then
    exact excl_k5_conv_29 heq (by omega) h29
  else
  if h30 : (n : ℤ) + 3 ≤ 6898418781002929 then
    exact excl_k5_conv_30 heq (by omega) h30
  else
  if h31 : (n : ℤ) + 3 ≤ 10653234419957791 then
    exact excl_k5_conv_31 heq (by omega) h31
  else
  if h32 : (n : ℤ) + 3 ≤ 326495451379736659 then
    exact excl_k5_conv_32 heq (by omega) h32
  else
  if h33 : (n : ℤ) + 3 ≤ 990139588559167768 then
    exact excl_k5_conv_33 heq (by omega) h33
  else
  if h34 : (n : ℤ) + 3 ≤ 2306774628498072195 then
    exact excl_k5_conv_34 heq (by omega) h34
  else
  if h35 : (n : ℤ) + 3 ≤ 7910463474053384353 then
    exact excl_k5_conv_35 heq (by omega) h35
  else
  if h36 : (n : ℤ) + 3 ≤ 18127701576604840901 then
    exact excl_k5_conv_36 heq (by omega) h36
  else
  if h37 : (n : ℤ) + 3 ≤ 533613809195593770482 then
    exact excl_k5_conv_37 heq (by omega) h37
  else
  if h38 : (n : ℤ) + 3 ≤ 2152582938358979922829 then
    exact excl_k5_conv_38 heq (by omega) h38
  else
  if h39 : (n : ℤ) + 3 ≤ 2686196747554573693311 then
    exact excl_k5_conv_39 heq (by omega) h39
  else
    exact excl_k5_conv_40 heq (by omega) hv

/-- **Clean Power-of-10 Corollary (`v ≤ 10^22`)**:
No `m, n : ℕ` with `(n : ℤ) + 3 ≤ 10 ^ 22` satisfy the `k = 5` product equation. -/
theorem k5_no_sol_v_le_10_pow_22 {m n : ℕ} (hv : (n : ℤ) + 3 ≤ 10 ^ 22) :
    (∏ i ∈ Finset.Icc 1 5, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)) :=
  k5_no_sol_v_le_Vmax (le_trans hv (by norm_num [k5Vmax]))

/-- **Every `k = 5` Solution Satisfies `v > 10^22` (`n ≥ 10^22 - 2`)**. -/
theorem k5_v_gt_10_pow_22 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i))) :
    (10 : ℤ) ^ 22 < (n : ℤ) + 3 := by
  by_contra hle
  exact k5_no_sol_v_le_10_pow_22 (by omega) heq

end Contribution.Erdos686FiveCFExclusionTwentyFive
