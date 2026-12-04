import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat

/-!
# Unconditional Exclusion of k = 4 for Erdős Problem #686 (N = 25)

Proves via exact square-completion
`(m + 1) * (m + 2) * (m + 3) * (m + 4) = (m^2 + 5*m + 5)^2 - 1`
that `P_4(m) = 25 * P_4(n)` forces
`(5 * v - u) * (5 * v + u) = 24` with `u = m^2 + 5*m + 5 ≥ 5` and `v = n^2 + 5*n + 5 ≥ 5`,
so `5 * v + u ≥ 30 > 24` and `5 * v - u ≥ 1`, giving `24 ≥ 30`, contradiction.
No natural numbers `m, n : ℕ` (even without disjointness) satisfy the equation.
-/

namespace Contribution.Erdos686FourTwentyFive

private lemma prod4_Icc_eq (m : ℕ) :
    (∏ i ∈ Finset.Icc 1 4, (m + i)) = (m + 1) * (m + 2) * (m + 3) * (m + 4) := by
  have hIcc : Finset.Icc 1 4 = insert 1 (insert 2 (insert 3 ({4} : Finset ℕ))) := by decide
  rw [hIcc, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

private lemma prod4_range_eq_Icc (m : ℕ) :
    (∏ i ∈ Finset.range 4, (m + i + 1)) = ∏ i ∈ Finset.Icc 1 4, (m + i) := by
  have hIcc : Finset.Icc 1 4 = (Finset.range 4).image (· + 1) := by decide
  rw [hIcc, Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

private lemma prod4_pos (n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 4, (n + i) := by
  rw [prod4_Icc_eq]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos _))
    (Nat.succ_pos _)) (Nat.succ_pos _)

/-- Full unrestricted length-4 exclusion (`m, n : ℕ`, no disjointness assumption needed):
`(m + 1)(m + 2)(m + 3)(m + 4) ≠ 25 * (n + 1)(n + 2)(n + 3)(n + 4)`. -/
theorem length_four (m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 4, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 4, (n + i)) := by
  rw [prod4_Icc_eq m, prod4_Icc_eq n]
  intro heq
  set u : ℤ := (m : ℤ) ^ 2 + 5 * (m : ℤ) + 5
  set v : ℤ := (n : ℤ) ^ 2 + 5 * (n : ℤ) + 5
  have heqz : ((m : ℤ) + 1) * ((m : ℤ) + 2) * ((m : ℤ) + 3) * ((m : ℤ) + 4) =
      25 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3) * ((n : ℤ) + 4)) := by
    exact_mod_cast heq
  have hfac : (5 * v - u) * (5 * v + u) = 24 := by
    have hid : (5 * v - u) * (5 * v + u) - 24 =
        25 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3) * ((n : ℤ) + 4)) -
        ((m : ℤ) + 1) * ((m : ℤ) + 2) * ((m : ℤ) + 3) * ((m : ℤ) + 4) := by
      dsimp only [u, v]
      ring
    linarith only [heqz, hid]
  have hm0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
  have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  have hsum : (30 : ℤ) ≤ 5 * v + u := by
    dsimp only [u, v]
    nlinarith only [hm0, hn0]
  have hdiff_pos : 0 < 5 * v - u := by nlinarith only [hfac, hsum]
  have hdiff_ge : (1 : ℤ) ≤ 5 * v - u := by omega
  nlinarith only [hfac, hsum, hdiff_ge]

/-- No integers `m ≥ n + 4` satisfy `∏_{i=1}^{4} (m + i) = 25 * ∏_{i=1}^{4} (n + i)`. -/
theorem no_sol_twenty_five_four_Icc :
    ¬ ∃ (m n : ℕ), m ≥ n + 4 ∧
      (∏ i ∈ Finset.Icc 1 4, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 4, (n + i)) := by
  rintro ⟨m, n, _, heq⟩
  exact length_four m n heq

/-- Official `Finset.range 4` formulation matching Erdős #686 (`N = 25`, `k = 4`). -/
theorem no_sol_twenty_five_four :
    ¬ ∃ (m n : ℕ), m ≥ n + 4 ∧
      (∏ i ∈ Finset.range 4, (m + i + 1)) = 25 * (∏ i ∈ Finset.range 4, (n + i + 1)) := by
  rintro ⟨m, n, hmn, heq⟩
  rw [prod4_range_eq_Icc m, prod4_range_eq_Icc n] at heq
  exact no_sol_twenty_five_four_Icc ⟨m, n, hmn, heq⟩

/-- Direct interface to the `k = 4` case of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem no_ratio_twenty_five_four (m n : ℕ) :
    (25 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 4, (m + i)) / (∏ i ∈ Finset.Icc 1 4, (n + i)) := by
  intro h
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 4, (n + i) := prod4_pos n
  have hd : ((∏ i ∈ Finset.Icc 1 4, (n + i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hz := (eq_div_iff hd).mp h
  have hn : 25 * (∏ i ∈ Finset.Icc 1 4, (n + i)) = ∏ i ∈ Finset.Icc 1 4, (m + i) := by
    exact_mod_cast hz
  exact length_four m n hn.symm

/-- Bridge theorem discharging the `k = 4` branch of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem erdos_686_variants_twenty_five_k4_bridge :
    ¬ ∃ (n : ℕ), ∃ m ≥ n + 4,
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 4, (m + i)) / (∏ i ∈ Finset.Icc 1 4, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  exact no_ratio_twenty_five_four m n h

end Contribution.Erdos686FourTwentyFive
