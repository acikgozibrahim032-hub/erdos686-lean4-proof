import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat

/-!
# Unconditional Exclusion of k = 2 for Erdős Problem #686 (N = 25)

Proves via exact midpoint square-completion (`(5 * (2*n + 3))^2 - (2*m + 3)^2 = 24`) and parity
factorization (`2 ∣ 5 * (2*n + 3) - (2*m + 3)` while `5 * (2*n + 3) + (2*m + 3) ≥ 18`, forcing
`24 ≥ 2 * 18 = 36`, contradiction) that no natural numbers `m, n : ℕ` satisfy
`∏ i ∈ Finset.Icc 1 2, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 2, (n + i)` (nor `Finset.range 2`,
nor rational quotient `25`).
-/

namespace Contribution.Erdos686TwoTwentyFive

private lemma prod2_Icc_eq (m : ℕ) :
    (∏ i ∈ Finset.Icc 1 2, (m + i)) = (m + 1) * (m + 2) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_singleton, Finset.prod_singleton,
    OfNat.one_ne_ofNat, not_false_eq_true]

private lemma prod2_range_eq_Icc (m : ℕ) :
    (∏ i ∈ Finset.range 2, (m + i + 1)) = ∏ i ∈ Finset.Icc 1 2, (m + i) := by
  have hIcc : Finset.Icc 1 2 = (Finset.range 2).image (· + 1) := by decide
  rw [hIcc, Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

private lemma prod2_pos (n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 2, (n + i) := by
  rw [prod2_Icc_eq]
  positivity

/-- Full unrestricted length-2 exclusion (`m, n : ℕ`, no disjointness assumption needed):
`(m + 1) * (m + 2) ≠ 25 * (n + 1) * (n + 2)` via `(5*(2n+3))^2 - (2m+3)^2 = 24`. -/
theorem length_two (m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 2, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 2, (n + i)) := by
  rw [prod2_Icc_eq m, prod2_Icc_eq n]
  intro heq
  have hfac : (5 * (2 * (n : ℤ) + 3) - (2 * (m : ℤ) + 3)) *
      (5 * (2 * (n : ℤ) + 3) + (2 * (m : ℤ) + 3)) = 24 := by
    have heqz : ((m : ℤ) + 1) * ((m : ℤ) + 2) = 25 * (((n : ℤ) + 1) * ((n : ℤ) + 2)) := by
      exact_mod_cast heq
    linarith only [heqz, show (5 * (2 * (n : ℤ) + 3) - (2 * (m : ℤ) + 3)) *
        (5 * (2 * (n : ℤ) + 3) + (2 * (m : ℤ) + 3)) - 24 =
        4 * (25 * (((n : ℤ) + 1) * ((n : ℤ) + 2)) - ((m : ℤ) + 1) * ((m : ℤ) + 2)) by ring]
  have hsum : (18 : ℤ) ≤ 5 * (2 * (n : ℤ) + 3) + (2 * (m : ℤ) + 3) := by omega
  have hdiff_ge : (2 : ℤ) ≤ 5 * (2 * (n : ℤ) + 3) - (2 * (m : ℤ) + 3) := by
    have hdiff_pos : 0 < 5 * (2 * (n : ℤ) + 3) - (2 * (m : ℤ) + 3) := by nlinarith only [hfac, hsum]
    omega
  nlinarith only [hfac, hsum, hdiff_ge]

/-- No integers `m ≥ n + 2` satisfy `∏_{i=1}^{2} (m + i) = 25 * ∏_{i=1}^{2} (n + i)`. -/
theorem no_sol_twenty_five_two_Icc :
    ¬ ∃ (m n : ℕ), m ≥ n + 2 ∧
      (∏ i ∈ Finset.Icc 1 2, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 2, (n + i)) := by
  rintro ⟨m, n, _, heq⟩
  exact length_two m n heq

/-- Official `Finset.range 2` formulation matching Erdős #686 (`N = 25`, `k = 2`). -/
theorem no_sol_twenty_five_two :
    ¬ ∃ (m n : ℕ), m ≥ n + 2 ∧
      (∏ i ∈ Finset.range 2, (m + i + 1)) = 25 * (∏ i ∈ Finset.range 2, (n + i + 1)) := by
  rintro ⟨m, n, hmn, heq⟩
  rw [prod2_range_eq_Icc m, prod2_range_eq_Icc n] at heq
  exact no_sol_twenty_five_two_Icc ⟨m, n, hmn, heq⟩

/-- Direct interface to the `k = 2` case of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem no_ratio_twenty_five_two (m n : ℕ) :
    (25 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 2, (m + i)) / (∏ i ∈ Finset.Icc 1 2, (n + i)) := by
  intro h
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 2, (n + i) := prod2_pos n
  have hd : ((∏ i ∈ Finset.Icc 1 2, (n + i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hz := (eq_div_iff hd).mp h
  have hn : 25 * (∏ i ∈ Finset.Icc 1 2, (n + i)) = ∏ i ∈ Finset.Icc 1 2, (m + i) := by
    exact_mod_cast hz
  exact length_two m n hn.symm

/-- Bridge theorem discharging the `k = 2` branch of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem erdos_686_variants_twenty_five_k2_bridge :
    ¬ ∃ (n : ℕ), ∃ m ≥ n + 2,
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 2, (m + i)) / (∏ i ∈ Finset.Icc 1 2, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  exact no_ratio_twenty_five_two m n h

end Contribution.Erdos686TwoTwentyFive
