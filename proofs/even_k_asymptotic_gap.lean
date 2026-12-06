import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import proofs.even_k_finiteness
import proofs.super_quadratic_bound

/-!
# Erdős Problem #686 (`N = 25`): Even-`k` Asymptotic Gap & Conditional Uniform Closure

This module connects the unconditional finiteness threshold `V0 r` / `N0 r` from
`proofs/even_k_finiteness.lean` with the super-quadratic lower bound
`k^2 * floor(log2 k) < 32 * n + 10 * k^2 + 24 * k` from
`proofs/super_quadratic_bound.lean` for even block lengths `k = 2 * r`.

## Main Results

1. **Explicit `V0(r)` & `N0(r)` Growth Lemmas:**
   - `V0_ge_components`, `V0_pos`, `N0_cast`, `N0_ge_two_mul_add_one`:
     exact component lower bounds and positivity for `V0 r` and `N0 r`.
   - `remBoundConst_bounds`: tight two-sided bounds on `remBoundConst r` in terms
     of the `ℓ₁` coefficient norm `∑ i ∈ Finset.range r, |(R_even_int_poly r).coeff i|`
     and `polyLowerSum (R_even_int_poly r)`.
   - `V0_le_explicit`: explicit upper bound on `V0 r` combining `2 * r + 1`,
     `4 * polyLowerSum (Q_even_int_poly r)`, `4 * polyLowerSum (R_even_int_poly r)`,
     and `remBoundConst r`.

2. **Super-Quadratic Lower Bounds for Even `k = 2 * r`:**
   - `even_k_super_quadratic_lower_bound`: for `r ≥ 6`, any solution `(m, n)` with
     `n + 2 * r ≤ m` satisfies `(2 * r)^2 * Nat.log 2 (2 * r) < 32 * n + 10 * (2 * r)^2 + 24 * (2 * r)`.
   - `even_k_solution_interval`: two-sided sandwich on `n` combining `N0 r` and the
     super-quadratic lower bound.
   - `even_k_crossing_gap_ineq`: any solution `(m, n)` at `r ≥ 6` forces
     `(2 * r)^2 * Nat.log 2 (2 * r) < 32 * N0 r + 10 * (2 * r)^2 + 24 * (2 * r)`.

3. **Crossing Exclusion & Conditional Uniform Closure:**
   - `even_k_excluded_of_V0_crossing` / `even_k_excluded_of_V0_crossing_int`:
     if `32 * N0 r + 10 * (2 * r)^2 + 24 * (2 * r) ≤ (2 * r)^2 * Nat.log 2 (2 * r)`,
     then no solution `(m, n)` exists for `k = 2 * r`.
   - `uniform_even_k_of_bound_crossing`: conditional uniform closure theorem for any
     effective upper bound `B : ℕ → ℕ` crossing `32 * B r + 10 * (2 * r)^2 + 24 * (2 * r) ≤ (2 * r)^2 * Nat.log 2 (2 * r)`
     for all `r ≥ R₀` (`R₀ ≥ 6`).
   - `uniform_even_k_of_V0_crossing` and `uniform_even_k_of_quadratic_bound`:
     specializations to `N0` and to any `O(r^2)` bound `B r ≤ C * r^2`.

4. **Explicit Cubic Lower Bound on `V0 r` & Unconditional Non-Crossing Gap:**
   - `Q_even_int_poly_coeff_sub_two`: exact formula
     `6 * (Q_even_int_poly r).coeff (r - 2) = -(S r * r * (4 * r^2 - 1))` for all `r ≥ 2`.
   - `V0_cubic_lower_bound` / `N0_cubic_lower_bound`: explicit cubic growth
     `8 * r^3 - 2 * r + 3 ≤ 3 * V0 r` for all `r ≥ 2`.
   - `even_k_V0_exceeds_super_quadratic` / `even_k_V0_gap_non_crossing`: proves that
     `(2 * r)^2 * Nat.log 2 (2 * r) < 32 * N0 r` for every `r ≥ 1`, so `V0 r` never
     crosses the super-quadratic lower bound on its own (formalizing the exact asymptotic gap).
-/

namespace Contribution.Erdos686EvenKAsymptoticGapTwentyFive

open Contribution.Erdos686EvenKFinitenessTwentyFive
open Contribution.Erdos686SuperQuadraticBoundTwentyFive

/-! ## 1. Explicit Growth & Structural Lemmas for `V0 r` and `N0 r` -/

/-- Exact component lower bounds satisfied by `V0 r`. -/
theorem V0_ge_components (r : ℕ) :
    2 * (r : ℤ) + 1 ≤ V0 r ∧
    4 * polyLowerSum (Q_even_int_poly r) + 1 ≤ V0 r ∧
    4 * polyLowerSum (R_even_int_poly r) + 1 ≤ V0 r ∧
    remBoundConst r + 1 ≤ V0 r := by
  refine ⟨le_max_left _ _, ?_, ?_, ?_⟩
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- `V0 r` is strictly positive for all `r : ℕ`. -/
theorem V0_pos (r : ℕ) : 0 < V0 r := by
  have h := (V0_ge_components r).1
  omega

/-- Cast of `N0 r` back to `ℤ` equals `V0 r`. -/
theorem N0_cast (r : ℕ) : (N0 r : ℤ) = V0 r := by
  dsimp only [N0]
  have h := V0_pos r
  omega

/-- `N0 r` is at least `2 * r + 1` for all `r : ℕ`. -/
theorem N0_ge_two_mul_add_one (r : ℕ) : 2 * r + 1 ≤ N0 r := by
  have h1 := (V0_ge_components r).1
  have h2 := N0_cast r
  omega

/-- Lower bound on `remBoundConst r` in terms of `polyLowerSum (R_even_int_poly r)`. -/
theorem polyLowerSum_R_le_remBoundConst {r : ℕ} (hr : 1 ≤ r) :
    26 * polyLowerSum (R_even_int_poly r) ≤ remBoundConst r := by
  have hdeg : (R_even_int_poly r).natDegree < r := R_even_int_poly_natDegree_lt hr
  have hsub : Finset.range (R_even_int_poly r).natDegree ⊆ Finset.range r :=
    Finset.range_mono (le_of_lt hdeg)
  have hterm :
      ∑ i ∈ Finset.range (R_even_int_poly r).natDegree, |(R_even_int_poly r).coeff i| * 26 ≤
        ∑ i ∈ Finset.range (R_even_int_poly r).natDegree, |(R_even_int_poly r).coeff i| * (5 ^ i + 25) := by
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h5 : (1 : ℤ) ≤ 5 ^ i := one_le_pow₀ (by norm_num)
    linarith
  have hsub2 :
      ∑ i ∈ Finset.range (R_even_int_poly r).natDegree, |(R_even_int_poly r).coeff i| * (5 ^ i + 25) ≤
        ∑ i ∈ Finset.range r, |(R_even_int_poly r).coeff i| * (5 ^ i + 25) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => mul_nonneg (abs_nonneg _) (by positivity)
  have hmul :
      26 * polyLowerSum (R_even_int_poly r) =
        ∑ i ∈ Finset.range (R_even_int_poly r).natDegree, |(R_even_int_poly r).coeff i| * 26 := by
    dsimp only [polyLowerSum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  dsimp only [remBoundConst]
  linarith

/-- Two-sided growth bounds on `remBoundConst r` in terms of the `ℓ₁` norm of `R_even_int_poly r`. -/
theorem remBoundConst_bounds {r : ℕ} (hr : 1 ≤ r) :
    26 * (∑ i ∈ Finset.range r, |(R_even_int_poly r).coeff i|) ≤ remBoundConst r ∧
    remBoundConst r ≤ (5 ^ (r - 1) + 25) * (∑ i ∈ Finset.range r, |(R_even_int_poly r).coeff i|) := by
  dsimp only [remBoundConst]
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h5 : (1 : ℤ) ≤ 5 ^ i := one_le_pow₀ (by norm_num)
    have habs : 0 ≤ |(R_even_int_poly r).coeff i| := abs_nonneg _
    nlinarith
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    have h5 : (5 : ℤ) ^ i ≤ 5 ^ (r - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have habs : 0 ≤ |(R_even_int_poly r).coeff i| := abs_nonneg _
    nlinarith

/-- Explicit upper bound on `V0 r` in terms of its constituent polynomial norms. -/
theorem V0_le_explicit (r : ℕ) :
    V0 r ≤ 2 * (r : ℤ) + 4 * polyLowerSum (Q_even_int_poly r) +
      4 * polyLowerSum (R_even_int_poly r) + remBoundConst r + 1 := by
  have hQ : 0 ≤ 4 * polyLowerSum (Q_even_int_poly r) := by
    have : 0 ≤ ∑ i ∈ Finset.range (Q_even_int_poly r).natDegree, |(Q_even_int_poly r).coeff i| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [polyLowerSum]
    linarith
  have hR : 0 ≤ 4 * polyLowerSum (R_even_int_poly r) := by
    have : 0 ≤ ∑ i ∈ Finset.range (R_even_int_poly r).natDegree, |(R_even_int_poly r).coeff i| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [polyLowerSum]
    linarith
  have hBR : 0 ≤ remBoundConst r := by
    dsimp only [remBoundConst]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (by positivity)
  have hr : (0 : ℤ) ≤ 2 * (r : ℤ) := by positivity
  dsimp only [V0]
  omega

/-- Simplified `V0 r` upper bound for `r ≥ 1` eliminating `4 * polyLowerSum (R_even_int_poly r)`
via `polyLowerSum_R_le_remBoundConst`. -/
theorem V0_le_simplified {r : ℕ} (hr : 1 ≤ r) :
    V0 r ≤ max (2 * (r : ℤ) + 1) (max (4 * polyLowerSum (Q_even_int_poly r) + 1) (remBoundConst r + 1)) := by
  have hR_le := polyLowerSum_R_le_remBoundConst hr
  have hR_nn : 0 ≤ polyLowerSum (R_even_int_poly r) := by
    dsimp only [polyLowerSum]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h4R_le_BR : 4 * polyLowerSum (R_even_int_poly r) + 1 ≤ remBoundConst r + 1 := by linarith
  dsimp only [V0]
  omega

/-! ## 2. Super-Quadratic Lower Bound Specialized to Even `k = 2 * r` -/

/-- For every `r ≥ 6` (`k = 2 * r ≥ 12`), any Erdős #686 solution `(m, n)` with `n + 2 * r ≤ m`
satisfies `(2 * r) ^ 2 * Nat.log 2 (2 * r) < 32 * n + 10 * (2 * r) ^ 2 + 24 * (2 * r)`. -/
theorem even_k_super_quadratic_lower_bound {r m n : ℕ} (hr : 6 ≤ r) (hmn : n + 2 * r ≤ m)
    (heq : (∏ i ∈ Finset.Icc 1 (2 * r), (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 (2 * r), (n + i))) :
    (2 * r) ^ 2 * Nat.log 2 (2 * r) < 32 * n + 10 * (2 * r) ^ 2 + 24 * (2 * r) :=
  super_quadratic_bound_master (by omega) hmn heq

/-- Expanded `r`-form of the super-quadratic lower bound for `r ≥ 6`. -/
theorem even_k_super_quadratic_lower_bound_r {r m n : ℕ} (hr : 6 ≤ r) (hmn : n + 2 * r ≤ m)
    (heq : (∏ i ∈ Finset.Icc 1 (2 * r), (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 (2 * r), (n + i))) :
    4 * r ^ 2 * Nat.log 2 (2 * r) < 32 * n + 40 * r ^ 2 + 48 * r := by
  have h := even_k_super_quadratic_lower_bound hr hmn heq
  have h1 : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  rw [h1] at h
  linarith

/-- Explicit logarithmic shift corollary: if `2 ^ (c - 1) ≤ r` (`c ≥ 4`), then
`4 * r ^ 2 * c < 32 * n + 40 * r ^ 2 + 48 * r`. -/
theorem even_k_lower_bound_of_pow_le {r m n c : ℕ} (hc : 4 ≤ c) (hr : 2 ^ (c - 1) ≤ r)
    (hmn : n + 2 * r ≤ m)
    (heq : (∏ i ∈ Finset.Icc 1 (2 * r), (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 (2 * r), (n + i))) :
    4 * r ^ 2 * c < 32 * n + 40 * r ^ 2 + 48 * r := by
  have h2c : 2 ^ c ≤ 2 * r := by
    have hpow : 2 ^ c = 2 * 2 ^ (c - 1) := by
      have : c = (c - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    omega
  have hr6 : 6 ≤ r := by
    have h8 : 2 ^ 3 ≤ 2 ^ (c - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hlog : c ≤ Nat.log 2 (2 * r) := Nat.le_log_of_pow_le (by decide) h2c
  have hlb := even_k_super_quadratic_lower_bound_r hr6 hmn heq
  have hmul : 4 * r ^ 2 * c ≤ 4 * r ^ 2 * Nat.log 2 (2 * r) :=
    Nat.mul_le_mul_left (4 * r ^ 2) hlog
  omega

/-- Combined two-sided sandwich on `n` for any solution `(m, n)` at `r ≥ 6`:
`n` is bounded below by the super-quadratic prime-counting bound and strictly below `N0 r`. -/
theorem even_k_solution_interval {r m n : ℕ} (hr : 6 ≤ r) (hmn : n + 2 * r ≤ m)
    (heq : (∏ i ∈ Finset.Icc 1 (2 * r), (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 (2 * r), (n + i))) :
    (2 * r) ^ 2 * Nat.log 2 (2 * r) < 32 * n + 10 * (2 * r) ^ 2 + 24 * (2 * r) ∧ n < N0 r :=
  ⟨even_k_super_quadratic_lower_bound hr hmn heq,
    (even_k_explicit_upper_bound (by omega : 1 ≤ r) m n hmn heq).1⟩

/-- Any solution `(m, n)` at `r ≥ 6` forces `N0 r` to exceed the super-quadratic crossing threshold. -/
theorem even_k_crossing_gap_ineq {r m n : ℕ} (hr : 6 ≤ r) (hmn : n + 2 * r ≤ m)
    (heq : (∏ i ∈ Finset.Icc 1 (2 * r), (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 (2 * r), (n + i))) :
    (2 * r) ^ 2 * Nat.log 2 (2 * r) < 32 * N0 r + 10 * (2 * r) ^ 2 + 24 * (2 * r) := by
  obtain ⟨hlb, hub⟩ := even_k_solution_interval hr hmn heq
  omega

/-! ## 3. Crossing Exclusion & Conditional Uniform Closure -/

/-- Single-`r` exclusion from `N0 r` crossing: if
`32 * N0 r + 10 * (2 * r) ^ 2 + 24 * (2 * r) ≤ (2 * r) ^ 2 * Nat.log 2 (2 * r)`,
then no solution `(m, n)` exists for `k = 2 * r`. -/
theorem even_k_excluded_of_V0_crossing {r : ℕ} (hr : 6 ≤ r)
    (hcross : 32 * N0 r + 10 * (2 * r) ^ 2 + 24 * (2 * r) ≤ (2 * r) ^ 2 * Nat.log 2 (2 * r)) :
    ∀ m n : ℕ, n + 2 * r ≤ m →
      (∏ i ∈ Finset.Icc 1 (2 * r), (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 (2 * r), (n + i)) := by
  intro m n hmn heq
  have hgap := even_k_crossing_gap_ineq hr hmn heq
  omega

/-- Integer-`V0` version of `even_k_excluded_of_V0_crossing`. -/
theorem even_k_excluded_of_V0_crossing_int {r : ℕ} (hr : 6 ≤ r)
    (hcross : 32 * V0 r + 10 * (2 * (r : ℤ)) ^ 2 + 24 * (2 * (r : ℤ)) ≤
      (2 * (r : ℤ)) ^ 2 * (Nat.log 2 (2 * r) : ℤ)) :
    ∀ m n : ℕ, n + 2 * r ≤ m →
      (∏ i ∈ Finset.Icc 1 (2 * r), (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 (2 * r), (n + i)) := by
  refine even_k_excluded_of_V0_crossing hr ?_
  have hcast := N0_cast r
  zify
  rw [hcast]
  exact hcross

/-- **Conditional Uniform Closure Theorem (`uniform_even_k_of_bound_crossing`)**:
If an effective upper bound `B : ℕ → ℕ` bounds all solutions (`n < B r`) for `r ≥ R₀` (`R₀ ≥ 6`)
and crosses the super-quadratic lower bound
`32 * B r + 10 * (2 * r) ^ 2 + 24 * (2 * r) ≤ (2 * r) ^ 2 * Nat.log 2 (2 * r)` for all `r ≥ R₀`,
then Erdős Problem #686 (`N = 25`) has NO solutions for any even `k = 2 * r` with `r ≥ R₀`. -/
theorem uniform_even_k_of_bound_crossing {R₀ : ℕ} (hR₀ : 6 ≤ R₀) (B : ℕ → ℕ)
    (hbound : ∀ r : ℕ, R₀ ≤ r → ∀ m n : ℕ, n + 2 * r ≤ m →
      (∏ i ∈ Finset.Icc 1 (2 * r), (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 (2 * r), (n + i)) →
      n < B r)
    (hcross : ∀ r : ℕ, R₀ ≤ r →
      32 * B r + 10 * (2 * r) ^ 2 + 24 * (2 * r) ≤ (2 * r) ^ 2 * Nat.log 2 (2 * r)) :
    ∀ r : ℕ, R₀ ≤ r → ∀ m n : ℕ, n + 2 * r ≤ m →
      (∏ i ∈ Finset.Icc 1 (2 * r), (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 (2 * r), (n + i)) := by
  intro r hr m n hmn heq
  have hlb := even_k_super_quadratic_lower_bound (le_trans hR₀ hr) hmn heq
  have hub := hbound r hr m n hmn heq
  have hc := hcross r hr
  omega

/-- Specialization of `uniform_even_k_of_bound_crossing` to the explicit threshold `N0 r`
from `even_k_finiteness.lean`. -/
theorem uniform_even_k_of_V0_crossing {R₀ : ℕ} (hR₀ : 6 ≤ R₀)
    (hcross : ∀ r : ℕ, R₀ ≤ r →
      32 * N0 r + 10 * (2 * r) ^ 2 + 24 * (2 * r) ≤ (2 * r) ^ 2 * Nat.log 2 (2 * r)) :
    ∀ r : ℕ, R₀ ≤ r → ∀ m n : ℕ, n + 2 * r ≤ m →
      (∏ i ∈ Finset.Icc 1 (2 * r), (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 (2 * r), (n + i)) :=
  uniform_even_k_of_bound_crossing hR₀ N0
    (fun r hr m n hmn heq =>
      (even_k_explicit_upper_bound (by omega : 1 ≤ r) m n hmn heq).1)
    hcross

/-- Quantitative quadratic-bound closure: any effective upper bound `B r ≤ C * r ^ 2`
automatically satisfies the super-quadratic crossing condition for all `r ≥ 2 ^ (10 + 8 * C)`,
uniformly excluding all even `k = 2 * r` above that threshold. -/
theorem uniform_even_k_of_quadratic_bound (C : ℕ) (B : ℕ → ℕ)
    (hbound : ∀ r : ℕ, 2 ^ (10 + 8 * C) ≤ r → ∀ m n : ℕ, n + 2 * r ≤ m →
      (∏ i ∈ Finset.Icc 1 (2 * r), (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 (2 * r), (n + i)) →
      n < B r)
    (hquad : ∀ r : ℕ, 2 ^ (10 + 8 * C) ≤ r → B r ≤ C * r ^ 2) :
    ∀ r : ℕ, 2 ^ (10 + 8 * C) ≤ r → ∀ m n : ℕ, n + 2 * r ≤ m →
      (∏ i ∈ Finset.Icc 1 (2 * r), (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 (2 * r), (n + i)) := by
  have hR₀ : 6 ≤ 2 ^ (10 + 8 * C) := by
    have h10 : 2 ^ 10 ≤ 2 ^ (10 + 8 * C) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine uniform_even_k_of_bound_crossing hR₀ B hbound ?_
  intro r hr
  have hB := hquad r hr
  have h2pow : 2 ^ (11 + 8 * C) ≤ 2 * r := by
    have : 2 ^ (11 + 8 * C) = 2 * 2 ^ (10 + 8 * C) := by
      rw [show 11 + 8 * C = (10 + 8 * C) + 1 by omega, pow_succ']
    omega
  have hlog : 11 + 8 * C ≤ Nat.log 2 (2 * r) := Nat.le_log_of_pow_le (by decide) h2pow
  have hr12 : 12 ≤ r := by
    have h10 : 2 ^ 10 ≤ 2 ^ (10 + 8 * C) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h48_le : 48 * r ≤ 4 * r ^ 2 := by nlinarith
  have hmul : (2 * r) ^ 2 * (11 + 8 * C) ≤ (2 * r) ^ 2 * Nat.log 2 (2 * r) :=
    Nat.mul_le_mul_left ((2 * r) ^ 2) hlog
  have hcalc : 32 * (C * r ^ 2) + 10 * (2 * r) ^ 2 + 24 * (2 * r) ≤ (2 * r) ^ 2 * (11 + 8 * C) := by
    nlinarith
  omega

/-! ## 4. Explicit Cubic Lower Bound on `V0 r` & Unconditional Non-Crossing Gap -/

private lemma xsq_sub_c_monic_int (c : ℤ) :
    (Polynomial.X ^ 2 - Polynomial.C c : Polynomial ℤ).Monic := by
  refine (Polynomial.monic_X_pow 2).sub_of_left ?_
  exact lt_of_le_of_lt Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; decide)

private lemma xsq_sub_c_natDegree_int (c : ℤ) :
    (Polynomial.X ^ 2 - Polynomial.C c : Polynomial ℤ).natDegree = 2 := by
  have hd : (Polynomial.C c : Polynomial ℤ).natDegree < (Polynomial.X ^ 2 : Polynomial ℤ).natDegree := by
    simp
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hd, Polynomial.natDegree_X_pow]

private lemma xsq_sub_c_odd_coeff_int (c : ℤ) {k : ℕ} (hk : Odd k) :
    (Polynomial.X ^ 2 - Polynomial.C c : Polynomial ℤ).coeff k = 0 := by
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  have hk2 : k ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) hk
  have hk0 : k ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd 0) hk
  simp [hk2, hk0]

private lemma P_even_int_poly_monic (r : ℕ) : (P_even_int_poly r).Monic := by
  dsimp [P_even_int_poly]
  exact Polynomial.monic_prod_of_monic _ _ fun _ _ => xsq_sub_c_monic_int _

private lemma P_even_int_poly_natDegree (r : ℕ) : (P_even_int_poly r).natDegree = 2 * r := by
  induction r with
  | zero => simp [P_even_int_poly]
  | succ r ih =>
    have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : r + 1 ∉ Finset.Icc 1 r := by simp
    have hstep : P_even_int_poly (r + 1) =
        (Polynomial.X ^ 2 - Polynomial.C ((2 * ((r + 1 : ℕ) : ℤ) - 1) ^ 2)) * P_even_int_poly r := by
      dsimp [P_even_int_poly]
      rw [hsplit, Finset.prod_insert hnot]
      push_cast
      rfl
    rw [hstep, Polynomial.natDegree_mul (xsq_sub_c_monic_int _).ne_zero (P_even_int_poly_monic r).ne_zero,
      xsq_sub_c_natDegree_int, ih]
    ring

private lemma P_even_int_poly_odd_coeff (r : ℕ) :
    ∀ {k : ℕ}, Odd k → (P_even_int_poly r).coeff k = 0 := by
  induction r with
  | zero =>
    intro k hk
    simp only [P_even_int_poly, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.prod_empty,
      Polynomial.coeff_one]
    have hk0 : k ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd 0) hk
    simp [hk0]
  | succ r ih =>
    have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : r + 1 ∉ Finset.Icc 1 r := by simp
    have hstep : P_even_int_poly (r + 1) =
        (Polynomial.X ^ 2 - Polynomial.C ((2 * ((r + 1 : ℕ) : ℤ) - 1) ^ 2)) * P_even_int_poly r := by
      dsimp [P_even_int_poly]
      rw [hsplit, Finset.prod_insert hnot]
      push_cast
      rfl
    intro k hk
    rw [hstep, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    rw [Finset.mem_antidiagonal] at hab
    have hpar : Odd ab.1 ∨ Odd ab.2 := by
      rcases Nat.even_or_odd ab.1 with hev1 | h1
      · rcases Nat.even_or_odd ab.2 with hev2 | h2
        · exact absurd hk (Nat.not_odd_iff_even.mpr (hab ▸ hev1.add hev2))
        · exact Or.inr h2
      · exact Or.inl h1
    rcases hpar with h1 | h2
    · rw [xsq_sub_c_odd_coeff_int _ h1, zero_mul]
    · rw [ih h2, mul_zero]

private lemma P_even_int_poly_sub_two_coeff : ∀ r : ℕ, 1 ≤ r →
    (P_even_int_poly r).coeff (2 * r - 2) = - ∑ j ∈ Finset.Icc 1 r, (2 * (j : ℤ) - 1) ^ 2
  | 0, hr => by omega
  | 1, _ => by
    simp only [P_even_int_poly, Finset.Icc_self, Finset.prod_singleton, Finset.sum_singleton]
    norm_num [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  | r + 2, _ => by
    have ih := P_even_int_poly_sub_two_coeff (r + 1) (by omega)
    have hsplit : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : r + 2 ∉ Finset.Icc 1 (r + 1) := by simp
    set c : ℤ := (2 * ((r + 2 : ℕ) : ℤ) - 1) ^ 2
    have hstep : P_even_int_poly (r + 2) =
        (Polynomial.X ^ 2 - Polynomial.C c) * P_even_int_poly (r + 1) := by
      dsimp [P_even_int_poly, c]
      rw [hsplit, Finset.prod_insert hnot]
      push_cast
      rfl
    rw [hstep, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hdeg_eq : 2 * (r + 2) - 2 = 2 * (r + 1) := by omega
    have hdeg_add : 2 * (r + 1) = (2 * (r + 1) - 2) + 2 := by omega
    have hX2 : (Polynomial.X ^ 2 * P_even_int_poly (r + 1)).coeff (2 * (r + 2) - 2) =
        (P_even_int_poly (r + 1)).coeff (2 * (r + 1) - 2) := by
      conv_lhs => rw [hdeg_eq, hdeg_add, Polynomial.coeff_X_pow_mul]
    have hlead : (P_even_int_poly (r + 1)).coeff (2 * (r + 2) - 2) = 1 := by
      rw [hdeg_eq, ← P_even_int_poly_natDegree (r + 1)]
      exact (P_even_int_poly_monic (r + 1)).leadingCoeff
    rw [hX2, hlead, mul_one, ih, hsplit, Finset.sum_insert hnot]
    dsimp only [c]
    ring

private lemma three_mul_sum_odd_sq (r : ℕ) :
    3 * ∑ j ∈ Finset.Icc 1 r, (2 * (j : ℤ) - 1) ^ 2 = (r : ℤ) * (4 * (r : ℤ) ^ 2 - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : r + 1 ∉ Finset.Icc 1 r := by simp
    rw [hsplit, Finset.sum_insert hnot, mul_add, ih]
    push_cast
    ring

private lemma Q_even_int_poly_coeff_pred_eq_zero {r : ℕ} (hr : 1 ≤ r) :
    (Q_even_int_poly r).coeff (r - 1) = 0 := by
  have hR_def : R_even_int_poly r =
      Polynomial.C ((S r) ^ 2) * P_even_int_poly r - (Q_even_int_poly r) ^ 2 := rfl
  have hR0 : (R_even_int_poly r).coeff (2 * r - 1) = 0 := by
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have hdeg := R_even_int_poly_natDegree_lt hr
    omega
  have hP0 : (P_even_int_poly r).coeff (2 * r - 1) = 0 :=
    P_even_int_poly_odd_coeff r ⟨r - 1, by omega⟩
  have hQsq0 : ((Q_even_int_poly r) ^ 2).coeff (2 * r - 1) = 0 := by
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff (2 * r - 1)) hR_def
    rw [hR0, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hP0, mul_zero, zero_sub] at hc
    linarith
  have hQsq_val : ((Q_even_int_poly r) ^ 2).coeff (2 * r - 1) =
      2 * S r * (Q_even_int_poly r).coeff (r - 1) := by
    rw [sq, Polynomial.coeff_mul]
    set T : Finset (ℕ × ℕ) := {(r, r - 1), (r - 1, r)}
    have hsub : T ⊆ Finset.antidiagonal (2 * r - 1) := by
      intro ab hab
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hab
      rw [Finset.mem_antidiagonal]
      rcases hab with rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub]
    · have hne : (r, r - 1) ≠ (r - 1, r) := by
        intro h
        have h1 := congrArg Prod.fst h
        omega
      rw [Finset.sum_pair hne]
      have hQr : (Q_even_int_poly r).coeff r = S r := by
        have h := Q_even_int_poly_leadingCoeff r
        rwa [Polynomial.leadingCoeff, Q_even_int_poly_natDegree] at h
      rw [hQr]
      ring
    · intro ab hab hnot
      rw [Finset.mem_antidiagonal] at hab
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases h1 : r < ab.1
      · have h0 : (Q_even_int_poly r).coeff ab.1 = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Q_even_int_poly_natDegree]; exact h1)
        rw [h0, zero_mul]
      · have h2 : r < ab.2 := by
          by_contra hle
          have : ab = (r, r - 1) ∨ ab = (r - 1, r) := by
            rcases ab with ⟨a, b⟩
            simp only [Prod.mk.injEq] at *
            omega
          rcases this with h | h
          · exact hnot.1 h
          · exact hnot.2 h
        have h0 : (Q_even_int_poly r).coeff ab.2 = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Q_even_int_poly_natDegree]; exact h2)
        rw [h0, mul_zero]
  rw [hQsq_val] at hQsq0
  have hS := S_pos r
  nlinarith

/-- Exact formula for the `(r - 2)`-th coefficient of `Q_even_int_poly r` for all `r ≥ 2`:
`6 * (Q_even_int_poly r).coeff (r - 2) = -(S r * r * (4 * r^2 - 1))`. -/
theorem Q_even_int_poly_coeff_sub_two {r : ℕ} (hr : 2 ≤ r) :
    6 * (Q_even_int_poly r).coeff (r - 2) = -(S r * (r : ℤ) * (4 * (r : ℤ) ^ 2 - 1)) := by
  have hR_def : R_even_int_poly r =
      Polynomial.C ((S r) ^ 2) * P_even_int_poly r - (Q_even_int_poly r) ^ 2 := rfl
  have hR0 : (R_even_int_poly r).coeff (2 * r - 2) = 0 := by
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have hdeg := R_even_int_poly_natDegree_lt (by omega : 1 ≤ r)
    omega
  have hQsq_eq : ((Q_even_int_poly r) ^ 2).coeff (2 * r - 2) =
      (S r) ^ 2 * (P_even_int_poly r).coeff (2 * r - 2) := by
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff (2 * r - 2)) hR_def
    rw [hR0, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hc
    linarith
  have hQsq_val : ((Q_even_int_poly r) ^ 2).coeff (2 * r - 2) =
      2 * S r * (Q_even_int_poly r).coeff (r - 2) := by
    rw [sq, Polynomial.coeff_mul]
    set T : Finset (ℕ × ℕ) := {(r, r - 2), (r - 2, r)}
    have hsub : T ⊆ Finset.antidiagonal (2 * r - 2) := by
      intro ab hab
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hab
      rw [Finset.mem_antidiagonal]
      rcases hab with rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub]
    · have hne : (r, r - 2) ≠ (r - 2, r) := by
        intro h
        have h1 := congrArg Prod.fst h
        omega
      rw [Finset.sum_pair hne]
      have hQr : (Q_even_int_poly r).coeff r = S r := by
        have h := Q_even_int_poly_leadingCoeff r
        rwa [Polynomial.leadingCoeff, Q_even_int_poly_natDegree] at h
      rw [hQr]
      ring
    · intro ab hab hnot
      rw [Finset.mem_antidiagonal] at hab
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases h1 : r < ab.1
      · have h0 : (Q_even_int_poly r).coeff ab.1 = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Q_even_int_poly_natDegree]; exact h1)
        rw [h0, zero_mul]
      · by_cases h2 : r < ab.2
        · have h0 : (Q_even_int_poly r).coeff ab.2 = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Q_even_int_poly_natDegree]; exact h2)
          rw [h0, mul_zero]
        · have ha : ab.1 = r - 1 := by
            rcases ab with ⟨a, b⟩
            simp only [Prod.mk.injEq] at *
            omega
          rw [ha, Q_even_int_poly_coeff_pred_eq_zero (by omega), zero_mul]
  have hP_coeff := P_even_int_poly_sub_two_coeff r (by omega)
  have hsum := three_mul_sum_odd_sq r
  have hmul : S r * (6 * (Q_even_int_poly r).coeff (r - 2)) =
      S r * (-(S r * (r : ℤ) * (4 * (r : ℤ) ^ 2 - 1))) := by
    calc S r * (6 * (Q_even_int_poly r).coeff (r - 2))
        = 3 * (2 * S r * (Q_even_int_poly r).coeff (r - 2)) := by ring
      _ = 3 * ((S r) ^ 2 * (P_even_int_poly r).coeff (2 * r - 2)) := by rw [← hQsq_val, hQsq_eq]
      _ = -((S r) ^ 2 * (3 * ∑ j ∈ Finset.Icc 1 r, (2 * (j : ℤ) - 1) ^ 2)) := by rw [hP_coeff]; ring
      _ = -((S r) ^ 2 * ((r : ℤ) * (4 * (r : ℤ) ^ 2 - 1))) := by rw [hsum]
      _ = S r * (-(S r * (r : ℤ) * (4 * (r : ℤ) ^ 2 - 1))) := by ring
  exact mul_left_cancel₀ (S_pos r).ne' hmul

/-- **Explicit Cubic Lower Bound on `V0 r`**:
For all `r ≥ 2`, `8 * r ^ 3 - 2 * r + 3 ≤ 3 * V0 r`, establishing `V0 r = Ω(r^3)`. -/
theorem V0_cubic_lower_bound {r : ℕ} (hr : 2 ≤ r) :
    8 * (r : ℤ) ^ 3 - 2 * (r : ℤ) + 3 ≤ 3 * V0 r := by
  have hcoeff := Q_even_int_poly_coeff_sub_two hr
  have hS1 : 1 ≤ S r := S_pos r
  have hr2 : (2 : ℤ) ≤ r := by exact_mod_cast hr
  have hpos_prod : 0 ≤ (r : ℤ) * (4 * (r : ℤ) ^ 2 - 1) := by nlinarith
  have hS_prod : (r : ℤ) * (4 * (r : ℤ) ^ 2 - 1) ≤ S r * (r : ℤ) * (4 * (r : ℤ) ^ 2 - 1) := by
    nlinarith
  have habs : (r : ℤ) * (4 * (r : ℤ) ^ 2 - 1) ≤ 6 * |(Q_even_int_poly r).coeff (r - 2)| := by
    have h6abs : 6 * |(Q_even_int_poly r).coeff (r - 2)| =
        |6 * (Q_even_int_poly r).coeff (r - 2)| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 6)]
    rw [h6abs, hcoeff, abs_neg, abs_of_nonneg (by nlinarith)]
    exact hS_prod
  have hmem : r - 2 ∈ Finset.range (Q_even_int_poly r).natDegree := by
    rw [Finset.mem_range, Q_even_int_poly_natDegree]
    omega
  have hle_sum : |(Q_even_int_poly r).coeff (r - 2)| ≤ polyLowerSum (Q_even_int_poly r) := by
    dsimp only [polyLowerSum]
    exact Finset.single_le_sum (f := fun i => |(Q_even_int_poly r).coeff i|) (fun _ _ => abs_nonneg _) hmem
  have hV0 := (V0_ge_components r).2.1
  linarith

/-- Natural-number form of the explicit cubic lower bound on `N0 r` (`r ≥ 2`). -/
theorem N0_cubic_lower_bound {r : ℕ} (hr : 2 ≤ r) :
    8 * r ^ 3 + 3 ≤ 3 * N0 r + 2 * r := by
  have hV := V0_cubic_lower_bound hr
  have hcast := N0_cast r
  zify
  rw [hcast]
  linarith

/-- **Explicit Asymptotic Gap Theorem**:
For every `r ≥ 1`, `(2 * r) ^ 2 * Nat.log 2 (2 * r) < 32 * N0 r`. -/
theorem even_k_V0_exceeds_super_quadratic {r : ℕ} (hr : 1 ≤ r) :
    (2 * r) ^ 2 * Nat.log 2 (2 * r) < 32 * N0 r := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have hN0 := N0_ge_two_mul_add_one 1
    have hlog : Nat.log 2 (2 * 1) = 1 := by decide
    rw [hlog]
    omega
  · have hlog_lt : Nat.log 2 (2 * r) < 2 * r :=
      Nat.log_lt_of_lt_pow (by omega) Nat.lt_two_pow_self
    have hN0 := N0_cubic_lower_bound (by omega : 2 ≤ r)
    have h1 : 3 * ((2 * r) ^ 2 * Nat.log 2 (2 * r)) < 24 * r ^ 3 := by
      have : (2 * r) ^ 2 * Nat.log 2 (2 * r) < (2 * r) ^ 2 * (2 * r) :=
        Nat.mul_lt_mul_of_pos_left hlog_lt (by positivity)
      nlinarith
    have h2 : 24 * r ^ 3 < 3 * (32 * N0 r) := by
      nlinarith
    omega

/-- **Unconditional Non-Crossing Gap**:
The current finiteness threshold `N0 r` from `even_k_finiteness.lean` never satisfies
the crossing hypothesis of `even_k_excluded_of_V0_crossing` for any `r ≥ 1`.
Closing all sufficiently large even `k` via `uniform_even_k_of_bound_crossing` therefore
requires an improved upper bound `B r = o(r^2 * log r)` (for instance, `B r ≤ C * r^2`
as in `uniform_even_k_of_quadratic_bound`). -/
theorem even_k_V0_gap_non_crossing {r : ℕ} (hr : 1 ≤ r) :
    ¬ (32 * N0 r + 10 * (2 * r) ^ 2 + 24 * (2 * r) ≤ (2 * r) ^ 2 * Nat.log 2 (2 * r)) := by
  have h := even_k_V0_exceeds_super_quadratic hr
  omega

end Contribution.Erdos686EvenKAsymptoticGapTwentyFive

#print axioms Contribution.Erdos686EvenKAsymptoticGapTwentyFive.V0_cubic_lower_bound
#print axioms Contribution.Erdos686EvenKAsymptoticGapTwentyFive.even_k_V0_exceeds_super_quadratic
#print axioms Contribution.Erdos686EvenKAsymptoticGapTwentyFive.even_k_V0_gap_non_crossing
#print axioms Contribution.Erdos686EvenKAsymptoticGapTwentyFive.even_k_crossing_gap_ineq
#print axioms Contribution.Erdos686EvenKAsymptoticGapTwentyFive.uniform_even_k_of_bound_crossing
#print axioms Contribution.Erdos686EvenKAsymptoticGapTwentyFive.uniform_even_k_of_V0_crossing
#print axioms Contribution.Erdos686EvenKAsymptoticGapTwentyFive.uniform_even_k_of_quadratic_bound
