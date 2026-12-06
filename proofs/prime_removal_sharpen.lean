import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Primorial
import proofs.super_quadratic_bound
import proofs.even_k_finiteness
import proofs.even_k_asymptotic_gap

/-!
# Sharpened Prime-Removal & Super-Quadratic Lower Bounds (Erdős #686, N = 25)

Sharpens the universal lower bounds on `n` as a function of `k` from
`proofs/general_bounds.lean`, `proofs/prime_removal.lean`, and
`proofs/super_quadratic_bound.lean`, and connects them to
`Contribution.Erdos686EvenKAsymptoticGapTwentyFive.even_k_solution_interval`:

1. **5-Adic & Mod-6 Prime-Counting Lemmas:**
   - `five_mem_primeFactors_prod`: `5 ∈ (∏_{i=1}^k (m + i)).primeFactors` for every solution.
   - `five_sq_dvd_unique_factor_of_k_le_four`: for `1 ≤ k ≤ 4`, `25` divides a unique `m + i`.
   - `card_primes_Icc_le_div_three_add_two`: elementary mod-6 sieve bound
     `π(N) ≤ N / 3 + 2` for all `N : ℕ`.
2. **Sharpened Linear Gap & Quadratic Lower Bounds:**
   - `twentyfive_mul_two_pow_le_add_seven_pow`: 6-term binomial proof that
     `25 * (2 * k)^k ≤ (2 * k + 7)^k` for all `k ≥ 32`.
   - `gap_upper_bound_seven_halves`: `2 * k * (m - n) < 7 * (n + k)` for all `k ≥ 32`
     (sharpening `k * (m - n) < 4 * (n + k)` from `super_quadratic_bound.lean`).
   - `quadratic_lower_bound_sharp_k_ge_11`: `k^2 < 4 * (n + k)` (`k ≥ 11`).
   - `quadratic_lower_bound_sharp_k_ge_32`: `2 * k^2 < 7 * (n + k)` and `k^2 < 4 * n` (`k ≥ 32`,
     sharpening `k^2 < 14 * n` from `general_bounds.lean` by a factor of `3.5`).
3. **Sharpened Super-Quadratic Master Bound (`k ≥ 64`):**
   - Splitting `P` at `k / 16` with `π(k / 16) ≤ k / 48 + 2` and `2 * k * (m - n) < 7 * (n + k)`
     yields `23 * k^2 * Nat.log 2 k < 336 * n + 197 * k^2 + 240 * k`, cutting the leading
     coefficient on `n` from `32` down to `336 / 23 ≈ 14.61` (>2.19× sharper), with corollaries:
     - `k ≥ 4096`: `k^2 * Nat.log 2 k < 52 * n` (vs `384 * n`),
     - `k ≥ 8192`: `k^2 * Nat.log 2 k < 43 * n` (vs `192 * n`),
     - `k ≥ 2^21`: `k^2 * Nat.log 2 k < 25 * n` (vs `64 * n`).
4. **Connection to `even_k_solution_interval` & Sharpened Uniform Closure:**
   - `even_k_solution_interval_sharp`: tightens `even_k_solution_interval` for all `r ≥ 32`.
   - `uniform_even_k_of_bound_crossing_sharp` and `uniform_even_k_of_quadratic_bound_sharp`:
     reduces the quadratic-bound closure threshold from `2^(10 + 8 * C)` to `2^(8 + 4 * C)`.
-/

namespace Contribution.Erdos686PrimeRemovalSharpenTwentyFive

open Contribution.Erdos686SuperQuadraticBoundTwentyFive
open Contribution.Erdos686EvenKFinitenessTwentyFive
open Contribution.Erdos686EvenKAsymptoticGapTwentyFive

/-! ## 1. 5-Adic Structure & Elementary Mod-6 Prime-Counting Bound -/

/-- For every solution `∏_{i=1}^k (m + i) = 25 * ∏_{i=1}^k (n + i)`, `5` is always a prime
factor of `∏_{i=1}^k (m + i)`. -/
theorem five_mem_primeFactors_prod {k m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 k, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 k, (n + i))) :
    5 ∈ (∏ i ∈ Finset.Icc 1 k, (m + i)).primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨by decide, ?_, (prod_Icc_pos k m).ne'⟩
  rw [heq]
  exact dvd_mul_of_dvd_left (by decide : 5 ∣ 25) _

/-- 5-adic block exclusion for `1 ≤ k ≤ 4`: since `5 > k`, at most one factor `m + i` is
divisible by `5`, so `25` must divide a unique `m + i` in the block. -/
theorem five_sq_dvd_unique_factor_of_k_le_four {k m n : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (heq : (∏ i ∈ Finset.Icc 1 k, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 k, (n + i))) :
    ∃! i, i ∈ Finset.Icc 1 k ∧ 25 ∣ m + i := by
  have h5_prime : Nat.Prime 5 := by decide
  have h25_dvd : 25 ∣ ∏ i ∈ Finset.Icc 1 k, (m + i) := ⟨∏ i ∈ Finset.Icc 1 k, (n + i), heq⟩
  have h5_dvd : 5 ∣ ∏ i ∈ Finset.Icc 1 k, (m + i) := dvd_trans (by decide : 5 ∣ 25) h25_dvd
  obtain ⟨i₀, hi₀, h5i₀⟩ := (h5_prime.prime.dvd_finsetProd_iff _).mp h5_dvd
  have huniq : ∀ j ∈ Finset.Icc 1 k, 5 ∣ m + j → j = i₀ := by
    intro j hj h5j
    have hi₀' := Finset.mem_Icc.mp hi₀
    have hj' := Finset.mem_Icc.mp hj
    rcases le_total j i₀ with hle | hle
    · have hd : 5 ∣ (m + i₀) - (m + j) := Nat.dvd_sub h5i₀ h5j
      have hsub : (m + i₀) - (m + j) = i₀ - j := by omega
      rw [hsub] at hd
      rcases eq_or_lt_of_le (Nat.zero_le (i₀ - j)) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hd; omega
    · have hd : 5 ∣ (m + j) - (m + i₀) := Nat.dvd_sub h5j h5i₀
      have hsub : (m + j) - (m + i₀) = j - i₀ := by omega
      rw [hsub] at hd
      rcases eq_or_lt_of_le (Nat.zero_le (j - i₀)) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hd; omega
  have hcop : Nat.Coprime 25 (∏ j ∈ (Finset.Icc 1 k).erase i₀, (m + j)) := by
    have h5cop : Nat.Coprime 5 (∏ j ∈ (Finset.Icc 1 k).erase i₀, (m + j)) := by
      rw [h5_prime.coprime_iff_not_dvd]
      intro hd
      obtain ⟨j, hj, h5j⟩ := (h5_prime.prime.dvd_finsetProd_iff _).mp hd
      have hj_er := Finset.mem_erase.mp hj
      exact hj_er.1 (huniq j hj_er.2 h5j)
    have h25 : (25 : ℕ) = 5 ^ 2 := by norm_num
    rw [h25]
    exact h5cop.pow_left 2
  have hsplit : ∏ j ∈ Finset.Icc 1 k, (m + j) =
      (m + i₀) * ∏ j ∈ (Finset.Icc 1 k).erase i₀, (m + j) :=
    (Finset.mul_prod_erase (Finset.Icc 1 k) (fun j => m + j) hi₀).symm
  rw [hsplit] at h25_dvd
  have h25i₀ : 25 ∣ m + i₀ := hcop.dvd_of_dvd_mul_right h25_dvd
  refine ⟨i₀, ⟨hi₀, h25i₀⟩, ?_⟩
  rintro j ⟨hj, h25j⟩
  exact huniq j hj (dvd_trans (by decide : 5 ∣ 25) h25j)

/-- Every prime `p ≥ 5` satisfies `p % 6 = 1 ∨ p % 6 = 5`. -/
theorem prime_mod_six_of_ge_five {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ (2 ∣ p) := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp h
    omega
  have h3 : ¬ (3 ∣ p) := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
    omega
  omega

/-- Among any 6 consecutive integers starting at `M + 1 ≥ 4`, at most 2 are prime. -/
private lemma card_primes_block_six_le_two {M : ℕ} (hM : 3 ≤ M) :
    ((Finset.Icc (M + 1) (M + 6)).filter Nat.Prime).card ≤ 2 := by
  have hinj : Set.InjOn (fun p : ℕ => decide (p % 6 = 1))
      ((Finset.Icc (M + 1) (M + 6)).filter Nat.Prime : Set ℕ) := by
    intro p hp q hq heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hp hq
    have hp5 : 5 ≤ p := by
      have hp4 : p ≠ 4 := by intro h4; subst h4; exact (by decide : ¬ Nat.Prime 4) hp.2
      omega
    have hq5 : 5 ≤ q := by
      have hq4 : q ≠ 4 := by intro h4; subst h4; exact (by decide : ¬ Nat.Prime 4) hq.2
      omega
    have hpm := prime_mod_six_of_ge_five hp.2 hp5
    have hqm := prime_mod_six_of_ge_five hq.2 hq5
    dsimp only at heq
    by_cases hp1 : p % 6 = 1
    · have hq1 : q % 6 = 1 := by
        have : decide (q % 6 = 1) = true := by rw [← heq]; simp [hp1]
        exact of_decide_eq_true this
      omega
    · have hq1 : q % 6 ≠ 1 := by
        intro h
        have : decide (p % 6 = 1) = true := by rw [heq]; simp [h]
        exact hp1 (of_decide_eq_true this)
      omega
  have hmaps : Set.MapsTo (fun p : ℕ => decide (p % 6 = 1))
      ((Finset.Icc (M + 1) (M + 6)).filter Nat.Prime : Set ℕ)
      ((Finset.univ : Finset Bool) : Set Bool) := by
    intro _ _
    exact Finset.mem_coe.mpr (Finset.mem_univ _)
  calc ((Finset.Icc (M + 1) (M + 6)).filter Nat.Prime).card
      ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = 2 := by decide

/-- Elementary mod-6 prime-counting bound: `π(N) ≤ N / 3 + 2` for all `N : ℕ`. -/
theorem card_primes_Icc_le_div_three_add_two :
    ∀ N : ℕ, ((Finset.Icc 1 N).filter Nat.Prime).card ≤ N / 3 + 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hlt : N < 9
    · interval_cases N <;> decide
    · set M := N - 6
      have hM3 : 3 ≤ M := by omega
      have hMN : M + 6 = N := by omega
      have hunion : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (M + 6) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint ((Finset.Icc 1 M).filter Nat.Prime)
          ((Finset.Icc (M + 1) (M + 6)).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
        omega
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
      have h1 := ih M (by omega)
      have h2 := card_primes_block_six_le_two hM3
      omega

/-! ## 2. Sharpened Linear Gap & Quadratic Lower Bounds (`k ≥ 32`) -/

/-- Six-term binomial lower bound: `25 * (2 * k) ^ k ≤ (2 * k + 7) ^ k` for all `k ≥ 32`. -/
theorem twentyfive_mul_two_pow_le_add_seven_pow {k : ℕ} (hk : 32 ≤ k) :
    25 * (2 * k) ^ k ≤ (2 * k + 7) ^ k := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, k = b + 32 := ⟨k - 32, by omega⟩
  set a := b + 27
  set t := 2 * (b + 32)
  change 25 * t ^ (a + 5) ≤ (t + 7) ^ (a + 5)
  have hbinom : (t + 7) ^ (a + 5) =
      ∑ j ∈ Finset.range (a + 6), t ^ (a + 5 - j) * 7 ^ j * (a + 5).choose j := by
    rw [add_comm t 7, add_pow 7 t (a + 5)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.cast_id]
    ring
  have hsub : Finset.Icc 0 5 ⊆ Finset.range (a + 6) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  have hsum_ge : ∑ j ∈ Finset.Icc 0 5, t ^ (a + 5 - j) * 7 ^ j * (a + 5).choose j ≤
      (t + 7) ^ (a + 5) := by
    rw [hbinom]
    exact Finset.sum_le_sum_of_subset hsub
  have hk_sum : ∑ j ∈ Finset.Icc 0 5, t ^ (a + 5 - j) * 7 ^ j * (a + 5).choose j =
      t ^ (a + 5) * 1 * (a + 5).choose 0 +
      t ^ (a + 4) * 7 * (a + 5).choose 1 +
      t ^ (a + 3) * 49 * (a + 5).choose 2 +
      t ^ (a + 2) * 343 * (a + 5).choose 3 +
      t ^ (a + 1) * 2401 * (a + 5).choose 4 +
      t ^ a * 16807 * (a + 5).choose 5 := by
    let f : ℕ → ℕ := fun j => t ^ (a + 5 - j) * 7 ^ j * (a + 5).choose j
    change ∑ j ∈ Finset.Icc 0 5, f j = _
    rw [Finset.sum_Icc_succ_top (by decide : 0 ≤ 5),
        Finset.sum_Icc_succ_top (by decide : 0 ≤ 4),
        Finset.sum_Icc_succ_top (by decide : 0 ≤ 3),
        Finset.sum_Icc_succ_top (by decide : 0 ≤ 2),
        Finset.sum_Icc_succ_top (by decide : 0 ≤ 1),
        Finset.Icc_self, Finset.sum_singleton]
    dsimp [f]
    norm_num [show a + 5 - 5 = a by omega, show a + 5 - 4 = a + 1 by omega,
      show a + 5 - 3 = a + 2 by omega, show a + 5 - 2 = a + 3 by omega,
      show a + 5 - 1 = a + 4 by omega, show a + 5 - 0 = a + 5 by omega]
  have hd5 : 120 * (a + 5).choose 5 =
      (a + 5) * (a + 4) * (a + 3) * (a + 2) * (a + 1) := by
    have h := (Nat.descFactorial_eq_factorial_mul_choose (a + 5) 5).symm
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
      Nat.factorial_zero] at h
    rw [show a + 5 - 4 = a + 1 by omega, show a + 5 - 3 = a + 2 by omega,
      show a + 5 - 2 = a + 3 by omega, show a + 5 - 1 = a + 4 by omega] at h
    norm_num at h
    linarith
  have hd4 : 24 * (a + 5).choose 4 = (a + 5) * (a + 4) * (a + 3) * (a + 2) := by
    have h := (Nat.descFactorial_eq_factorial_mul_choose (a + 5) 4).symm
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
      Nat.factorial_zero] at h
    rw [show a + 5 - 3 = a + 2 by omega, show a + 5 - 2 = a + 3 by omega,
      show a + 5 - 1 = a + 4 by omega] at h
    norm_num at h
    linarith
  have hd3 : 6 * (a + 5).choose 3 = (a + 5) * (a + 4) * (a + 3) := by
    have h := (Nat.descFactorial_eq_factorial_mul_choose (a + 5) 3).symm
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
      Nat.factorial_zero] at h
    rw [show a + 5 - 2 = a + 3 by omega, show a + 5 - 1 = a + 4 by omega] at h
    norm_num at h
    linarith
  have hd2 : 2 * (a + 5).choose 2 = (a + 5) * (a + 4) := by
    have h := (Nat.descFactorial_eq_factorial_mul_choose (a + 5) 2).symm
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
      Nat.factorial_zero] at h
    rw [show a + 5 - 1 = a + 4 by omega] at h
    norm_num at h
    linarith
  have hd1 : (a + 5).choose 1 = a + 5 := Nat.choose_one_right (a + 5)
  have hd0 : (a + 5).choose 0 = 1 := Nat.choose_zero_right (a + 5)
  have hp0 : 120 * (t ^ (a + 5) * 1 * (a + 5).choose 0) = t ^ a * (3840 * (b + 32) ^ 5) := by
    rw [hd0, pow_add]; dsimp [t]; ring
  have hp1 : 120 * (t ^ (a + 4) * 7 * (a + 5).choose 1) = t ^ a * (13440 * (b + 32) ^ 5) := by
    rw [hd1, pow_add]; dsimp [t, a]; ring
  have hp2 : 120 * (t ^ (a + 3) * 49 * (a + 5).choose 2) =
      t ^ a * (23520 * (b + 32) ^ 4 * (b + 31)) := by
    have hm : 120 * (t ^ (a + 3) * 49 * (a + 5).choose 2) =
        t ^ a * (23520 * (b + 32) ^ 3 * (2 * (a + 5).choose 2)) := by
      rw [pow_add]; dsimp [t]; ring
    rw [hm, hd2]; dsimp [a]; ring
  have hp3 : 120 * (t ^ (a + 2) * 343 * (a + 5).choose 3) =
      t ^ a * (27440 * (b + 32) ^ 3 * (b + 31) * (b + 30)) := by
    have hm : 120 * (t ^ (a + 2) * 343 * (a + 5).choose 3) =
        t ^ a * (27440 * (b + 32) ^ 2 * (6 * (a + 5).choose 3)) := by
      rw [pow_add]; dsimp [t]; ring
    rw [hm, hd3]; dsimp [a]; ring
  have hp4 : 120 * (t ^ (a + 1) * 2401 * (a + 5).choose 4) =
      t ^ a * (24010 * (b + 32) ^ 2 * (b + 31) * (b + 30) * (b + 29)) := by
    have hm : 120 * (t ^ (a + 1) * 2401 * (a + 5).choose 4) =
        t ^ a * (24010 * (b + 32) * (24 * (a + 5).choose 4)) := by
      rw [pow_add]; dsimp [t]; ring
    rw [hm, hd4]; dsimp [a]; ring
  have hp5 : 120 * (t ^ a * 16807 * (a + 5).choose 5) =
      t ^ a * (16807 * (b + 32) * (b + 31) * (b + 30) * (b + 29) * (b + 28)) := by
    have hm : 120 * (t ^ a * 16807 * (a + 5).choose 5) =
        t ^ a * (16807 * (120 * (a + 5).choose 5)) := by ring
    rw [hm, hd5]; dsimp [a]; ring
  have hmul120 : 120 * (25 * t ^ (a + 5)) ≤
      120 * (∑ j ∈ Finset.Icc 0 5, t ^ (a + 5 - j) * 7 ^ j * (a + 5).choose j) := by
    rw [hk_sum]
    have hsplit : 120 * (t ^ (a + 5) * 1 * (a + 5).choose 0 + t ^ (a + 4) * 7 * (a + 5).choose 1 +
          t ^ (a + 3) * 49 * (a + 5).choose 2 + t ^ (a + 2) * 343 * (a + 5).choose 3 +
          t ^ (a + 1) * 2401 * (a + 5).choose 4 + t ^ a * 16807 * (a + 5).choose 5) =
        t ^ a * (96000 * (b + 32) ^ 5 +
          (28580056320 + 16396547368 * b + 1796620230 * b ^ 2 +
            81110755 * b ^ 3 + 1671150 * b ^ 4 + 13057 * b ^ 5)) := by
      rw [show 120 * (_ + _ + _ + _ + _ + _) =
        120 * (t ^ (a + 5) * 1 * (a + 5).choose 0) + 120 * (t ^ (a + 4) * 7 * (a + 5).choose 1) +
        120 * (t ^ (a + 3) * 49 * (a + 5).choose 2) + 120 * (t ^ (a + 2) * 343 * (a + 5).choose 3) +
        120 * (t ^ (a + 1) * 2401 * (a + 5).choose 4) + 120 * (t ^ a * 16807 * (a + 5).choose 5) by ring]
      rw [hp0, hp1, hp2, hp3, hp4, hp5]
      ring
    rw [hsplit]
    have hlhs : 120 * (25 * t ^ (a + 5)) = t ^ a * (96000 * (b + 32) ^ 5) := by
      rw [pow_add]; dsimp [t]; ring
    rw [hlhs]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hle_all : 120 * (25 * t ^ (a + 5)) ≤ 120 * (t + 7) ^ (a + 5) :=
    le_trans hmul120 (Nat.mul_le_mul_left 120 hsum_ge)
  exact Nat.le_of_mul_le_mul_left hle_all (by decide : 0 < 120)

/-- Sharpened linear gap bound: `2 * k * (m - n) < 7 * (n + k)` for all `k ≥ 32`. -/
theorem gap_upper_bound_seven_halves {k m n : ℕ} (hk : 32 ≤ k) (hmn : n + k ≤ m)
    (heq : (∏ i ∈ Finset.Icc 1 k, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 k, (n + i))) :
    2 * k * (m - n) < 7 * (n + k) := by
  have hup := ratio_upper_pow_nat (by omega) (by omega) heq
  by_contra hle
  have hgap : 7 * (n + k) ≤ 2 * k * (m - n) := by omega
  have hmul : (2 * k + 7) * (n + k) ≤ (2 * k) * (m + k) := by
    calc (2 * k + 7) * (n + k) = 2 * k * (n + k) + 7 * (n + k) := by ring
      _ ≤ 2 * k * (n + k) + 2 * k * (m - n) := Nat.add_le_add_left hgap _
      _ = 2 * k * ((n + k) + (m - n)) := by ring
      _ = (2 * k) * (m + k) := by rw [show (n + k) + (m - n) = m + k by omega]
  have hpow : (2 * k + 7) ^ k * (n + k) ^ k < (25 * (2 * k) ^ k) * (n + k) ^ k := by
    calc (2 * k + 7) ^ k * (n + k) ^ k = ((2 * k + 7) * (n + k)) ^ k := by rw [← mul_pow]
      _ ≤ ((2 * k) * (m + k)) ^ k := Nat.pow_le_pow_left hmul k
      _ = (2 * k) ^ k * (m + k) ^ k := mul_pow (2 * k) (m + k) k
      _ < (2 * k) ^ k * (25 * (n + k) ^ k) :=
          Nat.mul_lt_mul_of_pos_left hup (pow_pos (by omega) k)
      _ = (25 * (2 * k) ^ k) * (n + k) ^ k := by ring
  have hlt : (2 * k + 7) ^ k < 25 * (2 * k) ^ k := Nat.lt_of_mul_lt_mul_right hpow
  have hge := twentyfive_mul_two_pow_le_add_seven_pow hk
  omega

/-- Sharpened quadratic lower bound for `k ≥ 11`: `k ^ 2 < 4 * (n + k)`. -/
theorem quadratic_lower_bound_sharp_k_ge_11 {k m n : ℕ} (hk : 11 ≤ k) (hmn : n + k ≤ m)
    (heq : (∏ i ∈ Finset.Icc 1 k, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 k, (n + i))) :
    k ^ 2 < 4 * (n + k) := by
  have hgap := gap_upper_bound_sharp hk hmn heq
  have hk_le : k ^ 2 ≤ k * (m - n) := by
    rw [sq]; exact Nat.mul_le_mul_left k (by omega)
  exact lt_of_le_of_lt hk_le hgap

/-- Sharpened quadratic lower bound for `k ≥ 32`: `2 * k ^ 2 < 7 * (n + k)` and `k ^ 2 < 4 * n`. -/
theorem quadratic_lower_bound_sharp_k_ge_32 {k m n : ℕ} (hk : 32 ≤ k) (hmn : n + k ≤ m)
    (heq : (∏ i ∈ Finset.Icc 1 k, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 k, (n + i))) :
    2 * k ^ 2 < 7 * (n + k) ∧ k ^ 2 < 4 * n := by
  have hgap := gap_upper_bound_seven_halves hk hmn heq
  have hk_le : 2 * k ^ 2 ≤ 2 * k * (m - n) := by
    have : k * k ≤ k * (m - n) := Nat.mul_le_mul_left k (by omega)
    nlinarith
  have h1 : 2 * k ^ 2 < 7 * (n + k) := lt_of_le_of_lt hk_le hgap
  have h2 : k ^ 2 < 4 * n := by nlinarith
  exact ⟨h1, h2⟩

/-! ## 3. Sharpened Super-Quadratic Master Bound (`k ≥ 64`) -/

private lemma eight_mul_le_two_pow : ∀ L : ℕ, 6 ≤ L → 8 * L ≤ 2 ^ L
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, h => by omega
  | 6, _ => by norm_num
  | L + 7, _ => by
    have ih := eight_mul_le_two_pow (L + 6) (by omega)
    have hpow : 2 ^ (L + 7) = 2 * 2 ^ (L + 6) := by rw [pow_succ']
    have h64 : 64 ≤ 2 ^ (L + 6) := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ (L + 6) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

private lemma eight_mul_log_le_self {k : ℕ} (hk : 64 ≤ k) : 8 * Nat.log 2 k ≤ k := by
  have hL6 : 6 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  exact le_trans (eight_mul_le_two_pow (Nat.log 2 k) hL6) (Nat.pow_log_le_self 2 (by omega))

private lemma prime_dvd_le_X_sharp {k m n p : ℕ} (hk : 11 ≤ k) (hmn : n + k ≤ m)
    (heq : (∏ i ∈ Finset.Icc 1 k, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 k, (n + i)))
    (hp_mem : p ∈ (∏ i ∈ Finset.Icc 1 k, (m + i)).primeFactors) :
    p ≤ (m - n) + k - 1 := by
  have hp := Nat.prime_of_mem_primeFactors hp_mem
  have hdvd := Nat.dvd_of_mem_primeFactors hp_mem
  by_cases hp5 : p = 5
  · subst hp5; omega
  · exact prime_upper_bound hp hp5 hmn heq hdvd

/-- **Sharpened Super-Quadratic Master Bound (`k ≥ 64`)**:
For every `k ≥ 64` and `m ≥ n + k` solving `∏_{i=1}^k (m + i) = 25 * ∏_{i=1}^k (n + i)`:
`23 * k ^ 2 * Nat.log 2 k < 336 * n + 197 * k ^ 2 + 240 * k`.
This cuts the leading coefficient on `n` from `32` in `super_quadratic_bound_master`
down to `336 / 23 ≈ 14.61` (>2.19× sharper). -/
theorem super_quadratic_bound_sharpened {k m n : ℕ} (hk : 64 ≤ k) (hmn : n + k ≤ m)
    (heq : (∏ i ∈ Finset.Icc 1 k, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 k, (n + i))) :
    23 * k ^ 2 * Nat.log 2 k < 336 * n + 197 * k ^ 2 + 240 * k := by
  set P := (∏ i ∈ Finset.Icc 1 k, (m + i)).primeFactors
  set X := (m - n) + k - 1
  set P_small := P.filter (· ≤ k / 16)
  set P_large := P.filter (fun p => k / 16 < p)
  have hkP : k < 2 * P.card := prime_count_gt_half_k (by omega) hmn heq
  have hsmall_sub : P_small ⊆ (Finset.Icc 1 (k / 16)).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    have hpr := Nat.prime_of_mem_primeFactors hp.1
    exact ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hp.2⟩, hpr⟩
  have hsmall_le : P_small.card ≤ (k / 16) / 3 + 2 :=
    le_trans (Finset.card_le_card hsmall_sub) (card_primes_Icc_le_div_three_add_two (k / 16))
  have hcard_split : P_small.card + P_large.card = P.card := by
    have hunion : P_small ∪ P_large = P := by
      ext p
      simp only [P_small, P_large, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hp
        by_cases hle : p ≤ k / 16
        · exact Or.inl ⟨hp, hle⟩
        · exact Or.inr ⟨hp, by omega⟩
    have hdisj : Disjoint P_small P_large := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [P_small, P_large, Finset.mem_filter] at hp1 hp2
      omega
    rw [← hunion]
    exact (Finset.card_union_of_disjoint hdisj).symm
  have hPlarge_lb : 23 * k ≤ 48 * P_large.card + 72 := by omega
  have hlog_pow : 2 ^ Nat.log 2 (k / 16) ≤ k / 16 := Nat.pow_log_le_self 2 (by omega)
  have hlarge_sub : P_large ⊆ Nat.primesLE X := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact Nat.mem_primesLE.mpr
      ⟨prime_dvd_le_X_sharp (by omega) hmn heq hp.1, Nat.prime_of_mem_primeFactors hp.1⟩
  have hprod_lb : 2 ^ (Nat.log 2 (k / 16) * P_large.card) ≤ ∏ p ∈ P_large, p := by
    calc 2 ^ (Nat.log 2 (k / 16) * P_large.card)
        = (2 ^ Nat.log 2 (k / 16)) ^ P_large.card := by rw [pow_mul]
      _ = ∏ _p ∈ P_large, 2 ^ Nat.log 2 (k / 16) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ P_large, p := by
          refine Finset.prod_le_prod' fun p hp => ?_
          rw [Finset.mem_filter] at hp
          omega
  have hprod_ub : ∏ p ∈ P_large, p ≤ 2 ^ (2 * X) := by
    calc ∏ p ∈ P_large, p
        ≤ ∏ p ∈ Nat.primesLE X, p :=
          Finset.prod_le_prod_of_subset_of_one_le' hlarge_sub
            fun p hp _ => (Nat.prime_of_mem_primesLE hp).one_le
      _ = primorial X := (primorial_eq_prod_primesLE X).symm
      _ ≤ 4 ^ X := primorial_le_four_pow X
      _ = (2 ^ 2) ^ X := by norm_num
      _ = 2 ^ (2 * X) := by rw [← pow_mul]
  have hexp_le : Nat.log 2 (k / 16) * P_large.card ≤ 2 * X :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (le_trans hprod_lb hprod_ub)
  have hk_log_div : 23 * k * Nat.log 2 (k / 16) ≤ 96 * X + 72 * Nat.log 2 (k / 16) := by
    calc 23 * k * Nat.log 2 (k / 16)
        ≤ (48 * P_large.card + 72) * Nat.log 2 (k / 16) := Nat.mul_le_mul_right _ hPlarge_lb
      _ = 48 * (Nat.log 2 (k / 16) * P_large.card) + 72 * Nat.log 2 (k / 16) := by ring
      _ ≤ 48 * (2 * X) + 72 * Nat.log 2 (k / 16) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 48 hexp_le) _
      _ = 96 * X + 72 * Nat.log 2 (k / 16) := by ring
  have hlog4_ge : 4 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hlog_shift : Nat.log 2 (k / 16) + 4 = Nat.log 2 k := by
    have hdiv := Nat.log_div_base_pow 2 k 4
    norm_num at hdiv
    rw [hdiv]
    omega
  have hk_log : 23 * k * Nat.log 2 k ≤ 96 * X + 92 * k + 72 * Nat.log 2 k := by
    have hle1 : Nat.log 2 (k / 16) ≤ Nat.log 2 k := by omega
    calc 23 * k * Nat.log 2 k
        = 23 * k * (Nat.log 2 (k / 16) + 4) := by rw [hlog_shift]
      _ = 23 * k * Nat.log 2 (k / 16) + 92 * k := by ring
      _ ≤ (96 * X + 72 * Nat.log 2 (k / 16)) + 92 * k := Nat.add_le_add_right hk_log_div _
      _ ≤ 96 * X + 92 * k + 72 * Nat.log 2 k := by nlinarith
  have hk2_log : 23 * k ^ 2 * Nat.log 2 k ≤ 96 * (k * X) + 92 * k ^ 2 + 72 * (k * Nat.log 2 k) := by
    calc 23 * k ^ 2 * Nat.log 2 k = k * (23 * k * Nat.log 2 k) := by ring
      _ ≤ k * (96 * X + 92 * k + 72 * Nat.log 2 k) := Nat.mul_le_mul_left k hk_log
      _ = 96 * (k * X) + 92 * k ^ 2 + 72 * (k * Nat.log 2 k) := by ring
  have h8log : 8 * Nat.log 2 k ≤ k := eight_mul_log_le_self hk
  have h72 : 72 * (k * Nat.log 2 k) ≤ 9 * k ^ 2 := by nlinarith
  have hX1 : X + 1 = (m - n) + k := by dsimp [X]; omega
  have hgap : 2 * k * (m - n) < 7 * (n + k) := gap_upper_bound_seven_halves (by omega) hmn heq
  have h2kX : 2 * (k * X) + 2 * k < 7 * (n + k) + 2 * k ^ 2 := by
    calc 2 * (k * X) + 2 * k = 2 * k * (X + 1) := by ring
      _ = 2 * k * (m - n) + 2 * k ^ 2 := by rw [hX1]; ring
      _ < 7 * (n + k) + 2 * k ^ 2 := Nat.add_lt_add_right hgap (2 * k ^ 2)
  omega

/-- Sharpened corollary for `k ≥ 4096`: `k ^ 2 * Nat.log 2 k < 52 * n` (vs `384 * n`). -/
theorem super_quadratic_bound_sharpened_k_ge_4096 {k m n : ℕ} (hk : 4096 ≤ k) (hmn : n + k ≤ m)
    (heq : (∏ i ∈ Finset.Icc 1 k, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 k, (n + i))) :
    k ^ 2 * Nat.log 2 k < 52 * n := by
  have hmaster := super_quadratic_bound_sharpened (by omega) hmn heq
  have hlog : 12 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hkl : k ^ 2 * 12 ≤ k ^ 2 * Nat.log 2 k := Nat.mul_le_mul_left (k ^ 2) hlog
  nlinarith

/-- Sharpened corollary for `k ≥ 8192`: `k ^ 2 * Nat.log 2 k < 43 * n` (vs `192 * n`). -/
theorem super_quadratic_bound_sharpened_k_ge_8192 {k m n : ℕ} (hk : 8192 ≤ k) (hmn : n + k ≤ m)
    (heq : (∏ i ∈ Finset.Icc 1 k, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 k, (n + i))) :
    k ^ 2 * Nat.log 2 k < 43 * n := by
  have hmaster := super_quadratic_bound_sharpened (by omega) hmn heq
  have hlog : 13 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hkl : k ^ 2 * 13 ≤ k ^ 2 * Nat.log 2 k := Nat.mul_le_mul_left (k ^ 2) hlog
  nlinarith

/-- Sharpened corollary for `k ≥ 2 ^ 21`: `k ^ 2 * Nat.log 2 k < 25 * n` (vs `64 * n`). -/
theorem super_quadratic_bound_sharpened_k_ge_2_pow_21 {k m n : ℕ} (hk : 2 ^ 21 ≤ k) (hmn : n + k ≤ m)
    (heq : (∏ i ∈ Finset.Icc 1 k, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 k, (n + i))) :
    k ^ 2 * Nat.log 2 k < 25 * n := by
  have hmaster := super_quadratic_bound_sharpened (by omega) hmn heq
  have hlog : 21 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) hk
  have hkl : k ^ 2 * 21 ≤ k ^ 2 * Nat.log 2 k := Nat.mul_le_mul_left (k ^ 2) hlog
  nlinarith

/-! ## 4. Connection to `even_k_solution_interval` & Sharpened Uniform Closure -/

/-- Sharpened two-sided solution interval for even `k = 2 * r` (`r ≥ 32`), refining
`Contribution.Erdos686EvenKAsymptoticGapTwentyFive.even_k_solution_interval`. -/
theorem even_k_solution_interval_sharp {r m n : ℕ} (hr : 32 ≤ r) (hmn : n + 2 * r ≤ m)
    (heq : (∏ i ∈ Finset.Icc 1 (2 * r), (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 (2 * r), (n + i))) :
    23 * (2 * r) ^ 2 * Nat.log 2 (2 * r) < 336 * n + 197 * (2 * r) ^ 2 + 240 * (2 * r) ∧
      n < N0 r :=
  ⟨super_quadratic_bound_sharpened (by omega) hmn heq,
    (even_k_solution_interval (by omega : 6 ≤ r) hmn heq).2⟩

/-- Sharpened conditional uniform closure theorem for even `k = 2 * r` (`R₀ ≥ 32`). -/
theorem uniform_even_k_of_bound_crossing_sharp {R₀ : ℕ} (hR₀ : 32 ≤ R₀) (B : ℕ → ℕ)
    (hbound : ∀ r : ℕ, R₀ ≤ r → ∀ m n : ℕ, n + 2 * r ≤ m →
      (∏ i ∈ Finset.Icc 1 (2 * r), (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 (2 * r), (n + i)) →
      n < B r)
    (hcross : ∀ r : ℕ, R₀ ≤ r →
      336 * B r + 197 * (2 * r) ^ 2 + 240 * (2 * r) ≤ 23 * (2 * r) ^ 2 * Nat.log 2 (2 * r)) :
    ∀ r : ℕ, R₀ ≤ r → ∀ m n : ℕ, n + 2 * r ≤ m →
      (∏ i ∈ Finset.Icc 1 (2 * r), (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 (2 * r), (n + i)) := by
  intro r hr m n hmn heq
  have hlb := (even_k_solution_interval_sharp (le_trans hR₀ hr) hmn heq).1
  have hub := hbound r hr m n hmn heq
  have hc := hcross r hr
  omega

/-- Sharpened quantitative quadratic-bound closure: any effective upper bound `B r ≤ C * r ^ 2`
automatically closes all even `k = 2 * r` for `r ≥ 2 ^ (8 + 4 * C)` (improving on `2 ^ (10 + 8 * C)`
in `uniform_even_k_of_quadratic_bound`). -/
theorem uniform_even_k_of_quadratic_bound_sharp (C : ℕ) (B : ℕ → ℕ)
    (hbound : ∀ r : ℕ, 2 ^ (8 + 4 * C) ≤ r → ∀ m n : ℕ, n + 2 * r ≤ m →
      (∏ i ∈ Finset.Icc 1 (2 * r), (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 (2 * r), (n + i)) →
      n < B r)
    (hquad : ∀ r : ℕ, 2 ^ (8 + 4 * C) ≤ r → B r ≤ C * r ^ 2) :
    ∀ r : ℕ, 2 ^ (8 + 4 * C) ≤ r → ∀ m n : ℕ, n + 2 * r ≤ m →
      (∏ i ∈ Finset.Icc 1 (2 * r), (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 (2 * r), (n + i)) := by
  have hR₀ : 32 ≤ 2 ^ (8 + 4 * C) := by
    have h8 : 2 ^ 8 ≤ 2 ^ (8 + 4 * C) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine uniform_even_k_of_bound_crossing_sharp hR₀ B hbound ?_
  intro r hr
  have hB := hquad r hr
  have h2pow : 2 ^ (9 + 4 * C) ≤ 2 * r := by
    have : 2 ^ (9 + 4 * C) = 2 * 2 ^ (8 + 4 * C) := by
      rw [show 9 + 4 * C = (8 + 4 * C) + 1 by omega, pow_succ']
    omega
  have hlog : 9 + 4 * C ≤ Nat.log 2 (2 * r) := Nat.le_log_of_pow_le (by decide) h2pow
  have hr256 : 256 ≤ r := by
    have h8 : 2 ^ 8 ≤ 2 ^ (8 + 4 * C) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h480_le : 480 * r ≤ 40 * r ^ 2 := by nlinarith
  have hmul : 23 * (2 * r) ^ 2 * (9 + 4 * C) ≤ 23 * (2 * r) ^ 2 * Nat.log 2 (2 * r) :=
    Nat.mul_le_mul_left (23 * (2 * r) ^ 2) hlog
  have hcalc : 336 * (C * r ^ 2) + 197 * (2 * r) ^ 2 + 240 * (2 * r) ≤
      23 * (2 * r) ^ 2 * (9 + 4 * C) := by
    nlinarith
  omega

end Contribution.Erdos686PrimeRemovalSharpenTwentyFive

#print axioms Contribution.Erdos686PrimeRemovalSharpenTwentyFive.five_mem_primeFactors_prod
#print axioms Contribution.Erdos686PrimeRemovalSharpenTwentyFive.five_sq_dvd_unique_factor_of_k_le_four
#print axioms Contribution.Erdos686PrimeRemovalSharpenTwentyFive.card_primes_Icc_le_div_three_add_two
#print axioms Contribution.Erdos686PrimeRemovalSharpenTwentyFive.gap_upper_bound_seven_halves
#print axioms Contribution.Erdos686PrimeRemovalSharpenTwentyFive.quadratic_lower_bound_sharp_k_ge_32
#print axioms Contribution.Erdos686PrimeRemovalSharpenTwentyFive.super_quadratic_bound_sharpened
#print axioms Contribution.Erdos686PrimeRemovalSharpenTwentyFive.super_quadratic_bound_sharpened_k_ge_4096
#print axioms Contribution.Erdos686PrimeRemovalSharpenTwentyFive.super_quadratic_bound_sharpened_k_ge_8192
#print axioms Contribution.Erdos686PrimeRemovalSharpenTwentyFive.super_quadratic_bound_sharpened_k_ge_2_pow_21
#print axioms Contribution.Erdos686PrimeRemovalSharpenTwentyFive.even_k_solution_interval_sharp
#print axioms Contribution.Erdos686PrimeRemovalSharpenTwentyFive.uniform_even_k_of_bound_crossing_sharp
#print axioms Contribution.Erdos686PrimeRemovalSharpenTwentyFive.uniform_even_k_of_quadratic_bound_sharp
