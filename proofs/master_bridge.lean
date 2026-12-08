import proofs.k2
import proofs.k3
import proofs.k4
import proofs.k6
import proofs.k8
import proofs.k10
import proofs.k12
import proofs.k14
import proofs.k16
import proofs.k18
import proofs.k20
import proofs.k22
import proofs.k24
import proofs.k26
import proofs.k28
import proofs.k30
import proofs.k32
import proofs.k34
import proofs.k36
import proofs.k38
import proofs.k40
import proofs.k42
import proofs.k44
import proofs.k46
import proofs.k48
import proofs.k50
import proofs.k52
import proofs.k54
import proofs.k56
import proofs.k58
import proofs.k60
import proofs.k62
import proofs.k64
import proofs.k66
import proofs.k68
import proofs.small_n_all_k
import proofs.small_n_extend
import proofs.even_k_finiteness
import proofs.super_quadratic_bound
import proofs.prime_removal_sharpen
import proofs.k5_cf_exclusion
import proofs.k7_reduction

/-!
# Master Partial-Closure Bridge for Erdős Problem #686 (N = 25)

Unifies all 35 kernel-verified explicit block-length exclusions (`k = 3` and every consecutive even
`k ∈ {2, 4, 6, ..., 68}` without gaps), the extended universal small-`n` exclusion (`0 ≤ n ≤ 500`
for all `k ≥ 2`), universal even-`k` finiteness (`Set.Finite` for every even `k = 2r ≥ 2`),
the super-quadratic asymptotic lower bound (`k^2 * ⌊log_2 k⌋ < 32n + 10k^2 + 24k` for `k ≥ 11`),
the sharpened prime-removal bound (`23 * k^2 * ⌊log_2 k⌋ < 336n + 197k^2 + 240k` for `k ≥ 64`),
the `k = 5` continued-fraction exclusion (`v = n + 3 > 10^22`), and the `k = 7` septic master
reduction into a single coherent interface against `Erdos686.erdos_686.variants.twenty_five`.
-/

namespace Contribution.Erdos686MasterBridgeTwentyFive

private lemma prod_Icc_pos (k n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 k, (n + i) := by
  apply Nat.pos_of_ne_zero
  intro h0
  obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.mp h0
  rw [Finset.mem_Icc] at hi
  omega

private lemma nat_eq_iff_rat_div {k m n : ℕ} :
    (∏ i ∈ Finset.Icc 1 k, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 k, (n + i)) ↔
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i)) := by
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 k, (n + i) := prod_Icc_pos k n
  have hd : ((∏ i ∈ Finset.Icc 1 k, (n + i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  constructor
  · intro h
    rw [eq_div_iff hd]
    exact_mod_cast h.symm
  · intro h
    have hz := (eq_div_iff hd).mp h
    have hn : 25 * (∏ i ∈ Finset.Icc 1 k, (n + i)) = ∏ i ∈ Finset.Icc 1 k, (m + i) := by
      exact_mod_cast hz
    exact hn.symm

/-- Unconditional exclusion of every even block length `2 ≤ k ≤ 68` (34 consecutive even cases,
zero gaps) in the rational-quotient formulation of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem no_ratio_even_k_le_68 {k n m : ℕ} (hk2 : 2 ≤ k) (hk68 : k ≤ 68) (heven : k % 2 = 0)
    (hmn : m ≥ n + k) :
    (25 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i)) := by
  intro h
  have hcases :
      k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14 ∨ k = 16 ∨
      k = 18 ∨ k = 20 ∨ k = 22 ∨ k = 24 ∨ k = 26 ∨ k = 28 ∨ k = 30 ∨ k = 32 ∨
      k = 34 ∨ k = 36 ∨ k = 38 ∨ k = 40 ∨ k = 42 ∨ k = 44 ∨ k = 46 ∨ k = 48 ∨
      k = 50 ∨ k = 52 ∨ k = 54 ∨ k = 56 ∨ k = 58 ∨ k = 60 ∨ k = 62 ∨ k = 64 ∨
      k = 66 ∨ k = 68 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
  · exact Contribution.Erdos686TwoTwentyFive.erdos_686_variants_twenty_five_k2_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686FourTwentyFive.erdos_686_variants_twenty_five_k4_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686SixTwentyFive.no_ratio_twenty_five_six m n h
  · exact Contribution.Erdos686EightTwentyFive.no_ratio_twenty_five_eight m n h
  · exact Contribution.Erdos686TenTwentyFive.no_ratio_twenty_five_ten m n h
  · exact Contribution.Erdos686TwelveTwentyFive.no_ratio_twenty_five_twelve m n h
  · exact Contribution.Erdos686FourteenTwentyFive.no_ratio_twenty_five_fourteen m n h
  · exact Contribution.Erdos686SixteenTwentyFive.no_ratio_twenty_five_sixteen m n h
  · exact Contribution.Erdos686EighteenTwentyFive.erdos_686_variants_twenty_five_k18_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686TwentyTwentyFive.erdos_686_variants_twenty_five_k20_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686TwentyTwoTwentyFive.erdos_686_variants_twenty_five_k22_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686TwentyFourTwentyFive.erdos_686_variants_twenty_five_k24_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686TwentySixTwentyFive.erdos_686_variants_twenty_five_k26_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686TwentyEightTwentyFive.erdos_686_variants_twenty_five_k28_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686ThirtyTwentyFive.erdos_686_variants_twenty_five_k30_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686ThirtyTwoTwentyFive.erdos_686_variants_twenty_five_k32_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686ThirtyFourTwentyFive.erdos_686_variants_twenty_five_k34_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686ThirtySixTwentyFive.erdos_686_variants_twenty_five_k36_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686ThirtyEightTwentyFive.erdos_686_variants_twenty_five_k38_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686FortyTwentyFive.erdos_686_variants_twenty_five_k40_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686FortyTwoTwentyFive.erdos_686_variants_twenty_five_k42_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686FortyFourTwentyFive.erdos_686_variants_twenty_five_k44_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686FortySixTwentyFive.erdos_686_variants_twenty_five_k46_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686FortyEightTwentyFive.erdos_686_variants_twenty_five_k48_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686FiftyTwentyFive.erdos_686_variants_twenty_five_k50_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686FiftyTwoTwentyFive.erdos_686_variants_twenty_five_k52_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686FiftyFourTwentyFive.erdos_686_variants_twenty_five_k54_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686FiftySixTwentyFive.erdos_686_variants_twenty_five_k56_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686FiftyEightTwentyFive.erdos_686_variants_twenty_five_k58_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686SixtyTwentyFive.erdos_686_variants_twenty_five_k60_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686SixtyTwoTwentyFive.erdos_686_variants_twenty_five_k62_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686SixtyFourTwentyFive.erdos_686_variants_twenty_five_k64_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686SixtySixTwentyFive.erdos_686_variants_twenty_five_k66_bridge ⟨n, m, hmn, h⟩
  · exact Contribution.Erdos686SixtyEightTwentyFive.erdos_686_variants_twenty_five_k68_bridge ⟨n, m, hmn, h⟩

/-- Unconditional exclusion of every even `2 ≤ k ≤ 68` and `k = 3` (35 explicit lengths)
in the `ℕ` product formulation. -/
theorem no_sol_even_le_68_or_k3 {k m n : ℕ}
    (hk : (2 ≤ k ∧ k ≤ 68 ∧ k % 2 = 0) ∨ k = 3)
    (hmn : m ≥ n + k) :
    (∏ i ∈ Finset.Icc 1 k, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 k, (n + i)) := by
  intro heq
  have hrat := nat_eq_iff_rat_div.mp heq
  rcases hk with ⟨hk2, hk68, heven⟩ | rfl
  · exact no_ratio_even_k_le_68 hk2 hk68 heven hmn hrat
  · exact Contribution.Erdos686ThreeTwentyFive.erdos_686_variants_twenty_five_k3_bridge ⟨n, m, hmn, hrat⟩

/-- Master partial-closure theorem for Erdős Problem #686 (`N = 25`):
any disjoint solution `(k, m, n)` with `k ≥ 2` and `m ≥ n + k` must satisfy:
1. `501 ≤ n` (extended universal small-`n` exclusion),
2. either `k` is odd with `k ≥ 5` or `k` is even with `k ≥ 70` (all even `2 ≤ k ≤ 68` and `k = 3` closed),
3. `k ≥ 11 → k^2 * Nat.log 2 k < 32 * n + 10 * k^2 + 24 * k` (super-quadratic lower bound),
4. `k ≥ 64 → 23 * k^2 * Nat.log 2 k < 336 * n + 197 * k^2 + 240 * k` (sharpened prime-removal bound),
5. `k = 5 → (10 : ℤ) ^ 22 < (n : ℤ) + 3` (`k = 5` CF convergent exclusion up to `v > 10^22`),
6. `k = 7 → 210 * ((n : ℤ) + 4) ^ 5 < 25 * ((n : ℤ) + 4) ^ 7 - ((m : ℤ) + 4) ^ 7 ∧ 25 * ((n : ℤ) + 4) ^ 7 - ((m : ℤ) + 4) ^ 7 < 211 * ((n : ℤ) + 4) ^ 5 ∧ (126000 : ℤ) ∣ Contribution.Erdos686SevenReductionTwentyFive.Q7 ((m : ℤ) + 4)` (`k = 7` septic sandwich & global divisibility). -/
theorem erdos_686_twenty_five_master_constraints {k m n : ℕ} (hk : 2 ≤ k) (hmn : m ≥ n + k)
    (heq : (∏ i ∈ Finset.Icc 1 k, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 k, (n + i))) :
    501 ≤ n ∧
    ((k % 2 = 1 ∧ 5 ≤ k) ∨ (k % 2 = 0 ∧ 70 ≤ k)) ∧
    (11 ≤ k → k ^ 2 * Nat.log 2 k < 32 * n + 10 * k ^ 2 + 24 * k) ∧
    (64 ≤ k → 23 * k ^ 2 * Nat.log 2 k < 336 * n + 197 * k ^ 2 + 240 * k) ∧
    (k = 5 → (10 : ℤ) ^ 22 < (n : ℤ) + 3) ∧
    (k = 7 →
      210 * ((n : ℤ) + 4) ^ 5 < 25 * ((n : ℤ) + 4) ^ 7 - ((m : ℤ) + 4) ^ 7 ∧
      25 * ((n : ℤ) + 4) ^ 7 - ((m : ℤ) + 4) ^ 7 < 211 * ((n : ℤ) + 4) ^ 5 ∧
      (126000 : ℤ) ∣ Contribution.Erdos686SevenReductionTwentyFive.Q7 ((m : ℤ) + 4)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hlt
    have hn500 : n ≤ 500 := by omega
    exact Contribution.Erdos686SmallNExtendTwentyFive.erdos686_small_n_500_excluded_all_k
      hk hmn hn500 heq
  · by_cases heven : k % 2 = 0
    · right
      refine ⟨heven, ?_⟩
      by_contra hlt
      have hk68 : k ≤ 68 := by omega
      exact no_sol_even_le_68_or_k3 (Or.inl ⟨hk, hk68, heven⟩) hmn heq
    · left
      have hodd : k % 2 = 1 := by omega
      refine ⟨hodd, ?_⟩
      by_contra hlt
      have hk3 : k = 3 := by omega
      exact no_sol_even_le_68_or_k3 (Or.inr hk3) hmn heq
  · intro hk11
    exact Contribution.Erdos686SuperQuadraticBoundTwentyFive.super_quadratic_bound_master
      hk11 hmn heq
  · intro hk64
    exact Contribution.Erdos686PrimeRemovalSharpenTwentyFive.super_quadratic_bound_sharpened
      hk64 hmn heq
  · intro hk5
    subst hk5
    exact Contribution.Erdos686FiveCFExclusionTwentyFive.k5_v_gt_10_pow_22 heq
  · intro hk7
    subst hk7
    have h7 := Contribution.Erdos686SevenReductionTwentyFive.k7_master_reduction heq
    exact ⟨h7.2.2.2.2.2.2.2.1, h7.2.2.2.2.2.2.2.2.1, h7.2.2.2.2.2.2.2.2.2.1⟩

/-- Universal finiteness for every even block length `k = 2r ≥ 2` (re-exported in the master bridge). -/
theorem even_k_all_finite {r : ℕ} (hr : 1 ≤ r) :
    Set.Finite {p : ℕ × ℕ | p.2 + 2 * r ≤ p.1 ∧
      (∏ i ∈ Finset.Icc 1 (2 * r), (p.1 + i)) = 25 * (∏ i ∈ Finset.Icc 1 (2 * r), (p.2 + i))} :=
  Contribution.Erdos686EvenKFinitenessTwentyFive.even_k_solutions_finite hr

end Contribution.Erdos686MasterBridgeTwentyFive
