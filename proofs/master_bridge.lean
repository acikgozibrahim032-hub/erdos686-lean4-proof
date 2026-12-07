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
import proofs.k68
import proofs.small_n_all_k
import proofs.small_n_extend
import proofs.even_k_finiteness
import proofs.super_quadratic_bound

/-!
# Master Partial-Closure Bridge for Erdős Problem #686 (N = 25)

Unifies all 34 kernel-verified explicit block-length exclusions (`k = 3`, every even
`k ∈ {2, 4, 6, ..., 64}`, and `k = 68`), the extended universal small-`n` exclusion (`0 ≤ n ≤ 500` for all `k ≥ 2`),
universal even-`k` finiteness (`Set.Finite` for every even `k = 2r ≥ 2`), and the super-quadratic
asymptotic lower bound (`k^2 * ⌊log_2 k⌋ < 32n + 10k^2 + 24k` for all `k ≥ 11`) into a single
coherent interface against `Erdos686.erdos_686.variants.twenty_five`.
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

/-- Unconditional exclusion of every even block length `2 ≤ k ≤ 64` (32 consecutive even cases)
in the rational-quotient formulation of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem no_ratio_even_k_le_64 {k n m : ℕ} (hk2 : 2 ≤ k) (hk64 : k ≤ 64) (heven : k % 2 = 0)
    (hmn : m ≥ n + k) :
    (25 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i)) := by
  intro h
  have hcases :
      k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14 ∨ k = 16 ∨
      k = 18 ∨ k = 20 ∨ k = 22 ∨ k = 24 ∨ k = 26 ∨ k = 28 ∨ k = 30 ∨ k = 32 ∨
      k = 34 ∨ k = 36 ∨ k = 38 ∨ k = 40 ∨ k = 42 ∨ k = 44 ∨ k = 46 ∨ k = 48 ∨
      k = 50 ∨ k = 52 ∨ k = 54 ∨ k = 56 ∨ k = 58 ∨ k = 60 ∨ k = 62 ∨ k = 64 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

/-- Unconditional exclusion of every even `2 ≤ k ≤ 64`, `k = 68`, and `k = 3` (34 explicit lengths)
in the `ℕ` product formulation. -/
theorem no_sol_even_le_64_or_k68_or_k3 {k m n : ℕ}
    (hk : (2 ≤ k ∧ k ≤ 64 ∧ k % 2 = 0) ∨ k = 68 ∨ k = 3)
    (hmn : m ≥ n + k) :
    (∏ i ∈ Finset.Icc 1 k, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 k, (n + i)) := by
  intro heq
  have hrat := nat_eq_iff_rat_div.mp heq
  rcases hk with ⟨hk2, hk64, heven⟩ | rfl | rfl
  · exact no_ratio_even_k_le_64 hk2 hk64 heven hmn hrat
  · exact Contribution.Erdos686SixtyEightTwentyFive.erdos_686_variants_twenty_five_k68_bridge ⟨n, m, hmn, hrat⟩
  · exact Contribution.Erdos686ThreeTwentyFive.erdos_686_variants_twenty_five_k3_bridge ⟨n, m, hmn, hrat⟩

/-- Master partial-closure theorem for Erdős Problem #686 (`N = 25`):
any disjoint solution `(k, m, n)` with `k ≥ 2` and `m ≥ n + k` must satisfy:
1. `501 ≤ n` (extended universal small-`n` exclusion),
2. either `k` is odd with `k ≥ 5` or `k` is even with `k ≥ 66` and `k ≠ 68`,
3. `k ≥ 11 → k^2 * Nat.log 2 k < 32 * n + 10 * k^2 + 24 * k` (super-quadratic lower bound). -/
theorem erdos_686_twenty_five_master_constraints {k m n : ℕ} (hk : 2 ≤ k) (hmn : m ≥ n + k)
    (heq : (∏ i ∈ Finset.Icc 1 k, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 k, (n + i))) :
    501 ≤ n ∧
    ((k % 2 = 1 ∧ 5 ≤ k) ∨ (k % 2 = 0 ∧ 66 ≤ k ∧ k ≠ 68)) ∧
    (11 ≤ k → k ^ 2 * Nat.log 2 k < 32 * n + 10 * k ^ 2 + 24 * k) := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hlt
    have hn500 : n ≤ 500 := by omega
    exact Contribution.Erdos686SmallNExtendTwentyFive.erdos686_small_n_500_excluded_all_k
      hk hmn hn500 heq
  · by_cases heven : k % 2 = 0
    · right
      refine ⟨heven, ?_, ?_⟩
      · by_contra hlt
        have hk64 : k ≤ 64 := by omega
        exact no_sol_even_le_64_or_k68_or_k3 (Or.inl ⟨hk, hk64, heven⟩) hmn heq
      · intro hk68
        exact no_sol_even_le_64_or_k68_or_k3 (Or.inr (Or.inl hk68)) hmn heq
    · left
      have hodd : k % 2 = 1 := by omega
      refine ⟨hodd, ?_⟩
      by_contra hlt
      have hk3 : k = 3 := by omega
      exact no_sol_even_le_64_or_k68_or_k3 (Or.inr (Or.inr hk3)) hmn heq
  · intro hk11
    exact Contribution.Erdos686SuperQuadraticBoundTwentyFive.super_quadratic_bound_master
      hk11 hmn heq

/-- Universal finiteness for every even block length `k = 2r ≥ 2` (re-exported in the master bridge). -/
theorem even_k_all_finite {r : ℕ} (hr : 1 ≤ r) :
    Set.Finite {p : ℕ × ℕ | p.2 + 2 * r ≤ p.1 ∧
      (∏ i ∈ Finset.Icc 1 (2 * r), (p.1 + i)) = 25 * (∏ i ∈ Finset.Icc 1 (2 * r), (p.2 + i))} :=
  Contribution.Erdos686EvenKFinitenessTwentyFive.even_k_solutions_finite hr

end Contribution.Erdos686MasterBridgeTwentyFive
