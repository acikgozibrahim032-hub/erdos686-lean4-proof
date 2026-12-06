import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import proofs.general_odd_k

/-!
# Erdős Problem #686 (`N = 25, k = 7`): Centered Septic Reduction, Sharp Ratio Bounds, Modular Obstructions & Small-`n` Exclusion

Builds directly on `proofs/general_odd_k.lean` (`Contribution.Erdos686GeneralOddKTwentyFive`)
to establish the full structural, `5`-adic, modular, analytic-ratio, and finite-exclusion
reduction for the length-7 case of Erdős Problem #686 (`N = 25`):
  `∏ i ∈ Finset.Icc 1 7, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 7, (n + i)`.

## Main Results
1. **Centered Septic Equation (`Q7`):**
   * `Q7 t := t * (t ^ 2 - 1) * (t ^ 2 - 4) * (t ^ 2 - 9)` satisfies
     `Q7 t = P_odd 3 t = t ^ 7 - 14 * t ^ 5 + 49 * t ^ 3 - 36 * t`.
   * `k7_iff_centered`, `k7_prod_iff_centered`, `k7_rat_iff_Icc`: Exact equivalences between the
     product / rational-quotient equations and `Q7 u = 25 * Q7 v` at `u = m + 4`, `v = n + 4`.
2. **`5`-adic & Automatic Gap Reduction (Reusing `general_odd_k.lean`):**
   * `k7_five_adic_centered`: Reuses `odd_k_five_valuation`, `odd_k_exists_dvd_25`, and
     `odd_k_x_lt_two_y` to prove `125 ∣ Q7 u`, `18 ≤ m`, `22 ≤ u`, `8 ≤ n`, `12 ≤ v`,
     and `∃ i ∈ Icc 1 7, 25 ∣ m + i`.
   * `k7_gap_auto`: Unconditional automatic gap `n + 7 ≤ m` for every `k = 7` solution.
3. **Local Modular Obstructions:**
   * `Q7_dvd_5040`: `5040 ∣ Q7 t` for all `t : ℤ`.
   * `k7_mod_11_obstruction`: Every solution satisfies `u % 11 ∉ {4, 7}` and `v % 11 ∉ {5, 6}`.
   * `k7_mod_13_obstruction`: Every solution satisfies `13 ∣ Q7 u ↔ 13 ∣ Q7 v` and
     `Q7 u % 13 = (25 * Q7 v) % 13`.
   * `k7_mod_17_obstruction`: Every solution satisfies `u % 17 ∉ {6, 8, 9, 11}` and
     `v % 17 ∉ {5, 8, 9, 12}`.
   * `k7_global_divisibility`: Every solution satisfies `126000 ∣ Q7 u`, `5040 ∣ Q7 v`,
     and `120960 ∣ (Q7 u - Q7 v)`.
4. **Kernel-Checked Finite Exclusion (`0 ≤ n ≤ 500`):**
   * `k7_no_sol_n_le_500`: Unrestricted exclusion of all `0 ≤ n ≤ 500` and all `m : ℕ` via
     monotonicity bracketing and chunked `decide +kernel`.
   * `k7_v_ge_505`: Every solution satisfies `501 ≤ n` and `505 ≤ v`.
5. **Sharp Ratio Bounds Around `25^(1/7)` & Two-Sided Diophantine Sandwich:**
   * `k7_upper_ratio_sharp`: `1000000 * u < 1583820 * v` (and `10000 * u < 15839 * v`).
   - `k7_lower_ratio_sharp`: `1583811 * v < 1000000 * u` (and `158381 * v < 100000 * u`).
   * `k7_diophantine_sandwich`: `210 * v ^ 5 < 25 * v ^ 7 - u ^ 7 < 211 * v ^ 5`.
   * `k7_ratio_bounds_rat`: Rational form around `25^(1/7) ≈ 1.5838196...`.
6. **Master Reduction Theorem (`k7_master_reduction`):**
   * Bundles all unconditional `k = 7` constraints into a single theorem.
-/

namespace Contribution.Erdos686SevenReductionTwentyFive

open Finset
open Contribution.Erdos686GeneralOddKTwentyFive

/-! ## 1. Centered Septic Polynomial `Q7` & Exact Equivalences -/

/-- Centered septic polynomial `Q7(t) = t * (t^2 - 1) * (t^2 - 4) * (t^2 - 9)`. -/
def Q7 (t : ℤ) : ℤ :=
  t * (t ^ 2 - 1) * (t ^ 2 - 4) * (t ^ 2 - 9)

/-- Explicit septic expansion `P_odd 3 x = x^7 - 14 * x^5 + 49 * x^3 - 36 * x`. -/
private lemma P_odd_three_eq (x : ℤ) :
    P_odd 3 x = x ^ 7 - 14 * x ^ 5 + 49 * x ^ 3 - 36 * x := by
  unfold P_odd
  simp only [Finset.prod_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.prod_singleton]
  push_cast
  ring

/-- `Q7 t` coincides with `P_odd 3 t` from `proofs/general_odd_k.lean`. -/
theorem Q7_eq_P_odd_three (t : ℤ) : Q7 t = P_odd 3 t := by
  rw [P_odd_three_eq]
  unfold Q7
  ring

/-- Expanded form `Q7 t = t^7 - 14 * t^5 + 49 * t^3 - 36 * t`. -/
theorem Q7_expanded (t : ℤ) : Q7 t = t ^ 7 - 14 * t ^ 5 + 49 * t ^ 3 - 36 * t := by
  unfold Q7
  ring

/-- Consecutive-factor form `Q7 t = (t - 3) * (t - 2) * (t - 1) * t * (t + 1) * (t + 2) * (t + 3)`. -/
theorem Q7_factored (t : ℤ) :
    Q7 t = (t - 3) * (t - 2) * (t - 1) * t * (t + 1) * (t + 2) * (t + 3) := by
  unfold Q7
  ring

/-- Odd symmetry `Q7 (-t) = -Q7 t`. -/
theorem Q7_neg (t : ℤ) : Q7 (-t) = -Q7 t := by
  unfold Q7
  ring

/-- Explicit expansion of `∏ i ∈ Finset.Icc 1 7, (a + i)`. -/
theorem prod_Icc_seven (a : ℕ) :
    ∏ i ∈ Finset.Icc 1 7, (a + i) =
      (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) * (a + 6) * (a + 7) := by
  simp only [Finset.prod_Icc_succ_top (by decide : 1 ≤ 7),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 6),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 5),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 4),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.prod_singleton]

/-- **Exact Centered Septic Equivalence (`Finset.Icc 1 7` form)**:
`∏_{i=1}^7 (m + i) = 25 * ∏_{i=1}^7 (n + i)` iff `Q7 (m + 4) = 25 * Q7 (n + 4)`. -/
theorem k7_iff_centered (m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 7, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 7, (n + i)) ↔
      Q7 ((m : ℤ) + 4) = 25 * Q7 ((n : ℤ) + 4) := by
  rw [odd_k_iff_P_odd 3 m n, Q7_eq_P_odd_three, Q7_eq_P_odd_three]
  have hm : (m : ℤ) + (3 : ℕ) + 1 = (m : ℤ) + 4 := by push_cast; ring
  have hn : (n : ℤ) + (3 : ℕ) + 1 = (n : ℤ) + 4 := by push_cast; ring
  rw [hm, hn]

/-- **Exact Centered Septic Equivalence (explicit product form)**:
`(m + 1) * ... * (m + 7) = 25 * ((n + 1) * ... * (n + 7))`
iff `Q7 (m + 4) = 25 * Q7 (n + 4)`. -/
theorem k7_prod_iff_centered (m n : ℕ) :
    ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) * (m + 7) =
        25 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7))) ↔
      let u : ℤ := (m : ℤ) + 4
      let v : ℤ := (n : ℤ) + 4
      u * (u ^ 2 - 1) * (u ^ 2 - 4) * (u ^ 2 - 9) =
        25 * (v * (v ^ 2 - 1) * (v ^ 2 - 4) * (v ^ 2 - 9)) := by
  rw [← prod_Icc_seven m, ← prod_Icc_seven n, k7_iff_centered]
  rfl

/-- Rational-quotient equivalence matching `Erdos686.erdos_686.variants.twenty_five` for `k = 7`. -/
theorem k7_rat_iff_Icc (m n : ℕ) :
    ((25 : ℚ) = (∏ i ∈ Finset.Icc 1 7, (m + i)) / (∏ i ∈ Finset.Icc 1 7, (n + i))) ↔
      ∏ i ∈ Finset.Icc 1 7, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 7, (n + i) := by
  have hden_pos : (0 : ℚ) < ((∏ i ∈ Finset.Icc 1 7, (n + i) : ℕ) : ℚ) := by
    rw [prod_Icc_seven]
    push_cast
    positivity
  have hden_ne : ((∏ i ∈ Finset.Icc 1 7, (n + i) : ℕ) : ℚ) ≠ 0 := hden_pos.ne'
  constructor
  · intro h
    have hmul : (25 : ℚ) * ((∏ i ∈ Finset.Icc 1 7, (n + i) : ℕ) : ℚ) =
        ((∏ i ∈ Finset.Icc 1 7, (m + i) : ℕ) : ℚ) := (eq_div_iff hden_ne).mp h
    exact_mod_cast hmul.symm
  · intro h
    have hq : ((∏ i ∈ Finset.Icc 1 7, (m + i) : ℕ) : ℚ) =
        25 * ((∏ i ∈ Finset.Icc 1 7, (n + i) : ℕ) : ℚ) := by exact_mod_cast h
    exact (eq_div_iff hden_ne).mpr hq.symm

/-! ## 2. `5`-adic Structure & Unconditional Automatic Gap (`n + 7 ≤ m`) -/

private lemma five_dvd_prod_Icc_seven (n : ℕ) :
    5 ∣ ∏ i ∈ Finset.Icc 1 7, (n + i) := by
  set j := 5 - n % 5
  have hj_mem : j ∈ Finset.Icc 1 7 := by rw [Finset.mem_Icc]; omega
  have hj_dvd : 5 ∣ n + j := by omega
  exact dvd_trans hj_dvd (Finset.dvd_prod_of_mem (fun i => n + i) hj_mem)

/-- **Centered `125`-Divisibility & Immediate Lower-Bound Reduction**:
Reusing `odd_k_five_valuation`, `odd_k_exists_dvd_25`, and `odd_k_x_lt_two_y` from
`proofs/general_odd_k.lean`, every `k = 7` solution satisfies:
1. `125 ∣ Q7 (m + 4)`;
2. `Q7 (u % 125) % 125 = 0`;
3. `∃ i ∈ Finset.Icc 1 7, 25 ∣ m + i`;
4. `18 ≤ m` (`22 ≤ u`) and `8 ≤ n` (`12 ≤ v`). -/
theorem k7_five_adic_centered {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 7, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 7, (n + i))) :
    let u : ℤ := (m : ℤ) + 4
    let v : ℤ := (n : ℤ) + 4
    (125 : ℤ) ∣ Q7 u ∧
    (∃ i ∈ Finset.Icc 1 7, 25 ∣ m + i) ∧
    18 ≤ m ∧ 22 ≤ u ∧ 8 ≤ n ∧ 12 ≤ v := by
  have h5_prime : Nat.Prime 5 := by norm_num
  have h5n_dvd : 5 ∣ ∏ i ∈ Finset.Icc 1 7, (n + i) := five_dvd_prod_Icc_seven n
  have hPn_ne : (∏ i ∈ Finset.Icc 1 7, (n + i)) ≠ 0 := by
    rw [prod_Icc_seven]
    positivity
  have hPm_ne : (∏ i ∈ Finset.Icc 1 7, (m + i)) ≠ 0 := by
    rw [prod_Icc_seven]
    positivity
  have hval := odd_k_five_valuation (r := 3) heq
  norm_num at hval
  have hv_n : 1 ≤ padicValNat 5 (∏ i ∈ Finset.Icc 1 7, (n + i)) := by
    rw [← Nat.factorization_def _ h5_prime]
    exact (h5_prime.pow_dvd_iff_le_factorization hPn_ne).mp (by simpa using h5n_dvd)
  have hv_m : 3 ≤ (∏ i ∈ Finset.Icc 1 7, (m + i)).factorization 5 := by
    rw [Nat.factorization_def _ h5_prime]
    omega
  have h125_prod : 125 ∣ ∏ i ∈ Finset.Icc 1 7, (m + i) := by
    have hpow : 5 ^ 3 ∣ ∏ i ∈ Finset.Icc 1 7, (m + i) :=
      (h5_prime.pow_dvd_iff_le_factorization hPm_ne).mpr hv_m
    simpa using hpow
  have hQ_m : ((∏ i ∈ Finset.Icc 1 7, (m + i) : ℕ) : ℤ) = Q7 ((m : ℤ) + 4) := by
    rw [midpoint_prod_odd 3 m, Q7_eq_P_odd_three]
    have hm : (m : ℤ) + (3 : ℕ) + 1 = (m : ℤ) + 4 := by push_cast; ring
    rw [hm]
  have h125_Q7 : (125 : ℤ) ∣ Q7 ((m : ℤ) + 4) := by
    rw [← hQ_m]
    exact_mod_cast h125_prod
  obtain ⟨im, him, h25m⟩ := odd_k_exists_dvd_25 (r := 3) heq
  rw [Finset.mem_Icc] at him
  have hm18 : 18 ≤ m := by
    obtain ⟨c, hc⟩ := h25m
    have hc1 : 1 ≤ c := by omega
    omega
  set u : ℤ := (m : ℤ) + 4
  set v : ℤ := (n : ℤ) + 4
  have hu22 : 22 ≤ u := by omega
  have hP : P_odd 3 u = 25 * P_odd 3 v := by
    rw [← Q7_eq_P_odd_three, ← Q7_eq_P_odd_three]
    exact (k7_iff_centered m n).mp heq
  have hu_lt_2v : u < 2 * v := odd_k_x_lt_two_y (r := 3) (by decide) (by omega) hP
  have hv12 : 12 ≤ v := by omega
  have hn8 : 8 ≤ n := by omega
  exact ⟨h125_Q7, ⟨im, Finset.mem_Icc.mpr him, h25m⟩, hm18, hu22, hn8, hv12⟩

private lemma k7_gap_small_v :
    ∀ v : ℕ, 12 ≤ v → v ≤ 20 →
      (v + 6 : ℤ) * ((v + 6 : ℤ) ^ 2 - 1) * ((v + 6 : ℤ) ^ 2 - 4) * ((v + 6 : ℤ) ^ 2 - 9) <
        25 * (v * (v ^ 2 - 1) * (v ^ 2 - 4) * (v ^ 2 - 9)) := by
  decide

/-- **Unconditional Automatic Gap (`n + 7 ≤ m`)**:
Every solution `(m, n)` to the `k = 7` product equation automatically satisfies `n + 7 ≤ m`. -/
theorem k7_gap_auto {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 7, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 7, (n + i))) :
    n + 7 ≤ m := by
  have ⟨_, _, _, _, _, hv12⟩ := k7_five_adic_centered heq
  set u : ℤ := (m : ℤ) + 4
  set v : ℤ := (n : ℤ) + 4
  have hQ : Q7 u = 25 * Q7 v := (k7_iff_centered m n).mp heq
  by_contra hlt
  have huv : u ≤ v + 6 := by omega
  have hQu_le : Q7 u ≤ Q7 (v + 6) := by
    rw [Q7_eq_P_odd_three, Q7_eq_P_odd_three]
    rcases eq_or_lt_of_le huv with h_eq | h_lt
    · rw [h_eq]
    · exact le_of_lt (P_odd_strictMono (r := 3) (by omega) h_lt)
  by_cases hv20 : v ≤ 20
  · have hsm := k7_gap_small_v v.toNat (by omega) (by omega)
    have hv_eq : (v.toNat : ℤ) = v := by omega
    rw [hv_eq] at hsm
    change Q7 (v + 6) < 25 * Q7 v at hsm
    linarith
  · have hv21 : 21 ≤ v := by omega
    have hQ_upper : Q7 (v + 6) ≤ (v + 6) ^ 7 := by
      rw [Q7_eq_P_odd_three]
      exact P_odd_le_pow (r := 3) (by omega)
    have hQ_lower : (v - 3) ^ 7 ≤ Q7 v := by
      rw [Q7_factored]
      have hv3 : 0 ≤ v - 3 := by omega
      have h1 : (v - 3) * (v - 3) ≤ (v - 3) * (v - 2) := by nlinarith
      have h2 : (v - 3) ^ 2 * (v - 3) ≤ (v - 3) * (v - 2) * (v - 1) := by nlinarith
      have h3 : (v - 3) ^ 3 * (v - 3) ≤ (v - 3) * (v - 2) * (v - 1) * v := by nlinarith
      have h4 : (v - 3) ^ 4 * (v - 3) ≤ (v - 3) * (v - 2) * (v - 1) * v * (v + 1) := by nlinarith
      have h5 : (v - 3) ^ 5 * (v - 3) ≤ (v - 3) * (v - 2) * (v - 1) * v * (v + 1) * (v + 2) := by nlinarith
      have h6 : (v - 3) ^ 6 * (v - 3) ≤ (v - 3) * (v - 2) * (v - 1) * v * (v + 1) * (v + 2) * (v + 3) := by nlinarith
      linarith [show (v - 3) ^ 7 = (v - 3) ^ 6 * (v - 3) by ring]
    have hlin : 2 * (v + 6) ≤ 3 * (v - 3) := by omega
    have hpow : (2 * (v + 6)) ^ 7 ≤ (3 * (v - 3)) ^ 7 :=
      pow_le_pow_left₀ (by omega) hlin 7
    have h128 : 128 * (v + 6) ^ 7 ≤ 2187 * (v - 3) ^ 7 := by
      have hL : (2 * (v + 6)) ^ 7 = 128 * (v + 6) ^ 7 := by ring
      have hR : (3 * (v - 3)) ^ 7 = 2187 * (v - 3) ^ 7 := by ring
      linarith
    have hv3_pos : 0 < (v - 3) ^ 7 := pow_pos (by omega) 7
    linarith

/-! ## 3. Local Modular Obstructions -/

private lemma Q7_sub_dvd (a b : ℤ) : (a - b) ∣ (Q7 a - Q7 b) := by
  refine ⟨a ^ 6 + a ^ 5 * b + a ^ 4 * b ^ 2 + a ^ 3 * b ^ 3 + a ^ 2 * b ^ 4 + a * b ^ 5 + b ^ 6
    - 14 * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4)
    + 49 * (a ^ 2 + a * b + b ^ 2) - 36, ?_⟩
  unfold Q7
  ring

private lemma Q7_emod (t m : ℤ) : Q7 t % m = Q7 (t % m) % m := by
  have hdvd : m ∣ (t - t % m) := by
    refine ⟨t / m, ?_⟩
    have h := Int.mul_ediv_add_emod t m
    linarith
  obtain ⟨c, hc⟩ := dvd_trans hdvd (Q7_sub_dvd t (t % m))
  have hEq : Q7 t = Q7 (t % m) + m * c := by linarith
  rw [hEq, Int.add_mul_emod_self_left]

private lemma Q7_dvd_16_fin : ∀ a : Fin 16, Q7 (a.val : ℤ) % 16 = 0 := by decide
private lemma Q7_dvd_9_fin : ∀ a : Fin 9, Q7 (a.val : ℤ) % 9 = 0 := by decide
private lemma Q7_dvd_5_fin : ∀ a : Fin 5, Q7 (a.val : ℤ) % 5 = 0 := by decide
private lemma Q7_dvd_7_fin : ∀ a : Fin 7, Q7 (a.val : ℤ) % 7 = 0 := by decide

private lemma Q7_dvd_of_fin {m : ℕ} (hm : 0 < m)
    (hfin : ∀ a : Fin m, Q7 (a.val : ℤ) % (m : ℤ) = 0) (t : ℤ) : (m : ℤ) ∣ Q7 t := by
  rw [Int.dvd_iff_emod_eq_zero, Q7_emod t (m : ℤ)]
  have h0 : 0 ≤ t % (m : ℤ) := Int.emod_nonneg t (by exact_mod_cast hm.ne')
  have hlt : t % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos t (by exact_mod_cast hm)
  let a : Fin m := ⟨(t % (m : ℤ)).toNat, by omega⟩
  have ha : (a.val : ℤ) = t % (m : ℤ) := by
    change (((t % (m : ℤ)).toNat : ℕ) : ℤ) = t % (m : ℤ)
    omega
  rw [← ha]
  exact hfin a

/-- Every product of 7 consecutive integers is divisible by `7! = 5040`. -/
theorem Q7_dvd_5040 (t : ℤ) : (5040 : ℤ) ∣ Q7 t := by
  have h16 : (16 : ℤ) ∣ Q7 t := Q7_dvd_of_fin (by decide) Q7_dvd_16_fin t
  have h9 : (9 : ℤ) ∣ Q7 t := Q7_dvd_of_fin (by decide) Q7_dvd_9_fin t
  have h5 : (5 : ℤ) ∣ Q7 t := Q7_dvd_of_fin (by decide) Q7_dvd_5_fin t
  have h7 : (7 : ℤ) ∣ Q7 t := Q7_dvd_of_fin (by decide) Q7_dvd_7_fin t
  have h144 : (144 : ℤ) ∣ Q7 t := by
    obtain ⟨a, ha⟩ := h16
    obtain ⟨b, hb⟩ := h9
    refine ⟨4 * b - 7 * a, ?_⟩
    linarith
  have h35 : (35 : ℤ) ∣ Q7 t := by
    obtain ⟨a, ha⟩ := h5
    obtain ⟨b, hb⟩ := h7
    refine ⟨3 * b - 2 * a, ?_⟩
    linarith
  obtain ⟨c, hc⟩ := h144
  obtain ⟨d, hd⟩ := h35
  refine ⟨9 * d - 37 * c, ?_⟩
  linarith

private lemma k7_mod11_fin :
    ∀ a b : Fin 11, Q7 (a.val : ℤ) % 11 = (25 * Q7 (b.val : ℤ)) % 11 →
      a.val ≠ 4 ∧ a.val ≠ 7 ∧ b.val ≠ 5 ∧ b.val ≠ 6 := by
  decide

/-- **Mod-11 Local Obstruction**:
Since `Q7 u mod 11 ∈ {0, 5, 6}` while `25 * Q7 v mod 11 ∈ {0, 5, 6}` (excluding `u ≡ 4, 7`
and `v ≡ 5, 6`), every solution to `Q7 u = 25 * Q7 v` satisfies `u % 11 ∉ {4, 7}` and
`v % 11 ∉ {5, 6}`. -/
theorem k7_mod_11_obstruction {u v : ℤ} (heq : Q7 u = 25 * Q7 v) :
    u % 11 ≠ 4 ∧ u % 11 ≠ 7 ∧ v % 11 ≠ 5 ∧ v % 11 ≠ 6 := by
  have hu0 : 0 ≤ u % 11 := Int.emod_nonneg u (by norm_num)
  have hult : u % 11 < 11 := Int.emod_lt_of_pos u (by norm_num)
  have hv0 : 0 ≤ v % 11 := Int.emod_nonneg v (by norm_num)
  have hvlt : v % 11 < 11 := Int.emod_lt_of_pos v (by norm_num)
  let a : Fin 11 := ⟨(u % 11).toNat, by omega⟩
  let b : Fin 11 := ⟨(v % 11).toNat, by omega⟩
  have ha : (a.val : ℤ) = u % 11 := by change (((u % 11).toNat : ℕ) : ℤ) = u % 11; omega
  have hb : (b.val : ℤ) = v % 11 := by change (((v % 11).toNat : ℕ) : ℤ) = v % 11; omega
  have hmod : Q7 (a.val : ℤ) % 11 = (25 * Q7 (b.val : ℤ)) % 11 := by
    rw [ha, hb, ← Q7_emod u 11, heq, Int.mul_emod, Q7_emod v 11, ← Int.mul_emod]
  obtain ⟨ha4, ha7, hb5, hb6⟩ := k7_mod11_fin a b hmod
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private lemma k7_mod13_fin :
    ∀ a b : Fin 13, Q7 (a.val : ℤ) % 13 = (25 * Q7 (b.val : ℤ)) % 13 →
      (Q7 (a.val : ℤ) % 13 = 0 ↔ Q7 (b.val : ℤ) % 13 = 0) := by
  decide

/-- **Mod-13 Local Congruence**:
Every solution to `Q7 u = 25 * Q7 v` satisfies `Q7 u % 13 = (25 * Q7 v) % 13`
and `13 ∣ Q7 u ↔ 13 ∣ Q7 v`. -/
theorem k7_mod_13_obstruction {u v : ℤ} (heq : Q7 u = 25 * Q7 v) :
    Q7 u % 13 = (25 * Q7 v) % 13 ∧ ((13 : ℤ) ∣ Q7 u ↔ (13 : ℤ) ∣ Q7 v) := by
  have hmod : Q7 u % 13 = (25 * Q7 v) % 13 := by rw [heq]
  have hu0 : 0 ≤ u % 13 := Int.emod_nonneg u (by norm_num)
  have hult : u % 13 < 13 := Int.emod_lt_of_pos u (by norm_num)
  have hv0 : 0 ≤ v % 13 := Int.emod_nonneg v (by norm_num)
  have hvlt : v % 13 < 13 := Int.emod_lt_of_pos v (by norm_num)
  let a : Fin 13 := ⟨(u % 13).toNat, by omega⟩
  let b : Fin 13 := ⟨(v % 13).toNat, by omega⟩
  have ha : (a.val : ℤ) = u % 13 := by change (((u % 13).toNat : ℕ) : ℤ) = u % 13; omega
  have hb : (b.val : ℤ) = v % 13 := by change (((v % 13).toNat : ℕ) : ℤ) = v % 13; omega
  have hmod_ab : Q7 (a.val : ℤ) % 13 = (25 * Q7 (b.val : ℤ)) % 13 := by
    rw [ha, hb, ← Q7_emod u 13, heq, Int.mul_emod, Q7_emod v 13, ← Int.mul_emod]
  have hiff := k7_mod13_fin a b hmod_ab
  refine ⟨hmod, ?_⟩
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Q7_emod u 13, Q7_emod v 13, ← ha, ← hb]
  exact hiff

private lemma k7_mod17_fin :
    ∀ a b : Fin 17, Q7 (a.val : ℤ) % 17 = (25 * Q7 (b.val : ℤ)) % 17 →
      (a.val ≠ 6 ∧ a.val ≠ 8 ∧ a.val ≠ 9 ∧ a.val ≠ 11) ∧
      (b.val ≠ 5 ∧ b.val ≠ 8 ∧ b.val ≠ 9 ∧ b.val ≠ 12) := by
  decide

/-- **Mod-17 Local Obstruction**:
Every solution to `Q7 u = 25 * Q7 v` satisfies `u % 17 ∉ {6, 8, 9, 11}` and
`v % 17 ∉ {5, 8, 9, 12}`. -/
theorem k7_mod_17_obstruction {u v : ℤ} (heq : Q7 u = 25 * Q7 v) :
    (u % 17 ≠ 6 ∧ u % 17 ≠ 8 ∧ u % 17 ≠ 9 ∧ u % 17 ≠ 11) ∧
    (v % 17 ≠ 5 ∧ v % 17 ≠ 8 ∧ v % 17 ≠ 9 ∧ v % 17 ≠ 12) := by
  have hu0 : 0 ≤ u % 17 := Int.emod_nonneg u (by norm_num)
  have hult : u % 17 < 17 := Int.emod_lt_of_pos u (by norm_num)
  have hv0 : 0 ≤ v % 17 := Int.emod_nonneg v (by norm_num)
  have hvlt : v % 17 < 17 := Int.emod_lt_of_pos v (by norm_num)
  let a : Fin 17 := ⟨(u % 17).toNat, by omega⟩
  let b : Fin 17 := ⟨(v % 17).toNat, by omega⟩
  have ha : (a.val : ℤ) = u % 17 := by change (((u % 17).toNat : ℕ) : ℤ) = u % 17; omega
  have hb : (b.val : ℤ) = v % 17 := by change (((v % 17).toNat : ℕ) : ℤ) = v % 17; omega
  have hmod : Q7 (a.val : ℤ) % 17 = (25 * Q7 (b.val : ℤ)) % 17 := by
    rw [ha, hb, ← Q7_emod u 17, heq, Int.mul_emod, Q7_emod v 17, ← Int.mul_emod]
  obtain ⟨⟨ha6, ha8, ha9, ha11⟩, ⟨hb5, hb8, hb9, hb12⟩⟩ := k7_mod17_fin a b hmod
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩

/-- **Combined Global Divisibility Law**:
Since `5040 ∣ Q7 v` (`7! = 5040`) and `Q7 u = 25 * Q7 v`, every `k = 7` solution satisfies
`126000 ∣ Q7 u`, `5040 ∣ Q7 v`, and `120960 ∣ (Q7 u - Q7 v)`. -/
theorem k7_global_divisibility {u v : ℤ} (heq : Q7 u = 25 * Q7 v) :
    (126000 : ℤ) ∣ Q7 u ∧ (5040 : ℤ) ∣ Q7 v ∧ (120960 : ℤ) ∣ (Q7 u - Q7 v) := by
  have h5040 : (5040 : ℤ) ∣ Q7 v := Q7_dvd_5040 v
  obtain ⟨k, hk⟩ := h5040
  refine ⟨⟨k, by linarith⟩, ⟨k, hk⟩, ⟨k, by linarith⟩⟩

/-! ## 4. Kernel-Checked Finite Exclusion for `0 ≤ n ≤ 500` -/

/-- Direct natural-number length-7 consecutive block product. -/
def blockProd7 (n : ℕ) : ℕ :=
  (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7)

theorem blockProd7_eq_Icc (n : ℕ) :
    blockProd7 n = ∏ i ∈ Finset.Icc 1 7, (n + i) :=
  (prod_Icc_seven n).symm

theorem blockProd7_mono {a b : ℕ} (h : a ≤ b) : blockProd7 a ≤ blockProd7 b := by
  unfold blockProd7
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    (by omega)) (by omega)) (by omega)) (by omega)

/-- Approximate `25^(1/7) * (n + 4) - 4` integer candidate for monotonicity bracketing. -/
def candM7 (n : ℕ) : ℕ :=
  (158382 * (n + 4)) / 100000 - 4

/-- Boolean check that `m0` strictly brackets `25 * blockProd7 n`. -/
def checkBracket7 (n m0 : ℕ) : Bool :=
  decide (blockProd7 m0 < 25 * blockProd7 n ∧ 25 * blockProd7 n < blockProd7 (m0 + 1))

/-- Boolean verifier for a single `n`, trying `candM7 n` and its immediate neighbors. -/
def checkN7 (n : ℕ) : Bool :=
  let m0 := candM7 n
  checkBracket7 n m0 || checkBracket7 n (m0 - 1) || checkBracket7 n (m0 + 1)

/-- Boolean range verifier for all `lo ≤ n ≤ hi`. -/
def checkRange7 (lo hi : ℕ) : Bool :=
  (List.range (hi - lo + 1)).all (fun d => checkN7 (lo + d))

private lemma checkBracket7_sound {n m0 : ℕ} (h : checkBracket7 n m0 = true) (m : ℕ) :
    blockProd7 m ≠ 25 * blockProd7 n := by
  unfold checkBracket7 at h
  rw [decide_eq_true_eq] at h
  intro heq
  by_cases hle : m ≤ m0
  · have hmono := blockProd7_mono hle
    omega
  · have hge : m0 + 1 ≤ m := by omega
    have hmono := blockProd7_mono hge
    omega

private lemma checkN7_sound {n : ℕ} (h : checkN7 n = true) (m : ℕ) :
    blockProd7 m ≠ 25 * blockProd7 n := by
  unfold checkN7 at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · exact checkBracket7_sound h1 m
  · exact checkBracket7_sound h2 m
  · exact checkBracket7_sound h3 m

private lemma checkRange7_sound {lo hi : ℕ} (h : checkRange7 lo hi = true)
    {n : ℕ} (hlo : lo ≤ n) (hhi : n ≤ hi) (m : ℕ) :
    blockProd7 m ≠ 25 * blockProd7 n := by
  unfold checkRange7 at h
  rw [List.all_eq_true] at h
  have hmem : n - lo ∈ List.range (hi - lo + 1) := List.mem_range.mpr (by omega)
  have hcn := h (n - lo) hmem
  have hadd : lo + (n - lo) = n := by omega
  rw [hadd] at hcn
  exact checkN7_sound hcn m

private theorem k7_chunk_0_99 : checkRange7 0 99 = true := by decide +kernel
private theorem k7_chunk_100_199 : checkRange7 100 199 = true := by decide +kernel
private theorem k7_chunk_200_299 : checkRange7 200 299 = true := by decide +kernel
private theorem k7_chunk_300_399 : checkRange7 300 399 = true := by decide +kernel
private theorem k7_chunk_400_500 : checkRange7 400 500 = true := by decide +kernel

/-- **Kernel-Verified Finite Exclusion (`0 ≤ n ≤ 500`, Unrestricted in `m`)**:
No `m : ℕ` and `0 ≤ n ≤ 500` satisfy `∏_{i=1}^7 (m + i) = 25 * ∏_{i=1}^7 (n + i)`. -/
theorem k7_no_sol_n_le_500 {m n : ℕ} (hn : n ≤ 500) :
    (∏ i ∈ Finset.Icc 1 7, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 7, (n + i)) := by
  rw [← blockProd7_eq_Icc m, ← blockProd7_eq_Icc n]
  by_cases h1 : n ≤ 99
  · exact checkRange7_sound k7_chunk_0_99 (Nat.zero_le n) h1 m
  · by_cases h2 : n ≤ 199
    · exact checkRange7_sound k7_chunk_100_199 (by omega) h2 m
    · by_cases h3 : n ≤ 299
      · exact checkRange7_sound k7_chunk_200_299 (by omega) h3 m
      · by_cases h4 : n ≤ 399
        · exact checkRange7_sound k7_chunk_300_399 (by omega) h4 m
        · exact checkRange7_sound k7_chunk_400_500 (by omega) hn m

/-- Every `k = 7` solution satisfies `501 ≤ n` and `505 ≤ v = n + 4`. -/
theorem k7_v_ge_505 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 7, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 7, (n + i))) :
    501 ≤ n ∧ (505 : ℤ) ≤ (n : ℤ) + 4 := by
  have hn501 : 501 ≤ n := by
    by_contra hlt
    exact k7_no_sol_n_le_500 (by omega) heq
  exact ⟨hn501, by omega⟩

/-! ## 5. Sharp Ratio Bounds Around `25^(1/7)` & Two-Sided Diophantine Sandwich -/

/-- **Unconditional Upper Bound `25 * v^7 - u^7 < 211 * v^5`**:
Derived from `Q7 u = 25 * Q7 v` and `v ≥ 505`. -/
private lemma k7_pow7_tight_up {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 7, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 7, (n + i))) :
    let u : ℤ := (m : ℤ) + 4
    let v : ℤ := (n : ℤ) + 4
    25 * v ^ 7 - u ^ 7 < 211 * v ^ 5 := by
  have hmn : n + 7 ≤ m := k7_gap_auto heq
  have ⟨_, hv505⟩ := k7_v_ge_505 heq
  set u : ℤ := (m : ℤ) + 4
  set v : ℤ := (n : ℤ) + 4
  have hQ : Q7 u = 25 * Q7 v := (k7_iff_centered m n).mp heq
  have hP : P_odd 3 u = 25 * P_odd 3 v := by
    rwa [← Q7_eq_P_odd_three, ← Q7_eq_P_odd_three]
  have huv : v < u := by omega
  have hu2v : u < 2 * v := odd_k_x_lt_two_y (r := 3) (by decide) (by omega) hP
  have hpoly : u ^ 7 - 14 * u ^ 5 + 49 * u ^ 3 - 36 * u =
      25 * (v ^ 7 - 14 * v ^ 5 + 49 * v ^ 3 - 36 * v) := by
    rwa [Q7_expanded, Q7_expanded] at hQ
  have hrel : 25 * v ^ 7 - u ^ 7 =
      14 * (25 * v ^ 5 - u ^ 5) - 49 * (25 * v ^ 3 - u ^ 3) + 36 * (25 * v - u) := by
    linarith
  have hv_pos : 0 < v := by omega
  have hu_pos : 0 < u := by omega
  have hv5_pos : 0 < v ^ 5 := pow_pos hv_pos 5
  have h_rough_up : 25 * v ^ 7 - u ^ 7 < 350 * v ^ 5 := by
    have hu5_pos : 0 < u ^ 5 := pow_pos hu_pos 5
    have h25v3_lt : u ^ 3 < 8 * v ^ 3 := by
      have : u ^ 3 < (2 * v) ^ 3 := pow_lt_pow_left₀ hu2v hu_pos.le (by decide)
      linarith [show (2 * v) ^ 3 = 8 * v ^ 3 by ring]
    have h49_pos : 0 < 49 * (25 * v ^ 3 - u ^ 3) := by
      have hv3_pos : 0 < v ^ 3 := pow_pos hv_pos 3
      nlinarith
    have hu4 : 505 ^ 4 ≤ u ^ 4 := by
      have hu2 : 505 ^ 2 ≤ u ^ 2 := by nlinarith
      nlinarith
    have hv5_big : 900 * v < 14 * u ^ 5 := by nlinarith
    linarith
  have h15838 : 15838 * v < 10000 * u := by
    by_contra hge
    have hle : 10000 * u ≤ 15838 * v := by omega
    have hpow : (10000 * u) ^ 7 ≤ (15838 * v) ^ 7 := pow_le_pow_left₀ (by omega) hle 7
    have hL : (10000 * u) ^ 7 = 10000 ^ 7 * u ^ 7 := by ring
    have hR : (15838 * v) ^ 7 = 15838 ^ 7 * v ^ 7 := by ring
    have hscale : 10000 ^ 7 * (25 * v ^ 7 - u ^ 7) < 10000 ^ 7 * (350 * v ^ 5) :=
      mul_lt_mul_of_pos_left h_rough_up (by norm_num)
    have hdiff_ge : (25 * 10000 ^ 7 - 15838 ^ 7) * v ^ 7 ≤
        10000 ^ 7 * (25 * v ^ 7 - u ^ 7) := by linarith
    have hv2 : (505 : ℤ) ^ 2 ≤ v ^ 2 := by nlinarith
    have hgap_pos : (0 : ℤ) < 25 * 10000 ^ 7 - 15838 ^ 7 := by norm_num
    have hcoeff : 350 * (10000 : ℤ) ^ 7 < (25 * 10000 ^ 7 - 15838 ^ 7) * 505 ^ 2 := by norm_num
    have hcoeff_v : 350 * (10000 : ℤ) ^ 7 < (25 * 10000 ^ 7 - 15838 ^ 7) * v ^ 2 := by
      have := mul_le_mul_of_nonneg_left hv2 (le_of_lt hgap_pos)
      linarith
    have hmul := mul_lt_mul_of_pos_right hcoeff_v hv5_pos
    have hv7 : v ^ 2 * v ^ 5 = v ^ 7 := by ring
    have hcontra : 10000 ^ 7 * (350 * v ^ 5) < 10000 ^ 7 * (350 * v ^ 5) :=
      calc 10000 ^ 7 * (350 * v ^ 5)
          = (350 * 10000 ^ 7) * v ^ 5 := by ring
        _ < ((25 * 10000 ^ 7 - 15838 ^ 7) * v ^ 2) * v ^ 5 := hmul
        _ = (25 * 10000 ^ 7 - 15838 ^ 7) * v ^ 7 := by rw [mul_assoc, hv7]
        _ < 10000 ^ 7 * (350 * v ^ 5) := by linarith
    exact lt_irrefl _ hcontra
  have hu5_lo : 99650 * 10000 ^ 4 * v ^ 5 < 10000 ^ 5 * u ^ 5 := by
    have hpow : (15838 * v) ^ 5 < (10000 * u) ^ 5 :=
      pow_lt_pow_left₀ h15838 (by omega) (by decide)
    have hL : (15838 * v) ^ 5 = 15838 ^ 5 * v ^ 5 := by ring
    have hR : (10000 * u) ^ 5 = 10000 ^ 5 * u ^ 5 := by ring
    have hnum : (99650 : ℤ) * 10000 ^ 4 < 15838 ^ 5 := by norm_num
    have hmul := mul_lt_mul_of_pos_right hnum hv5_pos
    linarith
  have h14_up : 14 * (25 * v ^ 5 - u ^ 5) < 211 * v ^ 5 := by
    have hnum : (14 : ℤ) * (25 * 10000 ^ 5 - 99650 * 10000 ^ 4) < 211 * 10000 ^ 5 := by norm_num
    have hmul := mul_lt_mul_of_pos_right hnum hv5_pos
    have h_eq : (10000 : ℤ) ^ 5 * (14 * (25 * v ^ 5 - u ^ 5)) =
        14 * (25 * (10000 : ℤ) ^ 5 * v ^ 5 - 10000 ^ 5 * u ^ 5) := by ring
    have h_lt : 14 * (25 * (10000 : ℤ) ^ 5 * v ^ 5 - 10000 ^ 5 * u ^ 5) <
        14 * (25 * (10000 : ℤ) ^ 5 - 99650 * 10000 ^ 4) * v ^ 5 := by
      have hsub : 99650 * (10000 : ℤ) ^ 4 * v ^ 5 < 10000 ^ 5 * u ^ 5 := hu5_lo
      nlinarith
    have h2 : (10000 : ℤ) ^ 5 * (14 * (25 * v ^ 5 - u ^ 5)) < (10000 : ℤ) ^ 5 * (211 * v ^ 5) := by
      linarith
    exact lt_of_mul_lt_mul_left h2 (by norm_num)
  have h36_err : 36 * (25 * v - u) < 49 * (25 * v ^ 3 - u ^ 3) := by
    have hu3_lt : u ^ 3 < 8 * v ^ 3 := by
      have : u ^ 3 < (2 * v) ^ 3 := pow_lt_pow_left₀ hu2v hu_pos.le (by decide)
      linarith [show (2 * v) ^ 3 = 8 * v ^ 3 by ring]
    have hv2 : (505 : ℤ) ^ 2 ≤ v ^ 2 := by nlinarith
    have h1 : 17 * v ^ 3 ≤ 25 * v ^ 3 - u ^ 3 := by linarith
    have h2 : 900 * v < 49 * (17 * v ^ 3) := by nlinarith
    linarith
  linarith

/-- **Unconditional Upper Bound `u^7 < 25 * v^7`**:
Derived from `Q7 u = 25 * Q7 v` and `v ≥ 505`. -/
private lemma k7_pow7_lt {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 7, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 7, (n + i))) :
    let u : ℤ := (m : ℤ) + 4
    let v : ℤ := (n : ℤ) + 4
    u ^ 7 < 25 * v ^ 7 := by
  have hmn : n + 7 ≤ m := k7_gap_auto heq
  have ⟨_, hv505⟩ := k7_v_ge_505 heq
  set u : ℤ := (m : ℤ) + 4
  set v : ℤ := (n : ℤ) + 4
  have hQ : Q7 u = 25 * Q7 v := (k7_iff_centered m n).mp heq
  have hP : P_odd 3 u = 25 * P_odd 3 v := by
    rwa [← Q7_eq_P_odd_three, ← Q7_eq_P_odd_three]
  have huv : v < u := by omega
  have hu2v : u < 2 * v := odd_k_x_lt_two_y (r := 3) (by decide) (by omega) hP
  have hpoly : u ^ 7 - 14 * u ^ 5 + 49 * u ^ 3 - 36 * u =
      25 * (v ^ 7 - 14 * v ^ 5 + 49 * v ^ 3 - 36 * v) := by
    rwa [Q7_expanded, Q7_expanded] at hQ
  have hrel : 25 * v ^ 7 - u ^ 7 =
      14 * (25 * v ^ 5 - u ^ 5) - 49 * (25 * v ^ 3 - u ^ 3) + 36 * (25 * v - u) := by
    linarith
  have hv_pos : 0 < v := by omega
  have hu_pos : 0 < u := by omega
  have hv5_pos : 0 < v ^ 5 := pow_pos hv_pos 5
  have hv3_pos : 0 < v ^ 3 := pow_pos hv_pos 3
  have hu_up_rough : 10 * u < 16 * v := by
    by_contra hge
    have hle : 16 * v ≤ 10 * u := by omega
    have hpow : (16 * v) ^ 7 ≤ (10 * u) ^ 7 := pow_le_pow_left₀ (by omega) hle 7
    have hL : (16 * v) ^ 7 = 16 ^ 7 * v ^ 7 := by ring
    have hR : (10 * u) ^ 7 = 10 ^ 7 * u ^ 7 := by ring
    have hneg : 10 ^ 7 * (25 * v ^ 7 - u ^ 7) ≤ (25 * 10 ^ 7 - 16 ^ 7) * v ^ 7 := by linarith
    have hu5_lt : u ^ 5 < 32 * v ^ 5 := by
      have : u ^ 5 < (2 * v) ^ 5 := pow_lt_pow_left₀ hu2v hu_pos.le (by decide)
      linarith [show (2 * v) ^ 5 = 32 * v ^ 5 by ring]
    have hu3_pos : 0 < u ^ 3 := pow_pos hu_pos 3
    have hlow_err : -98 * v ^ 5 - 49 * (25 * v ^ 3) < 25 * v ^ 7 - u ^ 7 := by nlinarith
    have hv2 : (505 : ℤ) ^ 2 ≤ v ^ 2 := by nlinarith
    have hbot : 10 ^ 7 * (-99 * v ^ 5) < 10 ^ 7 * (25 * v ^ 7 - u ^ 7) := by
      have h1 : 49 * (25 * v ^ 3) < v ^ 5 := by nlinarith
      linarith
    have htop : (25 * (10 : ℤ) ^ 7 - 16 ^ 7) * v ^ 7 < 10 ^ 7 * (-99 * v ^ 5) := by
      have hnum : (25 * (10 : ℤ) ^ 7 - 16 ^ 7) * 505 ^ 2 < 10 ^ 7 * (-99 : ℤ) := by norm_num
      have hgap : (25 * (10 : ℤ) ^ 7 - 16 ^ 7) < 0 := by norm_num
      have h1 : (25 * (10 : ℤ) ^ 7 - 16 ^ 7) * v ^ 2 ≤ (25 * 10 ^ 7 - 16 ^ 7) * 505 ^ 2 := by
        nlinarith
      have h2 := mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 hnum) hv5_pos
      have hv7 : v ^ 2 * v ^ 5 = v ^ 7 := by ring
      linarith
    linarith
  have hu5_lt : 10 ^ 5 * u ^ 5 < 16 ^ 5 * v ^ 5 := by
    have hpow : (10 * u) ^ 5 < (16 * v) ^ 5 :=
      pow_lt_pow_left₀ hu_up_rough (by omega) (by decide)
    have hL : (10 * u) ^ 5 = 10 ^ 5 * u ^ 5 := by ring
    have hR : (16 * v) ^ 5 = 16 ^ 5 * v ^ 5 := by ring
    linarith
  have h14_lo : 200 * v ^ 5 < 14 * (25 * v ^ 5 - u ^ 5) := by
    have hnum : 200 * (10 : ℤ) ^ 5 < 14 * (25 * 10 ^ 5 - 16 ^ 5) := by norm_num
    have hmul := mul_lt_mul_of_pos_right hnum hv5_pos
    have h_eq : (10 : ℤ) ^ 5 * (14 * (25 * v ^ 5 - u ^ 5)) =
        14 * (25 * 10 ^ 5 * v ^ 5 - 10 ^ 5 * u ^ 5) := by ring
    have h_gt : 14 * (25 * (10 : ℤ) ^ 5 - 16 ^ 5) * v ^ 5 <
        14 * (25 * 10 ^ 5 * v ^ 5 - 10 ^ 5 * u ^ 5) := by linarith
    have h2 : (10 : ℤ) ^ 5 * (200 * v ^ 5) < (10 : ℤ) ^ 5 * (14 * (25 * v ^ 5 - u ^ 5)) := by
      linarith
    exact lt_of_mul_lt_mul_left h2 (by norm_num)
  have hu3_pos : 0 < u ^ 3 := pow_pos hu_pos 3
  have hv2 : (505 : ℤ) ^ 2 ≤ v ^ 2 := by nlinarith
  have h1 : 49 * (25 * v ^ 3) < 200 * v ^ 5 := by nlinarith
  linarith

private lemma k7_pow7_bounds {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 7, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 7, (n + i))) :
    let u : ℤ := (m : ℤ) + 4
    let v : ℤ := (n : ℤ) + 4
    u ^ 7 < 25 * v ^ 7 ∧ 25 * v ^ 7 - u ^ 7 < 211 * v ^ 5 :=
  ⟨k7_pow7_lt heq, k7_pow7_tight_up heq⟩

/-- **Sharp Unconditional Upper Ratio Bound (`u / v < 1.583820`)**:
Directly from `u^7 < 25 * v^7` and `25 * 1000000^7 < 1583820^7`. -/
theorem k7_upper_ratio_sharp {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 7, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 7, (n + i))) :
    let u : ℤ := (m : ℤ) + 4
    let v : ℤ := (n : ℤ) + 4
    1000000 * u < 1583820 * v ∧ 10000 * u < 15839 * v := by
  have ⟨hu7, _⟩ := k7_pow7_bounds heq
  have ⟨_, hv505⟩ := k7_v_ge_505 heq
  set u : ℤ := (m : ℤ) + 4
  set v : ℤ := (n : ℤ) + 4
  have hv_pos : 0 < v := by omega
  have hsharp : 1000000 * u < 1583820 * v := by
    by_contra hge
    have hle : 1583820 * v ≤ 1000000 * u := by omega
    have hpow : (1583820 * v) ^ 7 ≤ (1000000 * u) ^ 7 :=
      pow_le_pow_left₀ (by omega) hle 7
    have hL : (1583820 * v) ^ 7 = 1583820 ^ 7 * v ^ 7 := by ring
    have hR : (1000000 * u) ^ 7 = 1000000 ^ 7 * u ^ 7 := by ring
    have hnum : (25 : ℤ) * 1000000 ^ 7 < 1583820 ^ 7 := by norm_num
    have hv7_pos : 0 < v ^ 7 := pow_pos hv_pos 7
    have hmul : (25 * 1000000 ^ 7) * v ^ 7 < 1583820 ^ 7 * v ^ 7 :=
      mul_lt_mul_of_pos_right hnum hv7_pos
    have hu7_lt : 1000000 ^ 7 * u ^ 7 < 1000000 ^ 7 * (25 * v ^ 7) :=
      mul_lt_mul_of_pos_left hu7 (by norm_num)
    linarith
  exact ⟨hsharp, by omega⟩

/-- **Sharp Lower Ratio Bound (`1.583811 < u / v`)**:
Combining `25 * v^7 - u^7 < 211 * v^5` with `v ≥ 505` (`k7_v_ge_505`)
forces `1583811 * v < 1000000 * u` (and `158381 * v < 100000 * u`). -/
theorem k7_lower_ratio_sharp {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 7, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 7, (n + i))) :
    let u : ℤ := (m : ℤ) + 4
    let v : ℤ := (n : ℤ) + 4
    1583811 * v < 1000000 * u ∧ 158381 * v < 100000 * u := by
  have ⟨_, hup⟩ := k7_pow7_bounds heq
  have ⟨_, hv505⟩ := k7_v_ge_505 heq
  set u : ℤ := (m : ℤ) + 4
  set v : ℤ := (n : ℤ) + 4
  have hv_pos : 0 < v := by omega
  have hu_pos : 0 < u := by omega
  have hsharp : 1583811 * v < 1000000 * u := by
    by_contra hge
    have hle : 1000000 * u ≤ 1583811 * v := by omega
    have hpow : (1000000 * u) ^ 7 ≤ (1583811 * v) ^ 7 :=
      pow_le_pow_left₀ (by omega) hle 7
    have hL : (1000000 * u) ^ 7 = 1000000 ^ 7 * u ^ 7 := by ring
    have hR : (1583811 * v) ^ 7 = 1583811 ^ 7 * v ^ 7 := by ring
    have hscale : 1000000 ^ 7 * (25 * v ^ 7 - u ^ 7) < 1000000 ^ 7 * (211 * v ^ 5) :=
      mul_lt_mul_of_pos_left hup (by norm_num)
    have hdiff_ge : (25 * 1000000 ^ 7 - 1583811 ^ 7) * v ^ 7 ≤
        1000000 ^ 7 * (25 * v ^ 7 - u ^ 7) := by linarith
    have hv2 : (505 : ℤ) ^ 2 ≤ v ^ 2 := by nlinarith
    have hgap_pos : (0 : ℤ) < 25 * 1000000 ^ 7 - 1583811 ^ 7 := by norm_num
    have hcoeff : 211 * (1000000 : ℤ) ^ 7 < (25 * 1000000 ^ 7 - 1583811 ^ 7) * 505 ^ 2 := by norm_num
    have hcoeff_v : 211 * (1000000 : ℤ) ^ 7 < (25 * 1000000 ^ 7 - 1583811 ^ 7) * v ^ 2 := by
      have := mul_le_mul_of_nonneg_left hv2 (le_of_lt hgap_pos)
      linarith
    have hv5_pos : 0 < v ^ 5 := pow_pos hv_pos 5
    have hmul := mul_lt_mul_of_pos_right hcoeff_v hv5_pos
    have hv7 : v ^ 2 * v ^ 5 = v ^ 7 := by ring
    have hcontra : 1000000 ^ 7 * (211 * v ^ 5) < 1000000 ^ 7 * (211 * v ^ 5) :=
      calc 1000000 ^ 7 * (211 * v ^ 5)
          = (211 * 1000000 ^ 7) * v ^ 5 := by ring
        _ < ((25 * 1000000 ^ 7 - 1583811 ^ 7) * v ^ 2) * v ^ 5 := hmul
        _ = (25 * 1000000 ^ 7 - 1583811 ^ 7) * v ^ 7 := by rw [mul_assoc, hv7]
        _ < 1000000 ^ 7 * (211 * v ^ 5) := by linarith
    exact lt_irrefl _ hcontra
  exact ⟨hsharp, by omega⟩

/-- **Two-Sided Diophantine Sandwich (`210 * v^5 < 25 * v^7 - u^7 < 211 * v^5`)**:
Pins `25 * v^7 - u^7` to within `1 * v^5` for every `k = 7` solution. -/
theorem k7_diophantine_sandwich {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 7, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 7, (n + i))) :
    let u : ℤ := (m : ℤ) + 4
    let v : ℤ := (n : ℤ) + 4
    210 * v ^ 5 < 25 * v ^ 7 - u ^ 7 ∧ 25 * v ^ 7 - u ^ 7 < 211 * v ^ 5 := by
  have ⟨_, hup⟩ := k7_pow7_bounds heq
  have ⟨_, hu_hi⟩ := k7_upper_ratio_sharp heq
  have ⟨_, hv505⟩ := k7_v_ge_505 heq
  set u : ℤ := (m : ℤ) + 4
  set v : ℤ := (n : ℤ) + 4
  have hQ : Q7 u = 25 * Q7 v := (k7_iff_centered m n).mp heq
  have hpoly : u ^ 7 - 14 * u ^ 5 + 49 * u ^ 3 - 36 * u =
      25 * (v ^ 7 - 14 * v ^ 5 + 49 * v ^ 3 - 36 * v) := by
    rwa [Q7_expanded, Q7_expanded] at hQ
  have hrel : 25 * v ^ 7 - u ^ 7 =
      14 * (25 * v ^ 5 - u ^ 5) - 49 * (25 * v ^ 3 - u ^ 3) + 36 * (25 * v - u) := by
    linarith
  have hv_pos : 0 < v := by omega
  have hu_pos : 0 < u := by omega
  have hu5_lt : 10000 ^ 5 * u ^ 5 < 15839 ^ 5 * v ^ 5 := by
    have hpow : (10000 * u) ^ 5 < (15839 * v) ^ 5 :=
      pow_lt_pow_left₀ hu_hi (by omega) (by decide)
    have hL : (10000 * u) ^ 5 = 10000 ^ 5 * u ^ 5 := by ring
    have hR : (15839 * v) ^ 5 = 15839 ^ 5 * v ^ 5 := by ring
    linarith
  have hv5_pos : 0 < v ^ 5 := pow_pos hv_pos 5
  have hu5_bound : 1000 * u ^ 5 < 9969 * v ^ 5 := by
    have hnum : (15839 : ℤ) ^ 5 * 1000 < 9969 * 10000 ^ 5 := by norm_num
    have hmul := mul_lt_mul_of_pos_right hnum hv5_pos
    linarith
  -- `14 * (25 - 9.969) = 210.434 > 210.4`
  have h14_lo : 2104 * v ^ 5 < 10 * (14 * (25 * v ^ 5 - u ^ 5)) := by linarith
  have h49_up : 49 * (25 * v ^ 3 - u ^ 3) < 1225 * v ^ 3 := by
    have hu3_pos : 0 < u ^ 3 := pow_pos hu_pos 3
    linarith
  have h36_pos : 0 < 36 * (25 * v - u) := by linarith
  have hv2 : (505 : ℤ) ^ 2 ≤ v ^ 2 := by nlinarith
  have hv3_pos : 0 < v ^ 3 := pow_pos hv_pos 3
  have herr_small : 10 * (49 * (25 * v ^ 3 - u ^ 3)) < 4 * v ^ 5 := by nlinarith
  have hlo : 210 * v ^ 5 < 25 * v ^ 7 - u ^ 7 := by linarith
  exact ⟨hlo, hup⟩

/-- **Rational Ratio Bounds Around `25^(1/7)`**:
For every `k = 7` solution (`u = m + 4`, `v = n + 4`):
1. `1583811 / 1000000 < u / v < 1583820 / 1000000` (and `158381 / 100000 < u / v < 15839 / 10000`);
2. `210 / v^2 < 25 - (u / v)^7 < 211 / v^2`. -/
theorem k7_ratio_bounds_rat {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 7, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 7, (n + i))) :
    let u : ℚ := (m : ℚ) + 4
    let v : ℚ := (n : ℚ) + 4
    (1583811 : ℚ) / 1000000 < u / v ∧ u / v < (1583820 : ℚ) / 1000000 ∧
    (210 : ℚ) / v ^ 2 < 25 - (u / v) ^ 7 ∧ 25 - (u / v) ^ 7 < (211 : ℚ) / v ^ 2 := by
  have ⟨hlo, _⟩ := k7_lower_ratio_sharp heq
  have ⟨hhi, _⟩ := k7_upper_ratio_sharp heq
  have ⟨hs_lo, hs_hi⟩ := k7_diophantine_sandwich heq
  set u : ℚ := (m : ℚ) + 4
  set v : ℚ := (n : ℚ) + 4
  have hv_pos : (0 : ℚ) < v := by positivity
  have hv_ne : v ≠ 0 := hv_pos.ne'
  have hv7_pos : (0 : ℚ) < v ^ 7 := pow_pos hv_pos 7
  have hv7_ne : v ^ 7 ≠ 0 := hv7_pos.ne'
  have hv5_ne : v ^ 5 ≠ 0 := pow_ne_zero 5 hv_ne
  have hlo_q : (1583811 : ℚ) * v < 1000000 * u := by
    have h : ((1583811 * ((n : ℤ) + 4) : ℤ) : ℚ) < ((1000000 * ((m : ℤ) + 4) : ℤ) : ℚ) :=
      Int.cast_lt.mpr hlo
    push_cast at h
    dsimp [u, v]
    linarith
  have hhi_q : (1000000 : ℚ) * u < 1583820 * v := by
    have h : ((1000000 * ((m : ℤ) + 4) : ℤ) : ℚ) < ((1583820 * ((n : ℤ) + 4) : ℤ) : ℚ) :=
      Int.cast_lt.mpr hhi
    push_cast at h
    dsimp [u, v]
    linarith
  have hs_lo_q : (210 : ℚ) * v ^ 5 < 25 * v ^ 7 - u ^ 7 := by
    have h : ((210 * ((n : ℤ) + 4) ^ 5 : ℤ) : ℚ) <
        ((25 * ((n : ℤ) + 4) ^ 7 - ((m : ℤ) + 4) ^ 7 : ℤ) : ℚ) :=
      Int.cast_lt.mpr hs_lo
    push_cast at h
    dsimp [u, v]
    linarith
  have hs_hi_q : 25 * v ^ 7 - u ^ 7 < (211 : ℚ) * v ^ 5 := by
    have h : ((25 * ((n : ℤ) + 4) ^ 7 - ((m : ℤ) + 4) ^ 7 : ℤ) : ℚ) <
        ((211 * ((n : ℤ) + 4) ^ 5 : ℤ) : ℚ) :=
      Int.cast_lt.mpr hs_hi
    push_cast at h
    dsimp [u, v]
    linarith
  have hrew : (25 : ℚ) - (u / v) ^ 7 = (25 * v ^ 7 - u ^ 7) / v ^ 7 := by
    rw [div_pow, sub_div, mul_div_cancel_right₀ _ hv7_ne]
  have hdiv_simp (c : ℚ) : (c * v ^ 5) / v ^ 7 = c / v ^ 2 := by
    have hvsplit : v ^ 7 = v ^ 2 * v ^ 5 := by ring
    rw [hvsplit, mul_div_mul_right _ _ hv5_ne]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) hv_pos]; linarith
  · rw [div_lt_div_iff₀ hv_pos (by norm_num)]; linarith
  · rw [hrew, ← hdiv_simp 210]
    exact div_lt_div_of_pos_right hs_lo_q hv7_pos
  · rw [hrew, ← hdiv_simp 211]
    exact div_lt_div_of_pos_right hs_hi_q hv7_pos

/-! ## 6. Master `k = 7` Reduction Theorem -/

/-- **Master Unconditional Reduction for Erdős #686 (`N = 25, k = 7`)**:
Every solution `(m, n)` to `∏_{i=1}^7 (m + i) = 25 * ∏_{i=1}^7 (n + i)` satisfies all of:
1. Automatic gap `n + 7 ≤ m`, small-`n` exclusion `501 ≤ n` (`505 ≤ v`, `800 ≤ u`);
2. Centered septic equation `Q7 u = 25 * Q7 v`;
3. Sharp ratio bounds `1583811 * v < 1000000 * u` and `1000000 * u < 1583820 * v` around `25^(1/7)`;
4. Two-sided Diophantine sandwich `210 * v^5 < 25 * v^7 - u^7 < 211 * v^5`;
5. Global divisibility `126000 ∣ Q7 u` and `5040 ∣ Q7 v`;
6. Local modular obstructions modulo `11`, `13`, and `17`;
7. `125 ∣ Q7 u` and existence of `i ∈ Icc 1 7` with `25 ∣ m + i`. -/
theorem k7_master_reduction {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 7, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 7, (n + i))) :
    let u : ℤ := (m : ℤ) + 4
    let v : ℤ := (n : ℤ) + 4
    n + 7 ≤ m ∧ 501 ≤ n ∧ 505 ≤ v ∧ 800 ≤ u ∧
    Q7 u = 25 * Q7 v ∧
    1583811 * v < 1000000 * u ∧ 1000000 * u < 1583820 * v ∧
    210 * v ^ 5 < 25 * v ^ 7 - u ^ 7 ∧ 25 * v ^ 7 - u ^ 7 < 211 * v ^ 5 ∧
    (126000 : ℤ) ∣ Q7 u ∧ (5040 : ℤ) ∣ Q7 v ∧
    (u % 11 ≠ 4 ∧ u % 11 ≠ 7 ∧ v % 11 ≠ 5 ∧ v % 11 ≠ 6) ∧
    (Q7 u % 13 = (25 * Q7 v) % 13 ∧ ((13 : ℤ) ∣ Q7 u ↔ (13 : ℤ) ∣ Q7 v)) ∧
    ((u % 17 ≠ 6 ∧ u % 17 ≠ 8 ∧ u % 17 ≠ 9 ∧ u % 17 ≠ 11) ∧
      (v % 17 ≠ 5 ∧ v % 17 ≠ 8 ∧ v % 17 ≠ 9 ∧ v % 17 ≠ 12)) ∧
    ((125 : ℤ) ∣ Q7 u ∧ ∃ i ∈ Finset.Icc 1 7, 25 ∣ m + i) := by
  have hmn := k7_gap_auto heq
  have ⟨hn501, hv505⟩ := k7_v_ge_505 heq
  have hQ := (k7_iff_centered m n).mp heq
  have ⟨hlo, _⟩ := k7_lower_ratio_sharp heq
  have ⟨hhi, _⟩ := k7_upper_ratio_sharp heq
  have ⟨hs_lo, hs_hi⟩ := k7_diophantine_sandwich heq
  have ⟨h126000, h5040, _⟩ := k7_global_divisibility hQ
  have ⟨h125, h25m, _, _, _, _⟩ := k7_five_adic_centered heq
  have h11 := k7_mod_11_obstruction hQ
  have h13 := k7_mod_13_obstruction hQ
  have h17 := k7_mod_17_obstruction hQ
  have hu800 : (800 : ℤ) ≤ (m : ℤ) + 4 := by omega
  exact ⟨hmn, hn501, hv505, hu800, hQ, hlo, hhi, hs_lo, hs_hi, h126000, h5040,
    h11, h13, h17, ⟨h125, h25m⟩⟩

end Contribution.Erdos686SevenReductionTwentyFive
