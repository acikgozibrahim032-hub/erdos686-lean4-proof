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
# Erdős Problem #686 (`N = 25, k = 5`): Centered Quintic Reduction, Sharp Ratio Bounds, Modular Obstructions & Small-`n` Exclusion

Builds directly on `proofs/general_odd_k.lean` (`Contribution.Erdos686GeneralOddKTwentyFive`)
to establish the full structural, `5`-adic, modular, analytic-ratio, and finite-exclusion
reduction for the length-5 case of Erdős Problem #686 (`N = 25`):
  `∏ i ∈ Finset.Icc 1 5, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 5, (n + i)`.

## Main Results
1. **Centered Quintic Equation (`Q5`):**
   * `Q5 t := t * (t ^ 2 - 1) * (t ^ 2 - 4)` satisfies `Q5 t = P_odd 2 t = t ^ 5 - 5 * t ^ 3 + 4 * t`.
   * `k5_iff_centered`, `k5_prod_iff_centered`, `k5_rat_iff_Icc`: Exact equivalences between the
     product / rational-quotient equations and `u * (u ^ 2 - 1) * (u ^ 2 - 4) = 25 * (v * (v ^ 2 - 1) * (v ^ 2 - 4))`
     at `u = m + 3`, `v = n + 3`.
2. **`5`-adic & `125`-Divisibility Reduction (Reusing `general_odd_k.lean`):**
   * `k5_five_adic_centered`: Reuses `k5_five_adic_structure` to prove `125 ∣ Q5 u`,
     `u % 125 ∈ {0, 1, 2, 123, 124}`, `120 ≤ m`, `123 ≤ u`, `59 ≤ n`, and `62 ≤ v`.
   * `k5_gap_auto`: Unconditional automatic gap `n + 5 ≤ m` for every `k = 5` solution.
3. **Local Modular Obstructions:**
   * `Q5_dvd_120`: `120 ∣ Q5 t` for all `t : ℤ`.
   * `k5_mod_7_obstruction`: Every solution satisfies `7 ∣ Q5 u`, `7 ∣ Q5 v`, `u % 7 ∉ {3, 4}`,
     and `v % 7 ∉ {3, 4}`.
   * `k5_mod_11_obstruction`: Every solution satisfies `11 ∣ Q5 u`, `11 ∣ Q5 v`,
     `u % 11 ∈ {0, 1, 2, 9, 10}`, and `v % 11 ∈ {0, 1, 2, 9, 10}`.
   * `k5_global_divisibility`: Every solution satisfies `231000 ∣ Q5 u` and `9240 ∣ Q5 v`.
4. **Kernel-Checked Finite Exclusion (`0 ≤ n ≤ 500`):**
   * `k5_no_sol_n_le_500`: Unrestricted exclusion of all `0 ≤ n ≤ 500` and all `m : ℕ` via
     monotonicity bracketing and chunked `decide +kernel`.
   * `k5_v_ge_504`: Every solution satisfies `501 ≤ n` and `504 ≤ v`.
5. **Sharp Ratio Bounds Around `25^(1/5)` & Two-Sided Diophantine Sandwich:**
   * `k5_upper_ratio_sharp`: `1000000 * u < 1903654 * v` (and `10000 * u < 19037 * v`).
   * `k5_lower_ratio_sharp`: `190364 * v < 100000 * u` (and `19036 * v < 10000 * u`).
   * `k5_diophantine_sandwich`: `90 * v ^ 3 < 25 * v ^ 5 - u ^ 5 < 91 * v ^ 3`.
   * `k5_ratio_bounds_rat`: Rational form around `25^(1/5) ≈ 1.9036539...`.
6. **Master Reduction Theorem (`k5_master_reduction`):**
   * Bundles all unconditional `k = 5` constraints into a single theorem.
-/

namespace Contribution.Erdos686FiveReductionTwentyFive

open Finset
open Contribution.Erdos686GeneralOddKTwentyFive

/-! ## 1. Centered Quintic Polynomial `Q5` & Exact Equivalences -/

/-- Centered quintic polynomial `Q5(t) = t * (t^2 - 1) * (t^2 - 4)`. -/
def Q5 (t : ℤ) : ℤ :=
  t * (t ^ 2 - 1) * (t ^ 2 - 4)

/-- `Q5 t` coincides with `P_odd 2 t` from `proofs/general_odd_k.lean`. -/
theorem Q5_eq_P_odd_two (t : ℤ) : Q5 t = P_odd 2 t := by
  rw [P_odd_two_eq]
  unfold Q5
  ring

/-- Expanded form `Q5 t = t^5 - 5 * t^3 + 4 * t`. -/
theorem Q5_expanded (t : ℤ) : Q5 t = t ^ 5 - 5 * t ^ 3 + 4 * t := by
  unfold Q5
  ring

/-- Consecutive-factor form `Q5 t = (t - 2) * (t - 1) * t * (t + 1) * (t + 2)`. -/
theorem Q5_factored (t : ℤ) :
    Q5 t = (t - 2) * (t - 1) * t * (t + 1) * (t + 2) := by
  unfold Q5
  ring

/-- Odd symmetry `Q5 (-t) = -Q5 t`. -/
theorem Q5_neg (t : ℤ) : Q5 (-t) = -Q5 t := by
  unfold Q5
  ring

/-- Explicit expansion of `∏ i ∈ Finset.Icc 1 5, (a + i)`. -/
theorem prod_Icc_five (a : ℕ) :
    ∏ i ∈ Finset.Icc 1 5, (a + i) =
      (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) := by
  simp only [Finset.prod_Icc_succ_top (by decide : 1 ≤ 5),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 4),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.prod_singleton]

/-- **Exact Centered Quintic Equivalence (`Finset.Icc 1 5` form)**:
`∏_{i=1}^5 (m + i) = 25 * ∏_{i=1}^5 (n + i)` iff `Q5 (m + 3) = 25 * Q5 (n + 3)`. -/
theorem k5_iff_centered (m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 5, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 5, (n + i)) ↔
      Q5 ((m : ℤ) + 3) = 25 * Q5 ((n : ℤ) + 3) := by
  rw [odd_k_iff_P_odd 2 m n, Q5_eq_P_odd_two, Q5_eq_P_odd_two]
  have hm : (m : ℤ) + (2 : ℕ) + 1 = (m : ℤ) + 3 := by push_cast; ring
  have hn : (n : ℤ) + (2 : ℕ) + 1 = (n : ℤ) + 3 := by push_cast; ring
  rw [hm, hn]

/-- **Exact Centered Quintic Equivalence (explicit product form)**:
`(m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) = 25 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))`
iff `u * (u^2 - 1) * (u^2 - 4) = 25 * (v * (v^2 - 1) * (v^2 - 4))` with `u = m + 3`, `v = n + 3`. -/
theorem k5_prod_iff_centered (m n : ℕ) :
    ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) =
        25 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))) ↔
      let u : ℤ := (m : ℤ) + 3
      let v : ℤ := (n : ℤ) + 3
      u * (u ^ 2 - 1) * (u ^ 2 - 4) = 25 * (v * (v ^ 2 - 1) * (v ^ 2 - 4)) := by
  rw [← prod_Icc_five m, ← prod_Icc_five n, k5_iff_centered]
  rfl

/-- Rational-quotient equivalence matching `Erdos686.erdos_686.variants.twenty_five` for `k = 5`. -/
theorem k5_rat_iff_Icc (m n : ℕ) :
    ((25 : ℚ) = (∏ i ∈ Finset.Icc 1 5, (m + i)) / (∏ i ∈ Finset.Icc 1 5, (n + i))) ↔
      ∏ i ∈ Finset.Icc 1 5, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 5, (n + i) := by
  have hden_pos : (0 : ℚ) < ((∏ i ∈ Finset.Icc 1 5, (n + i) : ℕ) : ℚ) := by
    rw [prod_Icc_five]
    push_cast
    positivity
  have hden_ne : ((∏ i ∈ Finset.Icc 1 5, (n + i) : ℕ) : ℚ) ≠ 0 := hden_pos.ne'
  constructor
  · intro h
    have hmul : (25 : ℚ) * ((∏ i ∈ Finset.Icc 1 5, (n + i) : ℕ) : ℚ) =
        ((∏ i ∈ Finset.Icc 1 5, (m + i) : ℕ) : ℚ) := (eq_div_iff hden_ne).mp h
    exact_mod_cast hmul.symm
  · intro h
    have hq : ((∏ i ∈ Finset.Icc 1 5, (m + i) : ℕ) : ℚ) =
        25 * ((∏ i ∈ Finset.Icc 1 5, (n + i) : ℕ) : ℚ) := by exact_mod_cast h
    exact (eq_div_iff hden_ne).mpr hq.symm

/-! ## 2. `5`-adic & `125`-Divisibility Reduction (Reusing `general_odd_k.lean`) -/

/-- **Centered `125`-Divisibility & Immediate Lower-Bound Reduction**:
Reusing `k5_five_adic_structure` and `odd_k_x_lt_two_y` from `proofs/general_odd_k.lean`,
every `k = 5` solution satisfies:
1. `125 ∣ Q5 (m + 3)`;
2. `((m : ℤ) + 3) % 125 ∈ {0, 1, 2, 123, 124}`;
3. `120 ≤ m` (`123 ≤ u`) and `59 ≤ n` (`62 ≤ v`). -/
theorem k5_five_adic_centered {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i))) :
    let u : ℤ := (m : ℤ) + 3
    let v : ℤ := (n : ℤ) + 3
    125 ∣ Q5 u ∧
    (u % 125 = 0 ∨ u % 125 = 1 ∨ u % 125 = 2 ∨ u % 125 = 123 ∨ u % 125 = 124) ∧
    120 ≤ m ∧ 123 ≤ u ∧ 59 ≤ n ∧ 62 ≤ v := by
  obtain ⟨im, him, _, _, _, _, _, _, _, _, _, _, _, h125⟩ := k5_five_adic_structure heq
  rw [Finset.mem_Icc] at him
  set u : ℤ := (m : ℤ) + 3
  set v : ℤ := (n : ℤ) + 3
  have h125z : (125 : ℤ) ∣ ((m : ℤ) + (im : ℤ)) := by exact_mod_cast h125
  have hcases : im = 1 ∨ im = 2 ∨ im = 3 ∨ im = 4 ∨ im = 5 := by omega
  have hdvd_Q5 : (125 : ℤ) ∣ Q5 u := by
    rw [Q5_factored]
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · have hu2 : u - 2 = (m : ℤ) + (1 : ℕ) := by dsimp [u]; ring
      rw [hu2]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h125z _) _) _) _
    · have hu1 : u - 1 = (m : ℤ) + (2 : ℕ) := by dsimp [u]; ring
      rw [hu1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h125z _) _) _) _
    · have hu0 : u = (m : ℤ) + (3 : ℕ) := rfl
      rw [hu0]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h125z _) _) _
    · have hu1 : u + 1 = (m : ℤ) + (4 : ℕ) := by dsimp [u]; ring
      rw [hu1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h125z _) _
    · have hu2 : u + 2 = (m : ℤ) + (5 : ℕ) := by dsimp [u]; ring
      rw [hu2]; exact dvd_mul_of_dvd_right h125z _
  have hmod125 : u % 125 = 0 ∨ u % 125 = 1 ∨ u % 125 = 2 ∨ u % 125 = 123 ∨ u % 125 = 124 := by
    obtain ⟨c, hc⟩ := h125z
    omega
  have hm120 : 120 ≤ m := by
    obtain ⟨c, hc⟩ := h125
    have hcpos : 1 ≤ c := by omega
    omega
  have hu123 : 123 ≤ u := by omega
  have hP : P_odd 2 u = 25 * P_odd 2 v := by
    rw [← Q5_eq_P_odd_two, ← Q5_eq_P_odd_two]
    exact (k5_iff_centered m n).mp heq
  have hu_lt_2v : u < 2 * v := odd_k_x_lt_two_y (r := 2) le_rfl (by omega) hP
  have hv62 : 62 ≤ v := by omega
  have hn59 : 59 ≤ n := by omega
  exact ⟨hdvd_Q5, hmod125, hm120, hu123, hn59, hv62⟩

/-- **Unconditional Automatic Gap (`n + 5 ≤ m`)**:
Every solution `(m, n)` to the `k = 5` product equation automatically satisfies `n + 5 ≤ m`. -/
theorem k5_gap_auto {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i))) :
    n + 5 ≤ m := by
  have ⟨_, _, _, _, _, hv62⟩ := k5_five_adic_centered heq
  set u : ℤ := (m : ℤ) + 3
  set v : ℤ := (n : ℤ) + 3
  have hQ : Q5 u = 25 * Q5 v := (k5_iff_centered m n).mp heq
  by_contra hlt
  have huv : u ≤ v + 4 := by omega
  have hQu_le : Q5 u ≤ Q5 (v + 4) := by
    rw [Q5_eq_P_odd_two, Q5_eq_P_odd_two]
    rcases eq_or_lt_of_le huv with h_eq | h_lt
    · rw [h_eq]
    · exact le_of_lt (P_odd_strictMono (r := 2) (by omega) h_lt)
  have hQ_upper : Q5 (v + 4) ≤ (v + 4) ^ 5 := by
    rw [Q5_eq_P_odd_two]
    exact P_odd_le_pow (r := 2) (by omega)
  have hQ_lower : (v - 2) ^ 5 ≤ Q5 v := by
    rw [Q5_factored]
    have hv2 : 0 ≤ v - 2 := by omega
    have h1 : (v - 2) * (v - 2) ≤ (v - 2) * (v - 1) := by nlinarith
    have h2 : (v - 2) ^ 2 * (v - 2) ≤ (v - 2) * (v - 1) * v := by nlinarith
    have h3 : (v - 2) ^ 3 * (v - 2) ≤ (v - 2) * (v - 1) * v * (v + 1) := by nlinarith
    have h4 : (v - 2) ^ 4 * (v - 2) ≤ (v - 2) * (v - 1) * v * (v + 1) * (v + 2) := by nlinarith
    linarith [show (v - 2) ^ 5 = (v - 2) ^ 4 * (v - 2) by ring]
  have hlin : 2 * (v + 4) ≤ 3 * (v - 2) := by omega
  have hpow : (2 * (v + 4)) ^ 5 ≤ (3 * (v - 2)) ^ 5 :=
    pow_le_pow_left₀ (by omega) hlin 5
  have h32 : 32 * (v + 4) ^ 5 ≤ 243 * (v - 2) ^ 5 := by
    have hL : (2 * (v + 4)) ^ 5 = 32 * (v + 4) ^ 5 := by ring
    have hR : (3 * (v - 2)) ^ 5 = 243 * (v - 2) ^ 5 := by ring
    linarith
  have hv2_pos : 0 < (v - 2) ^ 5 := pow_pos (by omega) 5
  linarith

/-! ## 3. Local Modular Obstructions -/

private lemma Q5_sub_dvd (a b : ℤ) : (a - b) ∣ (Q5 a - Q5 b) := by
  refine ⟨a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4
    - 5 * (a ^ 2 + a * b + b ^ 2) + 4, ?_⟩
  unfold Q5
  ring

private lemma Q5_emod (t m : ℤ) : Q5 t % m = Q5 (t % m) % m := by
  have hdvd : m ∣ (t - t % m) := by
    refine ⟨t / m, ?_⟩
    have h := Int.mul_ediv_add_emod t m
    linarith
  obtain ⟨c, hc⟩ := dvd_trans hdvd (Q5_sub_dvd t (t % m))
  have hEq : Q5 t = Q5 (t % m) + m * c := by linarith
  rw [hEq, Int.add_mul_emod_self_left]

private lemma Q5_dvd_120_fin : ∀ a : Fin 120, Q5 (a.val : ℤ) % 120 = 0 := by
  decide

/-- Every product of 5 consecutive integers is divisible by `5! = 120`. -/
theorem Q5_dvd_120 (t : ℤ) : (120 : ℤ) ∣ Q5 t := by
  rw [Int.dvd_iff_emod_eq_zero, Q5_emod t 120]
  have h0 : 0 ≤ t % 120 := Int.emod_nonneg t (by norm_num)
  have hlt : t % 120 < 120 := Int.emod_lt_of_pos t (by norm_num)
  let a : Fin 120 := ⟨(t % 120).toNat, by omega⟩
  have ha : (a.val : ℤ) = t % 120 := by
    change (((t % 120).toNat : ℕ) : ℤ) = t % 120
    omega
  rw [← ha]
  exact Q5_dvd_120_fin a

private lemma k5_mod7_fin :
    ∀ a b : Fin 7, Q5 (a.val : ℤ) % 7 = (25 * Q5 (b.val : ℤ)) % 7 →
      Q5 (a.val : ℤ) % 7 = 0 ∧ Q5 (b.val : ℤ) % 7 = 0 ∧
      a.val ≠ 3 ∧ a.val ≠ 4 ∧ b.val ≠ 3 ∧ b.val ≠ 4 := by
  decide

/-- **Mod-7 Local Obstruction**:
Since `Q5 t mod 7 ∈ {0, 1, 6}` while `25 * Q5 v mod 7 ∈ {0, 3, 4}`, every solution to
`Q5 u = 25 * Q5 v` satisfies `7 ∣ Q5 u`, `7 ∣ Q5 v`, `u % 7 ∉ {3, 4}`, and `v % 7 ∉ {3, 4}`. -/
theorem k5_mod_7_obstruction {u v : ℤ} (heq : Q5 u = 25 * Q5 v) :
    (7 : ℤ) ∣ Q5 u ∧ (7 : ℤ) ∣ Q5 v ∧
    u % 7 ≠ 3 ∧ u % 7 ≠ 4 ∧ v % 7 ≠ 3 ∧ v % 7 ≠ 4 := by
  have hu0 : 0 ≤ u % 7 := Int.emod_nonneg u (by norm_num)
  have hult : u % 7 < 7 := Int.emod_lt_of_pos u (by norm_num)
  have hv0 : 0 ≤ v % 7 := Int.emod_nonneg v (by norm_num)
  have hvlt : v % 7 < 7 := Int.emod_lt_of_pos v (by norm_num)
  let a : Fin 7 := ⟨(u % 7).toNat, by omega⟩
  let b : Fin 7 := ⟨(v % 7).toNat, by omega⟩
  have ha : (a.val : ℤ) = u % 7 := by change (((u % 7).toNat : ℕ) : ℤ) = u % 7; omega
  have hb : (b.val : ℤ) = v % 7 := by change (((v % 7).toNat : ℕ) : ℤ) = v % 7; omega
  have hmod : Q5 (a.val : ℤ) % 7 = (25 * Q5 (b.val : ℤ)) % 7 := by
    rw [ha, hb, ← Q5_emod u 7, heq, Int.mul_emod, Q5_emod v 7, ← Int.mul_emod]
  obtain ⟨hQa, hQb, ha3, ha4, hb3, hb4⟩ := k5_mod7_fin a b hmod
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Int.dvd_iff_emod_eq_zero, Q5_emod u 7, ← ha]; exact hQa
  · rw [Int.dvd_iff_emod_eq_zero, Q5_emod v 7, ← hb]; exact hQb
  · omega
  · omega
  · omega
  · omega

private lemma k5_mod11_fin :
    ∀ a b : Fin 11, Q5 (a.val : ℤ) % 11 = (25 * Q5 (b.val : ℤ)) % 11 →
      Q5 (a.val : ℤ) % 11 = 0 ∧ Q5 (b.val : ℤ) % 11 = 0 ∧
      (a.val ≤ 2 ∨ 9 ≤ a.val) ∧ (b.val ≤ 2 ∨ 9 ≤ b.val) := by
  decide

/-- **Mod-11 Local Obstruction**:
Since `Q5 t mod 11 ∈ {0, 1, 5, 6, 10}` while `25 * Q5 v mod 11 ∈ {0, 3, 4, 7, 8}`, every solution
to `Q5 u = 25 * Q5 v` satisfies `11 ∣ Q5 u`, `11 ∣ Q5 v`, `u % 11 ∈ {0, 1, 2, 9, 10}`, and
`v % 11 ∈ {0, 1, 2, 9, 10}`. -/
theorem k5_mod_11_obstruction {u v : ℤ} (heq : Q5 u = 25 * Q5 v) :
    (11 : ℤ) ∣ Q5 u ∧ (11 : ℤ) ∣ Q5 v ∧
    (u % 11 ≤ 2 ∨ 9 ≤ u % 11) ∧ (v % 11 ≤ 2 ∨ 9 ≤ v % 11) := by
  have hu0 : 0 ≤ u % 11 := Int.emod_nonneg u (by norm_num)
  have hult : u % 11 < 11 := Int.emod_lt_of_pos u (by norm_num)
  have hv0 : 0 ≤ v % 11 := Int.emod_nonneg v (by norm_num)
  have hvlt : v % 11 < 11 := Int.emod_lt_of_pos v (by norm_num)
  let a : Fin 11 := ⟨(u % 11).toNat, by omega⟩
  let b : Fin 11 := ⟨(v % 11).toNat, by omega⟩
  have ha : (a.val : ℤ) = u % 11 := by change (((u % 11).toNat : ℕ) : ℤ) = u % 11; omega
  have hb : (b.val : ℤ) = v % 11 := by change (((v % 11).toNat : ℕ) : ℤ) = v % 11; omega
  have hmod : Q5 (a.val : ℤ) % 11 = (25 * Q5 (b.val : ℤ)) % 11 := by
    rw [ha, hb, ← Q5_emod u 11, heq, Int.mul_emod, Q5_emod v 11, ← Int.mul_emod]
  obtain ⟨hQa, hQb, ha_rng, hb_rng⟩ := k5_mod11_fin a b hmod
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Int.dvd_iff_emod_eq_zero, Q5_emod u 11, ← ha]; exact hQa
  · rw [Int.dvd_iff_emod_eq_zero, Q5_emod v 11, ← hb]; exact hQb
  · omega
  · omega

/-- **Combined Global Divisibility Law**:
Combining `120 ∣ Q5 v`, `7 ∣ Q5 v`, and `11 ∣ Q5 v` yields `9240 ∣ Q5 v` and `231000 ∣ Q5 u`
(as well as `221760 ∣ Q5 u - Q5 v`) for every `k = 5` solution. -/
theorem k5_global_divisibility {u v : ℤ} (heq : Q5 u = 25 * Q5 v) :
    (231000 : ℤ) ∣ Q5 u ∧ (9240 : ℤ) ∣ Q5 v ∧ (221760 : ℤ) ∣ (Q5 u - Q5 v) := by
  have h120 : (120 : ℤ) ∣ Q5 v := Q5_dvd_120 v
  have ⟨_, h7, _, _, _, _⟩ := k5_mod_7_obstruction heq
  have ⟨_, h11, _, _⟩ := k5_mod_11_obstruction heq
  have h77 : (77 : ℤ) ∣ Q5 v := by
    obtain ⟨b, hb⟩ := h7
    obtain ⟨c, hc⟩ := h11
    refine ⟨2 * b - 3 * c, ?_⟩
    linarith
  have h9240 : (9240 : ℤ) ∣ Q5 v := by
    obtain ⟨a, ha⟩ := h120
    obtain ⟨d, hd⟩ := h77
    refine ⟨53 * a - 34 * d, ?_⟩
    linarith
  obtain ⟨k, hk⟩ := h9240
  refine ⟨⟨k, by linarith⟩, ⟨k, hk⟩, ⟨k, by linarith⟩⟩

/-! ## 4. Kernel-Checked Finite Exclusion for `0 ≤ n ≤ 500` -/

/-- Direct natural-number length-5 consecutive block product. -/
def blockProd5 (n : ℕ) : ℕ :=
  (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)

theorem blockProd5_eq_Icc (n : ℕ) :
    blockProd5 n = ∏ i ∈ Finset.Icc 1 5, (n + i) :=
  (prod_Icc_five n).symm

theorem blockProd5_mono {a b : ℕ} (h : a ≤ b) : blockProd5 a ≤ blockProd5 b := by
  unfold blockProd5
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (by omega) (by omega)) (by omega)) (by omega)) (by omega)

theorem blockProd5_strictMono {a b : ℕ} (h : a < b) : blockProd5 a < blockProd5 b := by
  unfold blockProd5
  have h1 : a + 1 < b + 1 := by omega
  have h2 : (a + 1) * (a + 2) < (b + 1) * (b + 2) :=
    Nat.mul_lt_mul_of_lt_of_le h1 (by omega) (by omega)
  have h3 : (a + 1) * (a + 2) * (a + 3) < (b + 1) * (b + 2) * (b + 3) :=
    Nat.mul_lt_mul_of_lt_of_le h2 (by omega) (by omega)
  have h4 : (a + 1) * (a + 2) * (a + 3) * (a + 4) < (b + 1) * (b + 2) * (b + 3) * (b + 4) :=
    Nat.mul_lt_mul_of_lt_of_le h3 (by omega) (by omega)
  exact Nat.mul_lt_mul_of_lt_of_le h4 (by omega) (by omega)

/-- Approximate `25^(1/5) * (n + 3) - 3` integer candidate for monotonicity bracketing. -/
def candM (n : ℕ) : ℕ :=
  (190365 * (n + 3)) / 100000 - 3

/-- Boolean check that `m0` strictly brackets `25 * blockProd5 n`. -/
def checkBracket (n m0 : ℕ) : Bool :=
  decide (blockProd5 m0 < 25 * blockProd5 n ∧ 25 * blockProd5 n < blockProd5 (m0 + 1))

/-- Boolean verifier for a single `n`, trying `candM n` and its immediate neighbors. -/
def checkN (n : ℕ) : Bool :=
  let m0 := candM n
  checkBracket n m0 || checkBracket n (m0 - 1) || checkBracket n (m0 + 1)

/-- Boolean range verifier for all `lo ≤ n ≤ hi`. -/
def checkRange (lo hi : ℕ) : Bool :=
  (List.range (hi - lo + 1)).all (fun d => checkN (lo + d))

private lemma checkBracket_sound {n m0 : ℕ} (h : checkBracket n m0 = true) (m : ℕ) :
    blockProd5 m ≠ 25 * blockProd5 n := by
  unfold checkBracket at h
  rw [decide_eq_true_eq] at h
  intro heq
  by_cases hle : m ≤ m0
  · have hmono := blockProd5_mono hle
    omega
  · have hge : m0 + 1 ≤ m := by omega
    have hmono := blockProd5_mono hge
    omega

private lemma checkN_sound {n : ℕ} (h : checkN n = true) (m : ℕ) :
    blockProd5 m ≠ 25 * blockProd5 n := by
  unfold checkN at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · exact checkBracket_sound h1 m
  · exact checkBracket_sound h2 m
  · exact checkBracket_sound h3 m

private lemma checkRange_sound {lo hi : ℕ} (h : checkRange lo hi = true)
    {n : ℕ} (hlo : lo ≤ n) (hhi : n ≤ hi) (m : ℕ) :
    blockProd5 m ≠ 25 * blockProd5 n := by
  unfold checkRange at h
  rw [List.all_eq_true] at h
  have hmem : n - lo ∈ List.range (hi - lo + 1) := List.mem_range.mpr (by omega)
  have hcn := h (n - lo) hmem
  have hadd : lo + (n - lo) = n := by omega
  rw [hadd] at hcn
  exact checkN_sound hcn m

private theorem k5_chunk_0_99 : checkRange 0 99 = true := by decide +kernel
private theorem k5_chunk_100_199 : checkRange 100 199 = true := by decide +kernel
private theorem k5_chunk_200_299 : checkRange 200 299 = true := by decide +kernel
private theorem k5_chunk_300_399 : checkRange 300 399 = true := by decide +kernel
private theorem k5_chunk_400_500 : checkRange 400 500 = true := by decide +kernel

/-- **Kernel-Verified Finite Exclusion (`0 ≤ n ≤ 500`, Unrestricted in `m`)**:
No `m : ℕ` and `0 ≤ n ≤ 500` satisfy `∏_{i=1}^5 (m + i) = 25 * ∏_{i=1}^5 (n + i)`. -/
theorem k5_no_sol_n_le_500 {m n : ℕ} (hn : n ≤ 500) :
    (∏ i ∈ Finset.Icc 1 5, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 5, (n + i)) := by
  rw [← blockProd5_eq_Icc m, ← blockProd5_eq_Icc n]
  by_cases h1 : n ≤ 99
  · exact checkRange_sound k5_chunk_0_99 (Nat.zero_le n) h1 m
  · by_cases h2 : n ≤ 199
    · exact checkRange_sound k5_chunk_100_199 (by omega) h2 m
    · by_cases h3 : n ≤ 299
      · exact checkRange_sound k5_chunk_200_299 (by omega) h3 m
      · by_cases h4 : n ≤ 399
        · exact checkRange_sound k5_chunk_300_399 (by omega) h4 m
        · exact checkRange_sound k5_chunk_400_500 (by omega) hn m

/-- Every `k = 5` solution satisfies `501 ≤ n` and `504 ≤ v = n + 3`. -/
theorem k5_v_ge_504 {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i))) :
    501 ≤ n ∧ (504 : ℤ) ≤ (n : ℤ) + 3 := by
  have hn501 : 501 ≤ n := by
    by_contra hlt
    exact k5_no_sol_n_le_500 (by omega) heq
  exact ⟨hn501, by omega⟩

/-! ## 5. Sharp Ratio Bounds Around `25^(1/5)` & Two-Sided Diophantine Sandwich -/

/-- **Sharp Unconditional Upper Ratio Bound (`u / v < 1.903654`)**:
Directly from `u^5 < 25 * v^5` (`k5_sharp_diophantine_bound`) and `25 * 1000000^5 < 1903654^5`. -/
theorem k5_upper_ratio_sharp {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i))) :
    let u : ℤ := (m : ℤ) + 3
    let v : ℤ := (n : ℤ) + 3
    1000000 * u < 1903654 * v ∧ 10000 * u < 19037 * v := by
  have hmn : n + 5 ≤ m := k5_gap_auto heq
  have ⟨_, _, _, hpos, _, _⟩ := k5_sharp_diophantine_bound hmn heq
  set u : ℤ := (m : ℤ) + 3
  set v : ℤ := (n : ℤ) + 3
  have hv_pos : 0 < v := by omega
  have hu_pos : 0 < u := by omega
  have hsharp : 1000000 * u < 1903654 * v := by
    by_contra hge
    have hle : 1903654 * v ≤ 1000000 * u := by omega
    have hpow : (1903654 * v) ^ 5 ≤ (1000000 * u) ^ 5 :=
      pow_le_pow_left₀ (by omega) hle 5
    have hL : (1903654 * v) ^ 5 = 1903654 ^ 5 * v ^ 5 := by ring
    have hR : (1000000 * u) ^ 5 = 1000000 ^ 5 * u ^ 5 := by ring
    have hnum : (25 : ℤ) * 1000000 ^ 5 < 1903654 ^ 5 := by norm_num
    have hv5_pos : 0 < v ^ 5 := pow_pos hv_pos 5
    have hmul : (25 * 1000000 ^ 5) * v ^ 5 < 1903654 ^ 5 * v ^ 5 :=
      mul_lt_mul_of_pos_right hnum hv5_pos
    have hu5_lt : 1000000 ^ 5 * u ^ 5 < 1000000 ^ 5 * (25 * v ^ 5) :=
      mul_lt_mul_of_pos_left (by linarith) (by norm_num)
    linarith
  exact ⟨hsharp, by omega⟩

/-- **Sharp Lower Ratio Bound (`1.90364 < u / v`)**:
Combining `25 * v^5 - u^5 < 91 * v^3` (`k5_sharp_diophantine_bound`) with `v ≥ 504` (`k5_v_ge_504`)
forces `190364 * v < 100000 * u` (and `19036 * v < 10000 * u`). -/
theorem k5_lower_ratio_sharp {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i))) :
    let u : ℤ := (m : ℤ) + 3
    let v : ℤ := (n : ℤ) + 3
    190364 * v < 100000 * u ∧ 19036 * v < 10000 * u := by
  have hmn : n + 5 ≤ m := k5_gap_auto heq
  have ⟨_, _, _, _, hup, _⟩ := k5_sharp_diophantine_bound hmn heq
  have ⟨_, hv504⟩ := k5_v_ge_504 heq
  set u : ℤ := (m : ℤ) + 3
  set v : ℤ := (n : ℤ) + 3
  have hv_pos : 0 < v := by omega
  have hu_pos : 0 < u := by omega
  have hsharp : 190364 * v < 100000 * u := by
    by_contra hge
    have hle : 100000 * u ≤ 190364 * v := by omega
    have hpow : (100000 * u) ^ 5 ≤ (190364 * v) ^ 5 :=
      pow_le_pow_left₀ (by omega) hle 5
    have hL : (100000 * u) ^ 5 = 100000 ^ 5 * u ^ 5 := by ring
    have hR : (190364 * v) ^ 5 = 190364 ^ 5 * v ^ 5 := by ring
    have hscale : 100000 ^ 5 * (25 * v ^ 5 - u ^ 5) < 100000 ^ 5 * (91 * v ^ 3) :=
      mul_lt_mul_of_pos_left hup (by norm_num)
    have hdiff_ge : (25 * 100000 ^ 5 - 190364 ^ 5) * v ^ 5 ≤
        100000 ^ 5 * (25 * v ^ 5 - u ^ 5) := by linarith
    have hv2 : (504 : ℤ) ^ 2 ≤ v ^ 2 := by nlinarith
    have hgap_pos : (0 : ℤ) < 25 * 100000 ^ 5 - 190364 ^ 5 := by norm_num
    have hcoeff : 91 * (100000 : ℤ) ^ 5 < (25 * 100000 ^ 5 - 190364 ^ 5) * 504 ^ 2 := by norm_num
    have hcoeff_v : 91 * (100000 : ℤ) ^ 5 < (25 * 100000 ^ 5 - 190364 ^ 5) * v ^ 2 := by
      have := mul_le_mul_of_nonneg_left hv2 (le_of_lt hgap_pos)
      linarith
    have hv3_pos : 0 < v ^ 3 := pow_pos hv_pos 3
    have hmul := mul_lt_mul_of_pos_right hcoeff_v hv3_pos
    have hv5 : v ^ 2 * v ^ 3 = v ^ 5 := by ring
    have hmul' : 100000 ^ 5 * (91 * v ^ 3) < (25 * 100000 ^ 5 - 190364 ^ 5) * v ^ 5 := by
      calc 100000 ^ 5 * (91 * v ^ 3)
          = (91 * 100000 ^ 5) * v ^ 3 := by ring
        _ < ((25 * 100000 ^ 5 - 190364 ^ 5) * v ^ 2) * v ^ 3 := hmul
        _ = (25 * 100000 ^ 5 - 190364 ^ 5) * (v ^ 2 * v ^ 3) := by ring
        _ = (25 * 100000 ^ 5 - 190364 ^ 5) * v ^ 5 := by rw [hv5]
    linarith
  exact ⟨hsharp, by omega⟩

/-- **Two-Sided Diophantine Sandwich (`90 * v^3 < 25 * v^5 - u^5 < 91 * v^3`)**:
Pins `25 * v^5 - u^5` to within `1 * v^3` for every `k = 5` solution. -/
theorem k5_diophantine_sandwich {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i))) :
    let u : ℤ := (m : ℤ) + 3
    let v : ℤ := (n : ℤ) + 3
    90 * v ^ 3 < 25 * v ^ 5 - u ^ 5 ∧ 25 * v ^ 5 - u ^ 5 < 91 * v ^ 3 := by
  have hmn : n + 5 ≤ m := k5_gap_auto heq
  have ⟨_, _, _, _, hup, _⟩ := k5_sharp_diophantine_bound hmn heq
  have ⟨_, hu_hi⟩ := k5_upper_ratio_sharp heq
  have ⟨_, hv504⟩ := k5_v_ge_504 heq
  set u : ℤ := (m : ℤ) + 3
  set v : ℤ := (n : ℤ) + 3
  have hpoly : u ^ 5 - 5 * u ^ 3 + 4 * u = 25 * (v ^ 5 - 5 * v ^ 3 + 4 * v) := by
    have h := (k5_iff_centered m n).mp heq
    rwa [Q5_expanded, Q5_expanded] at h
  have hrel : 25 * v ^ 5 - u ^ 5 = 5 * (25 * v ^ 3 - u ^ 3) - 4 * (25 * v - u) := by linarith
  have hu3_pow : (10000 * u) ^ 3 < (19037 * v) ^ 3 :=
    pow_lt_pow_left₀ hu_hi (by omega) (by norm_num)
  have hu3_lt : 10000 ^ 3 * u ^ 3 < 19037 ^ 3 * v ^ 3 := by
    have hL : (10000 * u) ^ 3 = 10000 ^ 3 * u ^ 3 := by ring
    have hR : (19037 * v) ^ 3 = 19037 ^ 3 * v ^ 3 := by ring
    linarith
  have hv2 : (504 : ℤ) ^ 2 ≤ v ^ 2 := by nlinarith
  have hlin_err : 4 * (25 * v - u) < v ^ 3 := by
    have hv_pos : 0 < v := by omega
    have hu_pos : 0 < u := by omega
    have h100 : 100 * v < v ^ 3 := by nlinarith
    linarith
  -- `5 * (25 - 1.9037^3) > 5 * (25 - 6.9) = 90.5`, and `4 * (25*v - u) < v^3 / 2`
  have hlin_err_tight : 2 * (4 * (25 * v - u)) < v ^ 3 := by
    have hv_pos : 0 < v := by omega
    have hu_pos : 0 < u := by omega
    have h200 : 200 * v < v ^ 3 := by nlinarith
    linarith
  have h19037 : (19037 : ℤ) ^ 3 < 69 * 10000 ^ 3 / 10 := by norm_num
  have hv3_pos : 0 < v ^ 3 := pow_pos (by omega) 3
  have hu3_69 : 10 * u ^ 3 < 69 * v ^ 3 := by
    have hnum : (19037 : ℤ) ^ 3 * 10 < 69 * 10000 ^ 3 := by norm_num
    have hmul : (19037 ^ 3 * 10) * v ^ 3 < (69 * 10000 ^ 3) * v ^ 3 :=
      mul_lt_mul_of_pos_right hnum hv3_pos
    linarith
  have hlo : 90 * v ^ 3 < 25 * v ^ 5 - u ^ 5 := by linarith
  exact ⟨hlo, hup⟩

/-- **Rational Ratio Bounds Around `25^(1/5)`**:
For every `k = 5` solution (`u = m + 3`, `v = n + 3`):
1. `190364 / 100000 < u / v < 1903654 / 1000000` (and `19036 / 10000 < u / v < 19037 / 10000`);
2. `90 / v^2 < 25 - (u / v)^5 < 91 / v^2`. -/
theorem k5_ratio_bounds_rat {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i))) :
    let u : ℚ := (m : ℚ) + 3
    let v : ℚ := (n : ℚ) + 3
    (190364 : ℚ) / 100000 < u / v ∧ u / v < (1903654 : ℚ) / 1000000 ∧
    (90 : ℚ) / v ^ 2 < 25 - (u / v) ^ 5 ∧ 25 - (u / v) ^ 5 < (91 : ℚ) / v ^ 2 := by
  have ⟨hlo, _⟩ := k5_lower_ratio_sharp heq
  have ⟨hhi, _⟩ := k5_upper_ratio_sharp heq
  have ⟨hs_lo, hs_hi⟩ := k5_diophantine_sandwich heq
  set u : ℚ := (m : ℚ) + 3
  set v : ℚ := (n : ℚ) + 3
  have hv_pos : (0 : ℚ) < v := by positivity
  have hv_ne : v ≠ 0 := hv_pos.ne'
  have hv5_pos : (0 : ℚ) < v ^ 5 := pow_pos hv_pos 5
  have hv5_ne : v ^ 5 ≠ 0 := hv5_pos.ne'
  have hv3_ne : v ^ 3 ≠ 0 := pow_ne_zero 3 hv_ne
  have hlo_q : (190364 : ℚ) * v < 100000 * u := by
    have h : ((190364 * ((n : ℤ) + 3) : ℤ) : ℚ) < ((100000 * ((m : ℤ) + 3) : ℤ) : ℚ) :=
      Int.cast_lt.mpr hlo
    push_cast at h
    dsimp [u, v]
    linarith
  have hhi_q : (1000000 : ℚ) * u < 1903654 * v := by
    have h : ((1000000 * ((m : ℤ) + 3) : ℤ) : ℚ) < ((1903654 * ((n : ℤ) + 3) : ℤ) : ℚ) :=
      Int.cast_lt.mpr hhi
    push_cast at h
    dsimp [u, v]
    linarith
  have hs_lo_q : (90 : ℚ) * v ^ 3 < 25 * v ^ 5 - u ^ 5 := by
    have h : ((90 * ((n : ℤ) + 3) ^ 3 : ℤ) : ℚ) <
        ((25 * ((n : ℤ) + 3) ^ 5 - ((m : ℤ) + 3) ^ 5 : ℤ) : ℚ) :=
      Int.cast_lt.mpr hs_lo
    push_cast at h
    dsimp [u, v]
    linarith
  have hs_hi_q : 25 * v ^ 5 - u ^ 5 < (91 : ℚ) * v ^ 3 := by
    have h : ((25 * ((n : ℤ) + 3) ^ 5 - ((m : ℤ) + 3) ^ 5 : ℤ) : ℚ) <
        ((91 * ((n : ℤ) + 3) ^ 3 : ℤ) : ℚ) :=
      Int.cast_lt.mpr hs_hi
    push_cast at h
    dsimp [u, v]
    linarith
  have hrew : (25 : ℚ) - (u / v) ^ 5 = (25 * v ^ 5 - u ^ 5) / v ^ 5 := by
    rw [div_pow, sub_div, mul_div_cancel_right₀ _ hv5_ne]
  have hdiv_simp (c : ℚ) : (c * v ^ 3) / v ^ 5 = c / v ^ 2 := by
    have hvsplit : v ^ 5 = v ^ 2 * v ^ 3 := by ring
    rw [hvsplit, mul_div_mul_right _ _ hv3_ne]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) hv_pos]; linarith
  · rw [div_lt_div_iff₀ hv_pos (by norm_num)]; linarith
  · rw [hrew, ← hdiv_simp 90]
    exact div_lt_div_of_pos_right hs_lo_q hv5_pos
  · rw [hrew, ← hdiv_simp 91]
    exact div_lt_div_of_pos_right hs_hi_q hv5_pos

/-! ## 6. Master `k = 5` Reduction Theorem -/

/-- **Master Unconditional Reduction for Erdős #686 (`N = 25, k = 5`)**:
Every solution `(m, n)` to `∏_{i=1}^5 (m + i) = 25 * ∏_{i=1}^5 (n + i)` satisfies all of:
1. Automatic gap `n + 5 ≤ m`, small-`n` exclusion `501 ≤ n` (`504 ≤ v`, `959 ≤ u`);
2. Centered quintic equation `u * (u^2 - 1) * (u^2 - 4) = 25 * (v * (v^2 - 1) * (v^2 - 4))`;
3. Sharp ratio bounds `190364 * v < 100000 * u` and `1000000 * u < 1903654 * v` around `25^(1/5)`;
4. Two-sided Diophantine sandwich `90 * v^3 < 25 * v^5 - u^5 < 91 * v^3`;
5. Global divisibility `231000 ∣ Q5 u` and `9240 ∣ Q5 v`;
6. Local modular obstructions modulo `125`, `7`, and `11`;
7. Unique `i ∈ Icc 1 5` with `5 ∣ (m + i)` and `125 ∣ (m + i)`. -/
theorem k5_master_reduction {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i))) :
    let u : ℤ := (m : ℤ) + 3
    let v : ℤ := (n : ℤ) + 3
    n + 5 ≤ m ∧ 501 ≤ n ∧ 504 ≤ v ∧ 959 ≤ u ∧
    Q5 u = 25 * Q5 v ∧
    190364 * v < 100000 * u ∧ 1000000 * u < 1903654 * v ∧
    90 * v ^ 3 < 25 * v ^ 5 - u ^ 5 ∧ 25 * v ^ 5 - u ^ 5 < 91 * v ^ 3 ∧
    (231000 : ℤ) ∣ Q5 u ∧ (9240 : ℤ) ∣ Q5 v ∧
    (u % 125 = 0 ∨ u % 125 = 1 ∨ u % 125 = 2 ∨ u % 125 = 123 ∨ u % 125 = 124) ∧
    (u % 7 ≠ 3 ∧ u % 7 ≠ 4 ∧ v % 7 ≠ 3 ∧ v % 7 ≠ 4) ∧
    ((u % 11 ≤ 2 ∨ 9 ≤ u % 11) ∧ (v % 11 ≤ 2 ∨ 9 ≤ v % 11)) ∧
    (∃ i ∈ Finset.Icc 1 5, 125 ∣ m + i ∧ ∀ j ∈ Finset.Icc 1 5, 5 ∣ m + j → j = i) := by
  have hmn := k5_gap_auto heq
  have ⟨hn501, hv504⟩ := k5_v_ge_504 heq
  have hQ := (k5_iff_centered m n).mp heq
  have ⟨hlo, _⟩ := k5_lower_ratio_sharp heq
  have ⟨hhi, _⟩ := k5_upper_ratio_sharp heq
  have ⟨hs_lo, hs_hi⟩ := k5_diophantine_sandwich heq
  have ⟨h231000, h9240, _⟩ := k5_global_divisibility hQ
  have ⟨_, hmod125, _, _, _, _⟩ := k5_five_adic_centered heq
  have ⟨_, _, hu7_3, hu7_4, hv7_3, hv7_4⟩ := k5_mod_7_obstruction hQ
  have ⟨_, _, hu11, hv11⟩ := k5_mod_11_obstruction hQ
  have ⟨_, _, _, _, _, huniq125⟩ := k5_sharp_diophantine_bound hmn heq
  have hu959 : (959 : ℤ) ≤ (m : ℤ) + 3 := by omega
  exact ⟨hmn, hn501, hv504, hu959, hQ, hlo, hhi, hs_lo, hs_hi, h231000, h9240,
    hmod125, ⟨hu7_3, hu7_4, hv7_3, hv7_4⟩, ⟨hu11, hv11⟩, huniq125⟩

end Contribution.Erdos686FiveReductionTwentyFive
