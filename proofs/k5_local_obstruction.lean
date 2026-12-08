import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import proofs.k5_reduction

/-!
# Erdős Problem #686 (`N = 25, k = 5`): Non-Trivial Rational Solutions, Exact 2-Adic Coupling & Local Modular Filters

Formalizes the main unconditional results from `notes/k5_descent_report.md` for the centered
quintic equation
  `Q5 u = 25 * Q5 v`, where `Q5 t = t * (t ^ 2 - 1) * (t ^ 2 - 4)`:

1. **Exact Non-Trivial Rational Solutions over `ℚ` (Local-Obstruction Impossibility):**
   * `(u, v) = (±77/24, ±53/24)` and `(u, v) = (±73/26, ∓47/26)` satisfy `Q5Q u = 25 * Q5Q v`
     with `Q5Q u ≠ 0`, certifying formally that `C(ℚ)` contains non-trivial rational points and
     hence no purely local/modular congruence obstruction can close `k = 5`.
   * Also certifies their image points `(t, W)` on the unique genus-2 quotient
     `H : W^2 = 9*t^6 + 400*t^5 - 1250*t^3 + 400*t + 5625`.
2. **Exact 2-Adic Coupling (`mod 8` and `mod 16`):**
   * `k5_mod_8_coupling`: `u % 8 ∈ {3, 5} ↔ v % 8 ∈ {3, 5}` (`v_2(Q5 x) = 3` class).
   * `k5_mod_16_coupling`: exact 4-class coupling modulo `16` (`Q5 x % 32` is determined by
     `x % 16` and fixed under multiplication by `25` mod `32`), eliminating `168 / 256` pairs.
3. **Strongest Local Modular Residue Filters (`p = 29, 53, 79, 97`):**
   * `k5_mod_29_obstruction`: eliminates `16 / 29` (`55.2%`) of `u` and `16 / 29` of `v`.
   * `k5_mod_53_obstruction`: eliminates `24 / 53` (`45.3%`) of `u` and `28 / 53` (`52.8%`) of `v`.
   * `k5_mod_79_obstruction`: eliminates `36 / 79` (`45.6%`) of `u` and `26 / 79` (`32.9%`) of `v`.
   * `k5_mod_97_obstruction`: eliminates `42 / 97` (`43.3%`) of `u` and `34 / 97` (`35.1%`) of `v`.
4. **Master Local-Obstruction Bundle (`k5_local_obstructions_master`):**
   * Combines the 2-adic couplings and `p ∈ {29, 53, 79, 97}` residue filters for any
     integer solution `(m, n)` to `∏ i ∈ Finset.Icc 1 5, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 5, (n + i)`.
-/

namespace Contribution.Erdos686FiveLocalObstructionTwentyFive

open Contribution.Erdos686FiveReductionTwentyFive

/-! ## 1. Non-Trivial Rational Solutions over `ℚ` & Genus-2 Quotient Verification -/

/-- Centered quintic polynomial over `ℚ`: `Q5Q t = t * (t^2 - 1) * (t^2 - 4)`. -/
def Q5Q (t : ℚ) : ℚ :=
  t * (t ^ 2 - 1) * (t ^ 2 - 4)

/-- Hyperelliptic sextic defining the unique genus-2 quotient `H = C / ⟨σ⟩`:
`fH t = 9*t^6 + 400*t^5 - 1250*t^3 + 400*t + 5625`. -/
def fH (t : ℚ) : ℚ :=
  9 * t ^ 6 + 400 * t ^ 5 - 1250 * t ^ 3 + 400 * t + 5625

/-- Exact non-trivial rational solution `(77/24, 53/24)` to `Q5Q u = 25 * Q5Q v`. -/
theorem k5_rat_sol_77_53 :
    Q5Q (77 / 24) = 25 * Q5Q (53 / 24) ∧ Q5Q (77 / 24) ≠ 0 := by
  dsimp only [Q5Q]
  constructor <;> norm_num

/-- Exact non-trivial rational solution `(-77/24, -53/24)` to `Q5Q u = 25 * Q5Q v`. -/
theorem k5_rat_sol_neg77_neg53 :
    Q5Q (-77 / 24) = 25 * Q5Q (-53 / 24) ∧ Q5Q (-77 / 24) ≠ 0 := by
  dsimp only [Q5Q]
  constructor <;> norm_num

/-- Exact non-trivial rational solution `(73/26, -47/26)` to `Q5Q u = 25 * Q5Q v`. -/
theorem k5_rat_sol_73_neg47 :
    Q5Q (73 / 26) = 25 * Q5Q (-47 / 26) ∧ Q5Q (73 / 26) ≠ 0 := by
  dsimp only [Q5Q]
  constructor <;> norm_num

/-- Exact non-trivial rational solution `(-73/26, 47/26)` to `Q5Q u = 25 * Q5Q v`. -/
theorem k5_rat_sol_neg73_47 :
    Q5Q (-73 / 26) = 25 * Q5Q (47 / 26) ∧ Q5Q (-73 / 26) ≠ 0 := by
  dsimp only [Q5Q]
  constructor <;> norm_num

/-- Certification that `C : Q5Q u = 25 * Q5Q v` has non-trivial rational points (with nonzero
product and distinct `u`-coordinates), showing why purely local/modular obstructions cannot
close `k = 5` over `ℚ`. -/
theorem k5_exists_nontrivial_rat_sols :
    ∃ u₁ v₁ u₂ v₂ : ℚ,
      u₁ ≠ u₂ ∧ u₁ ≠ -u₂ ∧
      Q5Q u₁ = 25 * Q5Q v₁ ∧ Q5Q u₁ ≠ 0 ∧
      Q5Q u₂ = 25 * Q5Q v₂ ∧ Q5Q u₂ ≠ 0 := by
  refine ⟨77 / 24, 53 / 24, 73 / 26, -47 / 26, by norm_num, by norm_num,
    k5_rat_sol_77_53.1, k5_rat_sol_77_53.2,
    k5_rat_sol_73_neg47.1, k5_rat_sol_73_neg47.2⟩

/-- Image points `(77/53, 10576176/53^3)` and `(-73/47, 8173776/47^3)` on the genus-2
quotient `H : W^2 = fH t`. -/
theorem H_rat_points_from_C :
    (10576176 / (53 : ℚ) ^ 3) ^ 2 = fH (77 / 53) ∧
    (8173776 / (47 : ℚ) ^ 3) ^ 2 = fH (-73 / 47) := by
  dsimp only [fH]
  constructor <;> norm_num

/-! ## 2. Congruence Compatibility & Exact 2-Adic Coupling (`mod 8` and `mod 16`) -/

/-- `Q5` preserves integer congruences modulo any `m : ℤ`. -/
theorem Q5_modEq {m x y : ℤ} (h : x ≡ y [ZMOD m]) : Q5 x ≡ Q5 y [ZMOD m] := by
  dsimp only [Q5]
  have hsq : x ^ 2 ≡ y ^ 2 [ZMOD m] := h.pow 2
  have h1 : x ^ 2 - 1 ≡ y ^ 2 - 1 [ZMOD m] := hsq.sub rfl
  have h4 : x ^ 2 - 4 ≡ y ^ 2 - 4 [ZMOD m] := hsq.sub rfl
  exact (h.mul h1).mul h4

/-- `Q5 (x % 16) % 32` agrees with `Q5 x % 32` for every integer `x`. -/
private lemma Q5_emod_32_eq_emod_16 (x : ℤ) : Q5 x % 32 = Q5 (x % 16) % 32 := by
  have h16 : Q5 (x % 32) % 32 = Q5 ((x % 32) % 16) % 32 := by
    have hcheck : ∀ r : Fin 32, Q5 (r : ℤ) % 32 = Q5 (((r : ℤ) % 16)) % 32 := by
      decide +kernel
    have hr0 : 0 ≤ x % 32 := Int.emod_nonneg x (by norm_num)
    have hrlt : x % 32 < 32 := Int.emod_lt_of_pos x (by norm_num)
    have hval := hcheck ⟨(x % 32).toNat, by omega⟩
    have hcast : ((⟨(x % 32).toNat, by omega⟩ : Fin 32) : ℤ) = x % 32 := by
      simp only; omega
    rw [hcast] at hval
    exact hval
  have hmod : Q5 x ≡ Q5 (x % 32) [ZMOD 32] := Q5_modEq (Int.mod_modEq x 32).symm
  rw [Int.ModEq] at hmod
  have h16_eq : (x % 32) % 16 = x % 16 := by omega
  rw [h16_eq] at h16
  omega

/-- Exact 4-class 2-adic characterization of `Q5 x % 32` in terms of `x % 16`. -/
private lemma Q5_mod_32_classes (x : ℤ) :
    (Q5 x % 32 = 24 ↔ (x % 16 = 3 ∨ x % 16 = 5)) ∧
    (Q5 x % 32 = 8 ↔ (x % 16 = 11 ∨ x % 16 = 13)) ∧
    (Q5 x % 32 = 16 ↔ (x % 16 = 4 ∨ x % 16 = 7 ∨ x % 16 = 9 ∨ x % 16 = 12)) ∧
    (Q5 x % 32 = 0 ↔
      (x % 16 = 0 ∨ x % 16 = 1 ∨ x % 16 = 2 ∨ x % 16 = 6 ∨
       x % 16 = 8 ∨ x % 16 = 10 ∨ x % 16 = 14 ∨ x % 16 = 15)) := by
  have hcheck : ∀ r : Fin 16,
      (Q5 (r : ℤ) % 32 = 24 ↔ ((r : ℤ) = 3 ∨ (r : ℤ) = 5)) ∧
      (Q5 (r : ℤ) % 32 = 8 ↔ ((r : ℤ) = 11 ∨ (r : ℤ) = 13)) ∧
      (Q5 (r : ℤ) % 32 = 16 ↔ ((r : ℤ) = 4 ∨ (r : ℤ) = 7 ∨ (r : ℤ) = 9 ∨ (r : ℤ) = 12)) ∧
      (Q5 (r : ℤ) % 32 = 0 ↔
        ((r : ℤ) = 0 ∨ (r : ℤ) = 1 ∨ (r : ℤ) = 2 ∨ (r : ℤ) = 6 ∨
         (r : ℤ) = 8 ∨ (r : ℤ) = 10 ∨ (r : ℤ) = 14 ∨ (r : ℤ) = 15)) := by
    decide +kernel
  have hr0 : 0 ≤ x % 16 := Int.emod_nonneg x (by norm_num)
  have hrlt : x % 16 < 16 := Int.emod_lt_of_pos x (by norm_num)
  have hval := hcheck ⟨(x % 16).toNat, by omega⟩
  have hcast : ((⟨(x % 16).toNat, by omega⟩ : Fin 16) : ℤ) = x % 16 := by
    simp only; omega
  rw [hcast] at hval
  rw [Q5_emod_32_eq_emod_16 x]
  exact hval

/-- **Exact 2-Adic Coupling Modulo 16**:
For every integer solution to `Q5 u = 25 * Q5 v`, `u % 16` and `v % 16` must belong to the
exact same one of the four classes `{3, 5}`, `{11, 13}`, `{4, 7, 9, 12}`, and
`{0, 1, 2, 6, 8, 10, 14, 15}` (eliminating `168 / 256` pairs modulo `16`). -/
theorem k5_mod_16_coupling {u v : ℤ} (hQ : Q5 u = 25 * Q5 v) :
    ((u % 16 = 3 ∨ u % 16 = 5) ↔ (v % 16 = 3 ∨ v % 16 = 5)) ∧
    ((u % 16 = 11 ∨ u % 16 = 13) ↔ (v % 16 = 11 ∨ v % 16 = 13)) ∧
    ((u % 16 = 4 ∨ u % 16 = 7 ∨ u % 16 = 9 ∨ u % 16 = 12) ↔
      (v % 16 = 4 ∨ v % 16 = 7 ∨ v % 16 = 9 ∨ v % 16 = 12)) ∧
    ((u % 16 = 0 ∨ u % 16 = 1 ∨ u % 16 = 2 ∨ u % 16 = 6 ∨
      u % 16 = 8 ∨ u % 16 = 10 ∨ u % 16 = 14 ∨ u % 16 = 15) ↔
      (v % 16 = 0 ∨ v % 16 = 1 ∨ v % 16 = 2 ∨ v % 16 = 6 ∨
       v % 16 = 8 ∨ v % 16 = 10 ∨ v % 16 = 14 ∨ v % 16 = 15)) := by
  have h8 : (8 : ℤ) ∣ Q5 v := by
    have h120 := Q5_dvd_120 v
    exact dvd_trans (by decide : (8 : ℤ) ∣ 120) h120
  obtain ⟨k, hk⟩ := h8
  have hmod32 : Q5 u % 32 = Q5 v % 32 := by
    have hdiff : Q5 u - Q5 v = 32 * (6 * k) := by linarith only [hQ, hk]
    omega
  have hu := Q5_mod_32_classes u
  have hv := Q5_mod_32_classes v
  rw [hmod32] at hu
  exact ⟨hu.1.symm.trans hv.1, hu.2.1.symm.trans hv.2.1,
    hu.2.2.1.symm.trans hv.2.2.1, hu.2.2.2.symm.trans hv.2.2.2⟩

/-- **Exact 2-Adic Coupling Modulo 8 (`v_2(Q5 x) = 3` class)**:
For every integer solution to `Q5 u = 25 * Q5 v`,
`u % 8 ∈ {3, 5} ↔ v % 8 ∈ {3, 5}`. -/
theorem k5_mod_8_coupling {u v : ℤ} (hQ : Q5 u = 25 * Q5 v) :
    (u % 8 = 3 ∨ u % 8 = 5) ↔ (v % 8 = 3 ∨ v % 8 = 5) := by
  have h16 := k5_mod_16_coupling hQ
  have hu8 : (u % 8 = 3 ∨ u % 8 = 5) ↔ ((u % 16 = 3 ∨ u % 16 = 5) ∨ (u % 16 = 11 ∨ u % 16 = 13)) := by
    omega
  have hv8 : (v % 8 = 3 ∨ v % 8 = 5) ↔ ((v % 16 = 3 ∨ v % 16 = 5) ∨ (v % 16 = 11 ∨ v % 16 = 13)) := by
    omega
  rw [hu8, hv8, h16.1, h16.2.1]

/-! ## 3. Strongest Local Modular Residue Filters (`p = 29, 53, 79, 97`) -/

/-- Generic $O(p)$ kernel-verified lifting lemma: separates the forbidden values `valsU` of
`Q5 r % p` (for `r ∈ forbU`) from the image of `(25 * Q5 s) % p`, and symmetrically for `valsV`,
so `decide +kernel` runs in linear time `O(p)` instead of `O(p^2)`. -/
private lemma local_filter_of_fin {p : ℕ} (hp : 0 < p)
    (forbU forbV : List ℕ) (valsU valsV : List ℤ)
    (hU1 : ∀ r : Fin p, (r : ℕ) ∈ forbU → Q5 (r : ℤ) % (p : ℤ) ∈ valsU)
    (hU2 : ∀ s : Fin p, (25 * Q5 (s : ℤ)) % (p : ℤ) ∉ valsU)
    (hV1 : ∀ s : Fin p, (s : ℕ) ∈ forbV → (25 * Q5 (s : ℤ)) % (p : ℤ) ∈ valsV)
    (hV2 : ∀ r : Fin p, Q5 (r : ℤ) % (p : ℤ) ∉ valsV)
    {u v : ℤ} (hQ : Q5 u = 25 * Q5 v) :
    (u % (p : ℤ)).toNat ∉ forbU ∧ (v % (p : ℤ)).toNat ∉ forbV := by
  have hpz : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
  have hu0 : 0 ≤ u % (p : ℤ) := Int.emod_nonneg u (ne_of_gt hpz)
  have hult : u % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos u hpz
  have hv0 : 0 ≤ v % (p : ℤ) := Int.emod_nonneg v (ne_of_gt hpz)
  have hvlt : v % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos v hpz
  set r : Fin p := ⟨(u % (p : ℤ)).toNat, by omega⟩
  set s : Fin p := ⟨(v % (p : ℤ)).toNat, by omega⟩
  have hr_cast : (r : ℤ) = u % (p : ℤ) := by dsimp [r]; omega
  have hs_cast : (s : ℤ) = v % (p : ℤ) := by dsimp [s]; omega
  have hmod_u : Q5 u ≡ Q5 (r : ℤ) [ZMOD (p : ℤ)] := by
    rw [hr_cast]; exact Q5_modEq (Int.mod_modEq u (p : ℤ)).symm
  have hmod_v : Q5 v ≡ Q5 (s : ℤ) [ZMOD (p : ℤ)] := by
    rw [hs_cast]; exact Q5_modEq (Int.mod_modEq v (p : ℤ)).symm
  have hmod_25v : 25 * Q5 v ≡ 25 * Q5 (s : ℤ) [ZMOD (p : ℤ)] := hmod_v.mul_left 25
  rw [Int.ModEq] at hmod_u hmod_25v
  have heq_mod : Q5 (r : ℤ) % (p : ℤ) = (25 * Q5 (s : ℤ)) % (p : ℤ) := by
    rw [← hmod_u, hQ, hmod_25v]
  refine ⟨fun hu_mem => ?_, fun hv_mem => ?_⟩
  · have hmem := hU1 r hu_mem
    rw [heq_mod] at hmem
    exact hU2 s hmem
  · have hmem := hV1 s hv_mem
    rw [← heq_mod] at hmem
    exact hV2 r hmem

/-- Forbidden `u % 29` residues (`16 / 29 = 55.2%` eliminated). -/
def k5ForbU29 : List ℕ :=
  [3, 6, 7, 8, 9, 10, 12, 13, 16, 17, 19, 20, 21, 22, 23, 26]

/-- Forbidden `v % 29` residues (`16 / 29 = 55.2%` eliminated). -/
def k5ForbV29 : List ℕ :=
  [3, 4, 5, 8, 10, 11, 12, 14, 15, 17, 18, 19, 21, 24, 25, 26]

/-- **Local Obstruction Modulo 29 (`16 / 29` of `u` and `16 / 29` of `v` forbidden)**. -/
theorem k5_mod_29_obstruction {u v : ℤ} (hQ : Q5 u = 25 * Q5 v) :
    (u % 29).toNat ∉ k5ForbU29 ∧ (v % 29).toNat ∉ k5ForbV29 :=
  local_filter_of_fin (by decide : 0 < 29) k5ForbU29 k5ForbV29
    [4, 6, 7, 8, 11, 18, 21, 22, 23, 25]
    [1, 2, 9, 12, 13, 16, 17, 20, 27, 28]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hQ

/-- Forbidden `u % 53` residues (`24 / 53 = 45.3%` eliminated). -/
def k5ForbU53 : List ℕ :=
  [3, 4, 5, 8, 9, 11, 12, 15, 17, 21, 22, 23, 30, 31, 32, 36, 38, 41, 42, 44, 45, 48, 49, 50]

/-- Forbidden `v % 53` residues (`28 / 53 = 52.8%` eliminated). -/
def k5ForbV53 : List ℕ :=
  [4, 5, 7, 9, 11, 13, 16, 17, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 36, 37, 40, 42, 44, 46, 48, 49]

/-- **Local Obstruction Modulo 53 (`24 / 53` of `u` and `28 / 53` of `v` forbidden)**. -/
theorem k5_mod_53_obstruction {u v : ℤ} (hQ : Q5 u = 25 * Q5 v) :
    (u % 53).toNat ∉ k5ForbU53 ∧ (v % 53).toNat ∉ k5ForbV53 :=
  local_filter_of_fin (by decide : 0 < 53) k5ForbU53 k5ForbV53
    [2, 9, 14, 18, 22, 23, 24, 25, 28, 29, 30, 31, 35, 39, 44, 51]
    [3, 4, 7, 12, 17, 19, 20, 26, 27, 33, 34, 36, 41, 46, 49, 50]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hQ

/-- Forbidden `u % 79` residues (`36 / 79 = 45.6%` eliminated). -/
def k5ForbU79 : List ℕ :=
  [3, 4, 8, 9, 10, 12, 13, 17, 20, 21, 22, 24, 26, 30, 34, 37, 38, 39, 40, 41, 42, 45, 49, 53, 55, 57, 58, 59, 62, 66, 67, 69, 70, 71, 75, 76]

/-- Forbidden `v % 79` residues (`26 / 79 = 32.9%` eliminated). -/
def k5ForbV79 : List ℕ :=
  [5, 6, 9, 10, 11, 14, 16, 19, 22, 28, 33, 35, 38, 41, 44, 46, 51, 57, 60, 63, 65, 68, 69, 70, 73, 74]

/-- **Local Obstruction Modulo 79 (`36 / 79` of `u` and `26 / 79` of `v` forbidden)**. -/
theorem k5_mod_79_obstruction {u v : ℤ} (hQ : Q5 u = 25 * Q5 v) :
    (u % 79).toNat ∉ k5ForbU79 ∧ (v % 79).toNat ∉ k5ForbV79 :=
  local_filter_of_fin (by decide : 0 < 79) k5ForbU79 k5ForbV79
    [1, 3, 6, 9, 14, 17, 18, 32, 38, 41, 47, 61, 62, 65, 70, 73, 76, 78]
    [4, 7, 13, 20, 24, 29, 33, 34, 37, 42, 45, 46, 50, 55, 59, 66, 72, 75]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hQ

/-- Forbidden `u % 97` residues (`42 / 97 = 43.3%` eliminated). -/
def k5ForbU97 : List ℕ :=
  [3, 4, 5, 8, 9, 15, 19, 20, 24, 26, 27, 28, 31, 32, 33, 34, 35, 44, 45, 46, 47, 50, 51, 52, 53, 62, 63, 64, 65, 66, 69, 70, 71, 73, 77, 78, 82, 88, 89, 92, 93, 94]

/-- Forbidden `v % 97` residues (`34 / 97 = 35.1%` eliminated). -/
def k5ForbV97 : List ℕ :=
  [3, 6, 7, 8, 9, 12, 15, 17, 24, 28, 29, 31, 32, 36, 37, 46, 47, 50, 51, 60, 61, 65, 66, 68, 69, 73, 80, 82, 85, 88, 89, 90, 91, 94]

/-- **Local Obstruction Modulo 97 (`42 / 97` of `u` and `34 / 97` of `v` forbidden)**. -/
theorem k5_mod_97_obstruction {u v : ℤ} (hQ : Q5 u = 25 * Q5 v) :
    (u % 97).toNat ∉ k5ForbU97 ∧ (v % 97).toNat ∉ k5ForbV97 :=
  local_filter_of_fin (by decide : 0 < 97) k5ForbU97 k5ForbV97
    [2, 8, 14, 22, 23, 24, 25, 31, 39, 41, 44, 48, 49, 53, 56, 58, 66, 72, 73, 74, 75, 83, 89, 95]
    [1, 4, 6, 7, 9, 13, 18, 32, 33, 37, 43, 46, 51, 54, 60, 64, 65, 79, 84, 88, 90, 91, 93, 96]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hQ

/-- Exact forbidden-class counts for `p ∈ {29, 53, 79, 97}`. -/
theorem k5_local_filter_lengths :
    k5ForbU29.length = 16 ∧ k5ForbV29.length = 16 ∧
    k5ForbU53.length = 24 ∧ k5ForbV53.length = 28 ∧
    k5ForbU79.length = 36 ∧ k5ForbV79.length = 26 ∧
    k5ForbU97.length = 42 ∧ k5ForbV97.length = 34 := by
  decide

/-! ## 4. Master Local-Obstruction Bundle for `k = 5` -/

/-- **Master Local-Obstruction Theorem for Erdős #686 (`N = 25, k = 5`)**:
Every natural-number solution `(m, n)` to
`∏ i ∈ Finset.Icc 1 5, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 5, (n + i)`
satisfies (with `u = m + 3`, `v = n + 3`):
1. Exact 2-adic coupling `u % 8 ∈ {3, 5} ↔ v % 8 ∈ {3, 5}` and its 4-class `mod 16` refinement;
2. Simultaneous avoidance of the forbidden residue classes modulo `29`, `53`, `79`, and `97`. -/
theorem k5_local_obstructions_master {m n : ℕ}
    (heq : (∏ i ∈ Finset.Icc 1 5, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 5, (n + i))) :
    let u : ℤ := (m : ℤ) + 3
    let v : ℤ := (n : ℤ) + 3
    ((u % 8 = 3 ∨ u % 8 = 5) ↔ (v % 8 = 3 ∨ v % 8 = 5)) ∧
    ((u % 16 = 3 ∨ u % 16 = 5) ↔ (v % 16 = 3 ∨ v % 16 = 5)) ∧
    ((u % 16 = 11 ∨ u % 16 = 13) ↔ (v % 16 = 11 ∨ v % 16 = 13)) ∧
    ((u % 29).toNat ∉ k5ForbU29 ∧ (v % 29).toNat ∉ k5ForbV29) ∧
    ((u % 53).toNat ∉ k5ForbU53 ∧ (v % 53).toNat ∉ k5ForbV53) ∧
    ((u % 79).toNat ∉ k5ForbU79 ∧ (v % 79).toNat ∉ k5ForbV79) ∧
    ((u % 97).toNat ∉ k5ForbU97 ∧ (v % 97).toNat ∉ k5ForbV97) := by
  have hQ : Q5 ((m : ℤ) + 3) = 25 * Q5 ((n : ℤ) + 3) := (k5_iff_centered m n).mp heq
  have h8 := k5_mod_8_coupling hQ
  have h16 := k5_mod_16_coupling hQ
  exact ⟨h8, h16.1, h16.2.1,
    k5_mod_29_obstruction hQ,
    k5_mod_53_obstruction hQ,
    k5_mod_79_obstruction hQ,
    k5_mod_97_obstruction hQ⟩

end Contribution.Erdos686FiveLocalObstructionTwentyFive
