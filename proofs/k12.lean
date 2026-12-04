import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Unconditional Exclusion of k = 12 for Erdős Problem #686 (N = 25)

Proves via polynomial square-completion (`P_12(x) = Q_12(x)^2 + R_12(x)`, `S = 1`),
exact `288`-divisibility (`288 ∣ Q_12(2k + 1)`), Taylor-shift positivity for `n ≥ 62` (`v ≥ 137`),
and kernel-checked finite bracketing for `0 ≤ n ≤ 61` that no natural numbers `m, n : ℕ`
(even without disjointness) satisfy
`∏ i ∈ Finset.Icc 1 12, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 12, (n + i)` or the corresponding
rational quotient equation `(25 : ℚ) = (∏ i ∈ Finset.Icc 1 12, (m + i)) / (∏ i ∈ Finset.Icc 1 12, (n + i))`.
-/

namespace Contribution.Erdos686TwelveTwentyFive

def P12 (x : ℕ) : ℕ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121)

def P12Z (x : ℤ) : ℤ :=
  (x ^ 2 - 1) * (x ^ 2 - 9) * (x ^ 2 - 25) * (x ^ 2 - 49) * (x ^ 2 - 81) * (x ^ 2 - 121)

def Q12Z (x : ℤ) : ℤ := x ^ 6 - 143 * x ^ 4 + 4147 * x ^ 2 - 24453
def R12Z (x : ℤ) : ℤ := -2223936 * x ^ 4 + 73996416 * x ^ 2 - 489893184

private lemma mul_lt_mul_nat {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hd : 0 < d) :
    a * c < b * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt hcd))
    (Nat.mul_lt_mul_of_pos_right hab hd)

private lemma P12_strictMono {a b : ℕ} (ha : 11 ≤ a) (hab : a < b) : P12 a < P12 b := by
  have hb : 11 ≤ b := by omega
  have hab2 : a * a < b * b := mul_lt_mul_nat hab hab (by omega)
  have ha2 : 121 ≤ a * a := Nat.mul_le_mul ha ha
  dsimp only [P12]
  have p1 := mul_lt_mul_nat (by omega : a * a - 1 < b * b - 1) (by omega : a * a - 9 < b * b - 9) (by omega)
  have p2 := mul_lt_mul_nat p1 (by omega : a * a - 25 < b * b - 25) (by omega)
  have p3 := mul_lt_mul_nat p2 (by omega : a * a - 49 < b * b - 49) (by omega)
  have p4 := mul_lt_mul_nat p3 (by omega : a * a - 81 < b * b - 81) (by omega)
  exact mul_lt_mul_nat p4 (by omega : a * a - 121 < b * b - 121) (by omega)

private lemma P12_mono {a b : ℕ} (ha : 11 ≤ a) (hab : a ≤ b) : P12 a ≤ P12 b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P12_strictMono ha hlt)

private lemma P12_cast {x : ℕ} (hx : 11 ≤ x) : (P12 x : ℤ) = P12Z (x : ℤ) := by
  have h121 : 121 ≤ x * x := Nat.mul_le_mul hx hx
  dsimp only [P12, P12Z]
  zify [show 1 ≤ x * x by omega, show 9 ≤ x * x by omega, show 25 ≤ x * x by omega,
    show 49 ≤ x * x by omega, show 81 ≤ x * x by omega, h121]
  ring

private lemma P12Z_strictMono {a b : ℤ} (ha : 11 ≤ a) (hab : a < b) : P12Z a < P12Z b := by
  have hlt : P12 a.toNat < P12 b.toNat := P12_strictMono (by omega) (by omega)
  have hza : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hzb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
  have hca := P12_cast (x := a.toNat) (by omega)
  have hcb := P12_cast (x := b.toNat) (by omega)
  rw [← hza, ← hzb, ← hca, ← hcb]
  exact Int.ofNat_lt.mpr hlt

private lemma P12Z_mono {a b : ℤ} (ha : 11 ≤ a) (hab : a ≤ b) : P12Z a ≤ P12Z b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P12Z_strictMono ha hlt)

private lemma prod12_midpoint (m : ℕ) :
    2 ^ 12 * (∏ i ∈ Finset.Icc 1 12, (m + i)) = P12 (2 * m + 13) := by
  have hIcc : Finset.Icc 1 12 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  zify
  rw [P12_cast (by omega)]
  dsimp only [P12Z]
  push_cast
  ring

private lemma prod12_range_eq_Icc (m : ℕ) :
    (∏ i ∈ Finset.range 12, (m + i + 1)) = ∏ i ∈ Finset.Icc 1 12, (m + i) := by
  have hIcc : Finset.Icc 1 12 = (Finset.range 12).image (· + 1) := by decide
  rw [hIcc, Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-! ### Finite Bracket Verification for 0 ≤ n ≤ 61 -/

def findBracket12 (v : ℕ) : ℕ :=
  let rhs := 25 * P12 v
  let u0 := 2 * ((v * 130766048) / 200000000) + 1
  if P12 u0 < rhs then
    let u1 := u0 + 2
    if P12 u1 < rhs then u1 + 2 else u1
  else
    u0

def check12_v (v : ℕ) : Bool :=
  let rhs := 25 * P12 v
  let u := findBracket12 v
  decide (u ≥ 13 ∧ u % 2 = 1 ∧ P12 (u - 2) < rhs ∧ rhs < P12 u)

def checkBase12 : ℕ → Bool
  | 0 => check12_v 13
  | n + 1 => check12_v (2 * (n + 1) + 13) && checkBase12 n

private lemma check12_v_sound {v : ℕ} (hc : check12_v v = true) :
    ∀ m : ℕ, P12 (2 * m + 13) ≠ 25 * P12 v := by
  simp only [check12_v, decide_eq_true_eq] at hc
  rcases hc with ⟨hu13, hu_odd, hlo, hhi⟩
  intro m heq
  set u := findBracket12 v
  set x := 2 * m + 13
  by_cases hxu : x < u
  · have hle : x ≤ u - 2 := by omega
    have hpm : P12 x ≤ P12 (u - 2) := P12_mono (by omega) hle
    omega
  · have hge : u ≤ x := by omega
    have hpm : P12 u ≤ P12 x := P12_mono (by omega) hge
    omega

private lemma checkBase12_sound {N : ℕ} (h : checkBase12 N = true) :
    ∀ n ≤ N, ∀ m : ℕ, P12 (2 * m + 13) ≠ 25 * P12 (2 * n + 13) := by
  induction N with
  | zero =>
    intro n hn m
    have : n = 0 := by omega
    subst this
    exact check12_v_sound h m
  | succ k ih =>
    simp only [checkBase12, Bool.and_eq_true] at h
    intro n hn m
    rcases Nat.eq_or_lt_of_le hn with rfl | hlt
    · exact check12_v_sound h.1 m
    · exact ih h.2 n (by omega) m

private theorem base12_ok : checkBase12 61 = true := by decide +kernel

/-! ### Asymptotic Exclusion for n ≥ 62 (v ≥ 137) -/

private lemma P12Z_sq (x : ℤ) : P12Z x = Q12Z x ^ 2 + R12Z x := by
  dsimp only [P12Z, Q12Z, R12Z]
  ring

private lemma Q12Z_pos {v : ℤ} (hv : 13 ≤ v) : 0 < Q12Z v := by
  have ht : 0 ≤ v - 13 := by omega
  have hid : Q12Z v =
      (v - 13) ^ 6 + 78 * (v - 13) ^ 5 + 2392 * (v - 13) ^ 4 + 36504 * (v - 13) ^ 3 +
      287560 * (v - 13) ^ 2 + 1078896 * (v - 13) + 1418976 := by
    dsimp only [Q12Z]; ring
  rw [hid]
  positivity

private lemma Q12Z_mod288 (k : ℤ) : Q12Z (2 * k + 1) % 288 = 0 := by
  have hid32 : Q12Z (2 * k + 1) =
      32 * (2 * k ^ 6 + 6 * k ^ 5 - 64 * k ^ 4 - 138 * k ^ 3 + 413 * k ^ 2 + 483 * k - 639) := by
    dsimp only [Q12Z]; ring
  have hmod9 : (2 * k ^ 6 + 6 * k ^ 5 - 64 * k ^ 4 - 138 * k ^ 3 + 413 * k ^ 2 + 483 * k - 639) % 9 = 0 := by
    set q := k / 9
    set r := k % 9
    have hqr : k = 9 * q + r := by omega
    have hr0 : 0 ≤ r := Int.emod_nonneg k (by norm_num)
    have hr9 : r < 9 := Int.emod_lt_of_pos k (by norm_num)
    rw [hqr]
    interval_cases r <;> ring_nf <;> omega
  rw [hid32]
  omega

private lemma P12Z_2v_gt {v : ℤ} (hv : 13 ≤ v) : 25 * P12Z v < P12Z (2 * v) := by
  have ht : 0 ≤ v - 13 := by omega
  have hid : P12Z (2 * v) - 25 * P12Z v =
      4071 * (v - 13) ^ 12 + 635076 * (v - 13) ^ 11 + 45122220 * (v - 13) ^ 10 +
      1930534320 * (v - 13) ^ 9 + 55388341008 * (v - 13) ^ 8 + 1122499654848 * (v - 13) ^ 7 +
      16474256335680 * (v - 13) ^ 6 + 176395837812480 * (v - 13) ^ 5 +
      1367359561606896 * (v - 13) ^ 4 + 7482153550762176 * (v - 13) ^ 3 +
      27429210037593000 * (v - 13) ^ 2 + 60476134679859600 * (v - 13) + 60636890463620625 := by
    dsimp only [P12Z]; ring
  linarith [show 0 < P12Z (2 * v) - 25 * P12Z v by rw [hid]; positivity]

private lemma poly12_pos {v : ℤ} (hv : 137 ≤ v) : 0 < 2880 * Q12Z v + 24 * R12Z v - 82944 := by
  have ht : 0 ≤ v - 137 := by omega
  have hid : 2880 * Q12Z v + 24 * R12Z v - 82944 =
      2880 * (v - 137) ^ 6 + 2367360 * (v - 137) ^ 5 + 757034496 * (v - 137) ^ 4 +
      118635038208 * (v - 137) ^ 3 + 9162992613888 * (v - 137) ^ 2 +
      281238174931968 * (v - 137) + 128100809843712 := by
    dsimp only [Q12Z, R12Z]; ring
  rw [hid]
  positivity

private lemma asymp12_impossible {m n : ℕ} (hnm : n < m) (hn : 62 ≤ n)
    (heq : P12 (2 * m + 13) = 25 * P12 (2 * n + 13)) : False := by
  set u : ℤ := 2 * (m : ℤ) + 13
  set v : ℤ := 2 * (n : ℤ) + 13
  have hv137 : 137 ≤ v := by omega
  have hv13 : 13 ≤ v := by omega
  have huv : v < u := by omega
  have hu11 : 11 ≤ u := by omega
  have heqZ : P12Z u = 25 * P12Z v := by
    have h1 := P12_cast (x := 2 * m + 13) (by omega)
    have h2 := P12_cast (x := 2 * n + 13) (by omega)
    have h3 : ((P12 (2 * m + 13) : ℕ) : ℤ) = ((25 * P12 (2 * n + 13) : ℕ) : ℤ) := by exact_mod_cast heq
    push_cast at h1 h2 h3
    linarith
  have hu_lt_2v : u < 2 * v := by
    by_contra hge
    push Not at hge
    have hmono := P12Z_mono (by omega) hge
    have h2v := P12Z_2v_gt hv13
    linarith
  have hsq_diff : (5 * Q12Z v) ^ 2 - Q12Z u ^ 2 = -25 * R12Z v + R12Z u := by
    have hsu := P12Z_sq u
    have hsv := P12Z_sq v
    nlinarith
  have hR_pos : 0 < -25 * R12Z v + R12Z u := by
    have h1 : -25 * R12Z v + R12Z u =
        2223936 * (25 * v ^ 4 - u ^ 4) - 73996416 * (25 * v ^ 2 - u ^ 2) + 11757436416 := by
      dsimp only [R12Z]; ring
    have hu4 : u ^ 4 < 16 * v ^ 4 := by nlinarith [show u ^ 2 < 4 * v ^ 2 by nlinarith]
    have hv2_ge : 169 ≤ v ^ 2 := by nlinarith
    have hu2_gt0 : 0 < u ^ 2 := by nlinarith
    have hmain : 73996416 * (25 * v ^ 2 - u ^ 2) < 2223936 * (25 * v ^ 4 - u ^ 4) := by
      nlinarith
    linarith
  have hR_ub : -25 * R12Z v + R12Z u < -24 * R12Z v := by
    have h1 : -25 * R12Z v + R12Z u - (-24 * R12Z v) =
        -(u ^ 2 - v ^ 2) * (2223936 * (u ^ 2 + v ^ 2) - 73996416) := by
      dsimp only [R12Z]; ring
    have h2 : 0 < u ^ 2 - v ^ 2 := by nlinarith
    have h3 : 0 < 2223936 * (u ^ 2 + v ^ 2) - 73996416 := by nlinarith
    nlinarith
  have hQu_pos : 0 < Q12Z u := Q12Z_pos (by omega)
  have hQv_pos : 0 < Q12Z v := Q12Z_pos hv13
  have hdiff_pos : 0 < 5 * Q12Z v - Q12Z u := by
    have hmul : (5 * Q12Z v - Q12Z u) * (5 * Q12Z v + Q12Z u) = (5 * Q12Z v) ^ 2 - Q12Z u ^ 2 := by ring
    nlinarith
  have hdiff_mod288 : (5 * Q12Z v - Q12Z u) % 288 = 0 := by
    have hov : Q12Z v % 288 = 0 := by
      have : v = 2 * ((n : ℤ) + 6) + 1 := by ring
      rw [this]; exact Q12Z_mod288 _
    have hou : Q12Z u % 288 = 0 := by
      have : u = 2 * ((m : ℤ) + 6) + 1 := by ring
      rw [this]; exact Q12Z_mod288 _
    omega
  set d : ℤ := (5 * Q12Z v - Q12Z u) / 288
  have hd_eq : 5 * Q12Z v - Q12Z u = 288 * d := by omega
  have hd_ge1 : 1 ≤ d := by omega
  have hprod_d : 288 * d * (10 * Q12Z v - 288 * d) = -25 * R12Z v + R12Z u := by
    have : 288 * d * (10 * Q12Z v - 288 * d) = (5 * Q12Z v) ^ 2 - Q12Z u ^ 2 := by
      rw [← hd_eq]; ring
    linarith
  have hd_lt : 288 * d < 5 * Q12Z v := by omega
  have hquad_d : 288 * (10 * Q12Z v - 288) ≤ 288 * d * (10 * Q12Z v - 288 * d) := by
    have hid : 288 * d * (10 * Q12Z v - 288 * d) - 288 * (10 * Q12Z v - 288) =
        288 * (d - 1) * (10 * Q12Z v - 288 * d - 288) := by ring
    have h1 : 0 ≤ d - 1 := by omega
    have h2 : 0 ≤ 10 * Q12Z v - 288 * d - 288 := by omega
    nlinarith
  have hpoly_neg : 2880 * Q12Z v + 24 * R12Z v - 82944 < 0 := by linarith
  have hpoly_pos : 0 < 2880 * Q12Z v + 24 * R12Z v - 82944 := poly12_pos hv137
  linarith

/-! ### Main Theorems -/

private lemma prod12_pos (n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 12, (n + i) := by
  have hP13 : 0 < P12 13 := by decide
  have hPpos : 0 < P12 (2 * n + 13) := lt_of_lt_of_le hP13 (P12_mono (by omega) (by omega))
  linarith [prod12_midpoint n]

/-- Unconditional length-12 product exclusion for ratio 25 (no disjointness hypothesis needed). -/
theorem length_twelve (m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 12, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 12, (n + i)) := by
  intro heq
  have hmid : P12 (2 * m + 13) = 25 * P12 (2 * n + 13) := by
    have hm := prod12_midpoint m
    have hn := prod12_midpoint n
    have hmul : 2 ^ 12 * (∏ i ∈ Finset.Icc 1 12, (m + i)) =
        25 * (2 ^ 12 * (∏ i ∈ Finset.Icc 1 12, (n + i))) := by
      calc 2 ^ 12 * (∏ i ∈ Finset.Icc 1 12, (m + i))
          = 2 ^ 12 * (25 * (∏ i ∈ Finset.Icc 1 12, (n + i))) := by rw [heq]
        _ = 25 * (2 ^ 12 * (∏ i ∈ Finset.Icc 1 12, (n + i))) := by ring
    linarith
  have hnm : n < m := by
    by_contra hle
    have hmono : P12 (2 * m + 13) ≤ P12 (2 * n + 13) := P12_mono (by omega) (by omega)
    have hpos : 0 < P12 (2 * n + 13) := by
      have : 0 < ∏ i ∈ Finset.Icc 1 12, (n + i) := prod12_pos n
      linarith [prod12_midpoint n]
    omega
  by_cases hn62 : 62 ≤ n
  · exact asymp12_impossible hnm hn62 hmid
  · exact checkBase12_sound base12_ok n (by omega) m hmid

/-- Exclusion of ratio 25 for length-12 consecutive blocks with `m ≥ n + 12` (`Finset.Icc` form). -/
theorem erdos686_n25_k12_Icc :
    ¬ ∃ (m n : ℕ), m ≥ n + 12 ∧ (∏ i ∈ Finset.Icc 1 12, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 12, (n + i)) := by
  rintro ⟨m, n, _, heq⟩
  exact length_twelve m n heq

/-- Exclusion of ratio 25 for length-12 consecutive blocks with `m ≥ n + 12` (`Finset.range` form). -/
theorem erdos686_n25_k12_range :
    ¬ ∃ (m n : ℕ), m ≥ n + 12 ∧
      (∏ i ∈ Finset.range 12, (m + i + 1)) = 25 * (∏ i ∈ Finset.range 12, (n + i + 1)) := by
  rintro ⟨m, n, hmn, heq⟩
  rw [prod12_range_eq_Icc m, prod12_range_eq_Icc n] at heq
  exact length_twelve m n heq

/-- Direct interface to the `k = 12` case of `Erdos686.erdos_686.variants.twenty_five` (no disjointness needed). -/
theorem no_ratio_twenty_five_twelve (m n : ℕ) :
    (25 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 12, (m + i)) / (∏ i ∈ Finset.Icc 1 12, (n + i)) := by
  intro h
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 12, (n + i) := prod12_pos n
  have hd : ((∏ i ∈ Finset.Icc 1 12, (n + i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hz := (eq_div_iff hd).mp h
  have hn : 25 * (∏ i ∈ Finset.Icc 1 12, (n + i)) = ∏ i ∈ Finset.Icc 1 12, (m + i) := by
    exact_mod_cast hz
  exact length_twelve m n hn.symm

/-- Existential target-shaped exclusion for `k = 12` matching `FormalConjectures.ErdosProblems.«686»`. -/
theorem no_sol_twenty_five_twelve :
    ¬ ∃ (n : ℕ), ∃ m ≥ n + 12,
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 12, (m + i)) / (∏ i ∈ Finset.Icc 1 12, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  exact no_ratio_twenty_five_twelve m n h

end Contribution.Erdos686TwelveTwentyFive
