import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Unconditional Exclusion of k = 8 for Erdős Problem #686 (N = 25)

Proves via polynomial square-completion (`P_8(x) = Q_8(x)^2 + R_8(x)`, `S = 1`),
exact `64`-divisibility (`64 ∣ Q_8(2k + 1)`), Taylor-shift positivity for `n ≥ 3` (`v ≥ 15`),
and kernel-checked finite bracketing for `0 ≤ n ≤ 2` that no natural numbers `m, n : ℕ`
(even without disjointness) satisfy
`∏ i ∈ Finset.Icc 1 8, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 8, (n + i)` or the corresponding
rational quotient equation `(25 : ℚ) = (∏ i ∈ Finset.Icc 1 8, (m + i)) / (∏ i ∈ Finset.Icc 1 8, (n + i))`.
-/

namespace Contribution.Erdos686EightTwentyFive

def P8 (x : ℕ) : ℕ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49)

def P8Z (x : ℤ) : ℤ := (x ^ 2 - 1) * (x ^ 2 - 9) * (x ^ 2 - 25) * (x ^ 2 - 49)
def Q8Z (x : ℤ) : ℤ := x ^ 4 - 42 * x ^ 2 + 105
def R8Z (x : ℤ) : ℤ := -4096 * x ^ 2

private lemma mul_lt_mul_nat {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hd : 0 < d) :
    a * c < b * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt hcd))
    (Nat.mul_lt_mul_of_pos_right hab hd)

private lemma P8_strictMono {a b : ℕ} (ha : 7 ≤ a) (hab : a < b) : P8 a < P8 b := by
  have hb : 7 ≤ b := by omega
  have hab2 : a * a < b * b := mul_lt_mul_nat hab hab (by omega)
  have ha2 : 49 ≤ a * a := Nat.mul_le_mul ha ha
  dsimp only [P8]
  have p1 := mul_lt_mul_nat (by omega : a * a - 1 < b * b - 1) (by omega : a * a - 9 < b * b - 9) (by omega)
  have p2 := mul_lt_mul_nat p1 (by omega : a * a - 25 < b * b - 25) (by omega)
  exact mul_lt_mul_nat p2 (by omega : a * a - 49 < b * b - 49) (by omega)

private lemma P8_mono {a b : ℕ} (ha : 7 ≤ a) (hab : a ≤ b) : P8 a ≤ P8 b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P8_strictMono ha hlt)

private lemma P8_cast {x : ℕ} (hx : 7 ≤ x) : (P8 x : ℤ) = P8Z (x : ℤ) := by
  have h49 : 49 ≤ x * x := Nat.mul_le_mul hx hx
  dsimp only [P8, P8Z]
  zify [show 1 ≤ x * x by omega, show 9 ≤ x * x by omega, show 25 ≤ x * x by omega, h49]
  ring

private lemma P8Z_strictMono {a b : ℤ} (ha : 7 ≤ a) (hab : a < b) : P8Z a < P8Z b := by
  have hlt : P8 a.toNat < P8 b.toNat := P8_strictMono (by omega) (by omega)
  have hza : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hzb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
  have hca := P8_cast (x := a.toNat) (by omega)
  have hcb := P8_cast (x := b.toNat) (by omega)
  rw [← hza, ← hzb, ← hca, ← hcb]
  exact Int.ofNat_lt.mpr hlt

private lemma P8Z_mono {a b : ℤ} (ha : 7 ≤ a) (hab : a ≤ b) : P8Z a ≤ P8Z b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P8Z_strictMono ha hlt)

private lemma prod8_midpoint (m : ℕ) :
    2 ^ 8 * (∏ i ∈ Finset.Icc 1 8, (m + i)) = P8 (2 * m + 9) := by
  have hIcc : Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  zify
  rw [P8_cast (by omega)]
  dsimp only [P8Z]
  push_cast
  ring

private lemma prod8_range_eq_Icc (m : ℕ) :
    (∏ i ∈ Finset.range 8, (m + i + 1)) = ∏ i ∈ Finset.Icc 1 8, (m + i) := by
  have hIcc : Finset.Icc 1 8 = (Finset.range 8).image (· + 1) := by decide
  rw [hIcc, Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-! ### Finite Bracket Verification for 0 ≤ n ≤ 2 -/

def findBracket8 (v : ℕ) : ℕ :=
  let rhs := 25 * P8 v
  let u0 := 2 * ((v * 149534878) / 200000000) + 1
  if P8 u0 < rhs then
    let u1 := u0 + 2
    if P8 u1 < rhs then u1 + 2 else u1
  else
    u0

def check8_v (v : ℕ) : Bool :=
  let rhs := 25 * P8 v
  let u := findBracket8 v
  decide (u ≥ 9 ∧ u % 2 = 1 ∧ P8 (u - 2) < rhs ∧ rhs < P8 u)

def checkBase8 : ℕ → Bool
  | 0 => check8_v 9
  | n + 1 => check8_v (2 * (n + 1) + 9) && checkBase8 n

private lemma check8_v_sound {v : ℕ} (hc : check8_v v = true) :
    ∀ m : ℕ, P8 (2 * m + 9) ≠ 25 * P8 v := by
  simp only [check8_v, decide_eq_true_eq] at hc
  rcases hc with ⟨hu9, hu_odd, hlo, hhi⟩
  intro m heq
  set u := findBracket8 v
  set x := 2 * m + 9
  by_cases hxu : x < u
  · have hle : x ≤ u - 2 := by omega
    have hpm : P8 x ≤ P8 (u - 2) := P8_mono (by omega) hle
    omega
  · have hge : u ≤ x := by omega
    have hpm : P8 u ≤ P8 x := P8_mono (by omega) hge
    omega

private lemma checkBase8_sound {N : ℕ} (h : checkBase8 N = true) :
    ∀ n ≤ N, ∀ m : ℕ, P8 (2 * m + 9) ≠ 25 * P8 (2 * n + 9) := by
  induction N with
  | zero =>
    intro n hn m
    have : n = 0 := by omega
    subst this
    exact check8_v_sound h m
  | succ k ih =>
    simp only [checkBase8, Bool.and_eq_true] at h
    intro n hn m
    rcases Nat.eq_or_lt_of_le hn with rfl | hlt
    · exact check8_v_sound h.1 m
    · exact ih h.2 n (by omega) m

private theorem base8_ok : checkBase8 2 = true := by decide +kernel

/-! ### Asymptotic Exclusion for n ≥ 3 (v ≥ 15) -/

private lemma P8Z_sq (x : ℤ) : P8Z x = Q8Z x ^ 2 + R8Z x := by
  dsimp only [P8Z, Q8Z, R8Z]
  ring

private lemma Q8Z_pos {v : ℤ} (hv : 9 ≤ v) : 0 < Q8Z v := by
  have ht : 0 ≤ v - 9 := by omega
  have hid : Q8Z v = (v - 9) ^ 4 + 36 * (v - 9) ^ 3 + 444 * (v - 9) ^ 2 + 2160 * (v - 9) + 3264 := by
    dsimp only [Q8Z]; ring
  rw [hid]
  positivity

private lemma Q8Z_mod64 (k : ℤ) : Q8Z (2 * k + 1) % 64 = 0 := by
  have hk_even : ∃ t : ℤ, k * (k + 1) = 2 * t := by
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨m * (2 * m + 1), ?_⟩; rw [hm]; ring
    · refine ⟨(2 * m + 1) * (m + 1), ?_⟩; rw [hm]; ring
  rcases hk_even with ⟨t, ht⟩
  have hid : Q8Z (2 * k + 1) = 16 * (k * (k + 1)) * (k * (k + 1) - 10) + 64 := by
    dsimp only [Q8Z]; ring
  rw [hid, ht]
  have hid2 : 16 * (2 * t) * (2 * t - 10) + 64 = 64 * (t ^ 2 - 5 * t + 1) := by ring
  rw [hid2]
  omega

private lemma P8Z_2v_gt {v : ℤ} (hv : 9 ≤ v) : 25 * P8Z v < P8Z (2 * v) := by
  have ht : 0 ≤ v - 9 := by omega
  have hid : P8Z (2 * v) - 25 * P8Z v =
      231 * (v - 9) ^ 8 + 16632 * (v - 9) ^ 7 + 520632 * (v - 9) ^ 6 + 9253440 * (v - 9) ^ 5 +
      102093264 * (v - 9) ^ 4 + 715454208 * (v - 9) ^ 3 + 3106589808 * (v - 9) ^ 2 +
      7631336160 * (v - 9) + 8107934625 := by
    dsimp only [P8Z]; ring
  linarith [show 0 < P8Z (2 * v) - 25 * P8Z v by rw [hid]; positivity]

private lemma poly8_pos {v : ℤ} (hv : 15 ≤ v) : 0 < 640 * Q8Z v + 24 * R8Z v - 4096 := by
  have ht : 0 ≤ v - 15 := by omega
  have hid : 640 * Q8Z v + 24 * R8Z v - 4096 =
      640 * (v - 15) ^ 4 + 38400 * (v - 15) ^ 3 + 738816 * (v - 15) ^ 2 +
      4884480 * (v - 15) + 4296704 := by
    dsimp only [Q8Z, R8Z]; ring
  rw [hid]
  positivity

private lemma asymp8_impossible {m n : ℕ} (hnm : n < m) (hn : 3 ≤ n)
    (heq : P8 (2 * m + 9) = 25 * P8 (2 * n + 9)) : False := by
  set u : ℤ := 2 * (m : ℤ) + 9
  set v : ℤ := 2 * (n : ℤ) + 9
  have hv15 : 15 ≤ v := by omega
  have hv9 : 9 ≤ v := by omega
  have huv : v < u := by omega
  have hu7 : 7 ≤ u := by omega
  have heqZ : P8Z u = 25 * P8Z v := by
    have h1 := P8_cast (x := 2 * m + 9) (by omega)
    have h2 := P8_cast (x := 2 * n + 9) (by omega)
    have h3 : ((P8 (2 * m + 9) : ℕ) : ℤ) = ((25 * P8 (2 * n + 9) : ℕ) : ℤ) := by exact_mod_cast heq
    push_cast at h1 h2 h3
    linarith
  have hu_lt_2v : u < 2 * v := by
    by_contra hge
    push Not at hge
    have hmono := P8Z_mono (by omega) hge
    have h2v := P8Z_2v_gt hv9
    linarith
  have hsq_diff : (5 * Q8Z v) ^ 2 - Q8Z u ^ 2 = -25 * R8Z v + R8Z u := by
    have hsu := P8Z_sq u
    have hsv := P8Z_sq v
    nlinarith
  have hR_pos : 0 < -25 * R8Z v + R8Z u := by
    have h1 : -25 * R8Z v + R8Z u = 4096 * (25 * v ^ 2 - u ^ 2) := by
      dsimp only [R8Z]; ring
    have h2 : u ^ 2 < (2 * v) ^ 2 := by nlinarith
    rw [h1]
    nlinarith
  have hR_ub : -25 * R8Z v + R8Z u < -24 * R8Z v := by
    have h1 : -25 * R8Z v + R8Z u - (-24 * R8Z v) = -4096 * (u ^ 2 - v ^ 2) := by
      dsimp only [R8Z]; ring
    have h2 : v ^ 2 < u ^ 2 := by nlinarith
    linarith
  have hQu_pos : 0 < Q8Z u := Q8Z_pos (by omega)
  have hQv_pos : 0 < Q8Z v := Q8Z_pos hv9
  have hdiff_pos : 0 < 5 * Q8Z v - Q8Z u := by
    have hmul : (5 * Q8Z v - Q8Z u) * (5 * Q8Z v + Q8Z u) = (5 * Q8Z v) ^ 2 - Q8Z u ^ 2 := by ring
    nlinarith
  have hdiff_mod64 : (5 * Q8Z v - Q8Z u) % 64 = 0 := by
    have hov : Q8Z v % 64 = 0 := by
      have : v = 2 * ((n : ℤ) + 4) + 1 := by ring
      rw [this]; exact Q8Z_mod64 _
    have hou : Q8Z u % 64 = 0 := by
      have : u = 2 * ((m : ℤ) + 4) + 1 := by ring
      rw [this]; exact Q8Z_mod64 _
    omega
  set d : ℤ := (5 * Q8Z v - Q8Z u) / 64
  have hd_eq : 5 * Q8Z v - Q8Z u = 64 * d := by omega
  have hd_ge1 : 1 ≤ d := by omega
  have hprod_d : 64 * d * (10 * Q8Z v - 64 * d) = -25 * R8Z v + R8Z u := by
    have : 64 * d * (10 * Q8Z v - 64 * d) = (5 * Q8Z v) ^ 2 - Q8Z u ^ 2 := by
      rw [← hd_eq]; ring
    linarith
  have hd_lt : 64 * d < 5 * Q8Z v := by omega
  have hquad_d : 64 * (10 * Q8Z v - 64) ≤ 64 * d * (10 * Q8Z v - 64 * d) := by
    have hid : 64 * d * (10 * Q8Z v - 64 * d) - 64 * (10 * Q8Z v - 64) =
        64 * (d - 1) * (10 * Q8Z v - 64 * d - 64) := by ring
    have h1 : 0 ≤ d - 1 := by omega
    have h2 : 0 ≤ 10 * Q8Z v - 64 * d - 64 := by omega
    nlinarith
  have hpoly_neg : 640 * Q8Z v + 24 * R8Z v - 4096 < 0 := by linarith
  have hpoly_pos : 0 < 640 * Q8Z v + 24 * R8Z v - 4096 := poly8_pos hv15
  linarith

/-! ### Main Theorems -/

private lemma prod8_pos (n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 8, (n + i) := by
  have hP9 : 0 < P8 9 := by decide
  have hPpos : 0 < P8 (2 * n + 9) := lt_of_lt_of_le hP9 (P8_mono (by omega) (by omega))
  linarith [prod8_midpoint n]

/-- Unconditional length-8 product exclusion for ratio 25 (no disjointness hypothesis needed). -/
theorem length_eight (m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 8, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 8, (n + i)) := by
  intro heq
  have hmid : P8 (2 * m + 9) = 25 * P8 (2 * n + 9) := by
    have hm := prod8_midpoint m
    have hn := prod8_midpoint n
    have hmul : 2 ^ 8 * (∏ i ∈ Finset.Icc 1 8, (m + i)) =
        25 * (2 ^ 8 * (∏ i ∈ Finset.Icc 1 8, (n + i))) := by
      calc 2 ^ 8 * (∏ i ∈ Finset.Icc 1 8, (m + i))
          = 2 ^ 8 * (25 * (∏ i ∈ Finset.Icc 1 8, (n + i))) := by rw [heq]
        _ = 25 * (2 ^ 8 * (∏ i ∈ Finset.Icc 1 8, (n + i))) := by ring
    linarith
  have hnm : n < m := by
    by_contra hle
    have hmono : P8 (2 * m + 9) ≤ P8 (2 * n + 9) := P8_mono (by omega) (by omega)
    have hpos : 0 < P8 (2 * n + 9) := by
      have : 0 < ∏ i ∈ Finset.Icc 1 8, (n + i) := prod8_pos n
      linarith [prod8_midpoint n]
    omega
  by_cases hn3 : 3 ≤ n
  · exact asymp8_impossible hnm hn3 hmid
  · exact checkBase8_sound base8_ok n (by omega) m hmid

/-- Exclusion of ratio 25 for length-8 consecutive blocks with `m ≥ n + 8` (`Finset.Icc` form). -/
theorem erdos686_n25_k8_Icc :
    ¬ ∃ (m n : ℕ), m ≥ n + 8 ∧ (∏ i ∈ Finset.Icc 1 8, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 8, (n + i)) := by
  rintro ⟨m, n, _, heq⟩
  exact length_eight m n heq

/-- Exclusion of ratio 25 for length-8 consecutive blocks with `m ≥ n + 8` (`Finset.range` form). -/
theorem erdos686_n25_k8_range :
    ¬ ∃ (m n : ℕ), m ≥ n + 8 ∧
      (∏ i ∈ Finset.range 8, (m + i + 1)) = 25 * (∏ i ∈ Finset.range 8, (n + i + 1)) := by
  rintro ⟨m, n, hmn, heq⟩
  rw [prod8_range_eq_Icc m, prod8_range_eq_Icc n] at heq
  exact length_eight m n heq

/-- Direct interface to the `k = 8` case of `Erdos686.erdos_686.variants.twenty_five` (no disjointness needed). -/
theorem no_ratio_twenty_five_eight (m n : ℕ) :
    (25 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 8, (m + i)) / (∏ i ∈ Finset.Icc 1 8, (n + i)) := by
  intro h
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 8, (n + i) := prod8_pos n
  have hd : ((∏ i ∈ Finset.Icc 1 8, (n + i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hz := (eq_div_iff hd).mp h
  have hn : 25 * (∏ i ∈ Finset.Icc 1 8, (n + i)) = ∏ i ∈ Finset.Icc 1 8, (m + i) := by
    exact_mod_cast hz
  exact length_eight m n hn.symm

/-- Existential target-shaped exclusion for `k = 8` matching `FormalConjectures.ErdosProblems.«686»`. -/
theorem no_sol_twenty_five_eight :
    ¬ ∃ (n : ℕ), ∃ m ≥ n + 8,
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 8, (m + i)) / (∏ i ∈ Finset.Icc 1 8, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  exact no_ratio_twenty_five_eight m n h

end Contribution.Erdos686EightTwentyFive
