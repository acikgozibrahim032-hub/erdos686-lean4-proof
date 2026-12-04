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
# Unconditional Exclusion of k = 10 for Erdős Problem #686 (N = 25)

Proves via scaled polynomial square-completion (`64 * P_10(x) = Q_10(x)^2 + R_10(x)`, `S = 8`),
exact `10`-divisibility (`2 ∣ 5 * Q_10(v) - Q_10(u)` from oddness and `5 ∣ Q_10(x)`),
Taylor-shift positivity for `n ≥ 9730` (`v ≥ 19471`), and kernel-checked finite bracketing
for `0 ≤ n ≤ 9729` (`decide +kernel`) that no natural numbers `m, n : ℕ`
(even without disjointness) satisfy
`∏ i ∈ Finset.Icc 1 10, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 10, (n + i)` or the corresponding
rational quotient equation `(25 : ℚ) = (∏ i ∈ Finset.Icc 1 10, (m + i)) / (∏ i ∈ Finset.Icc 1 10, (n + i))`.
-/

namespace Contribution.Erdos686TenTwentyFive

def P10 (x : ℕ) : ℕ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81)

def P10Z (x : ℤ) : ℤ :=
  (x ^ 2 - 1) * (x ^ 2 - 9) * (x ^ 2 - 25) * (x ^ 2 - 49) * (x ^ 2 - 81)

def Q10Z (x : ℤ) : ℤ := 8 * x ^ 5 - 660 * x ^ 3 + 7887 * x
def R10Z (x : ℤ) : ℤ := -649000 * x ^ 4 + 5457375 * x ^ 2 - 57153600

private lemma mul_lt_mul_nat {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hd : 0 < d) :
    a * c < b * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt hcd))
    (Nat.mul_lt_mul_of_pos_right hab hd)

private lemma P10_strictMono {a b : ℕ} (ha : 9 ≤ a) (hab : a < b) : P10 a < P10 b := by
  have hb : 9 ≤ b := by omega
  have hab2 : a * a < b * b := mul_lt_mul_nat hab hab (by omega)
  have ha2 : 81 ≤ a * a := Nat.mul_le_mul ha ha
  dsimp only [P10]
  have p1 := mul_lt_mul_nat (by omega : a * a - 1 < b * b - 1) (by omega : a * a - 9 < b * b - 9) (by omega)
  have p2 := mul_lt_mul_nat p1 (by omega : a * a - 25 < b * b - 25) (by omega)
  have p3 := mul_lt_mul_nat p2 (by omega : a * a - 49 < b * b - 49) (by omega)
  exact mul_lt_mul_nat p3 (by omega : a * a - 81 < b * b - 81) (by omega)

private lemma P10_mono {a b : ℕ} (ha : 9 ≤ a) (hab : a ≤ b) : P10 a ≤ P10 b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P10_strictMono ha hlt)

private lemma P10_cast {x : ℕ} (hx : 9 ≤ x) : (P10 x : ℤ) = P10Z (x : ℤ) := by
  have h81 : 81 ≤ x * x := Nat.mul_le_mul hx hx
  dsimp only [P10, P10Z]
  zify [show 1 ≤ x * x by omega, show 9 ≤ x * x by omega, show 25 ≤ x * x by omega,
    show 49 ≤ x * x by omega, h81]
  ring

private lemma P10Z_strictMono {a b : ℤ} (ha : 9 ≤ a) (hab : a < b) : P10Z a < P10Z b := by
  have hlt : P10 a.toNat < P10 b.toNat := P10_strictMono (by omega) (by omega)
  have hza : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hzb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
  have hca := P10_cast (x := a.toNat) (by omega)
  have hcb := P10_cast (x := b.toNat) (by omega)
  rw [← hza, ← hzb, ← hca, ← hcb]
  exact Int.ofNat_lt.mpr hlt

private lemma P10Z_mono {a b : ℤ} (ha : 9 ≤ a) (hab : a ≤ b) : P10Z a ≤ P10Z b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P10Z_strictMono ha hlt)

private lemma prod10_midpoint (m : ℕ) :
    2 ^ 10 * (∏ i ∈ Finset.Icc 1 10, (m + i)) = P10 (2 * m + 11) := by
  have hIcc : Finset.Icc 1 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  zify
  rw [P10_cast (by omega)]
  dsimp only [P10Z]
  push_cast
  ring

private lemma prod10_range_eq_Icc (m : ℕ) :
    (∏ i ∈ Finset.range 10, (m + i + 1)) = ∏ i ∈ Finset.Icc 1 10, (m + i) := by
  have hIcc : Finset.Icc 1 10 = (Finset.range 10).image (· + 1) := by decide
  rw [hIcc, Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-! ### Finite Bracket Verification for 0 ≤ n ≤ 9729 -/

def findBracket10 (v : ℕ) : ℕ :=
  let rhs := 25 * P10 v
  let u0 := 2 * ((v * 137972966) / 200000000) + 1
  if P10 u0 < rhs then
    let u1 := u0 + 2
    if P10 u1 < rhs then u1 + 2 else u1
  else
    u0

def check10_v (v : ℕ) : Bool :=
  let rhs := 25 * P10 v
  let u := findBracket10 v
  decide (u ≥ 11 ∧ u % 2 = 1 ∧ P10 (u - 2) < rhs ∧ rhs < P10 u)

def stepBase10 (n : ℕ) : Bool := check10_v (2 * n + 11)

def checkBlock10 (stepFn : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepFn (start + k) && checkBlock10 stepFn start k

def checkGrid10 (stepFn : ℕ → Bool) (start blockSize : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 => checkBlock10 stepFn (start + b * blockSize) blockSize && checkGrid10 stepFn start blockSize b

private theorem base10_main_ok : checkGrid10 stepBase10 0 1000 9 = true := by decide +kernel
private theorem base10_tail_ok : checkBlock10 stepBase10 9000 730 = true := by decide +kernel

private lemma check10_v_sound {v : ℕ} (hc : check10_v v = true) :
    ∀ m : ℕ, P10 (2 * m + 11) ≠ 25 * P10 v := by
  simp only [check10_v, decide_eq_true_eq] at hc
  rcases hc with ⟨hu11, hu_odd, hlo, hhi⟩
  intro m heq
  set u := findBracket10 v
  set x := 2 * m + 11
  by_cases hxu : x < u
  · have hle : x ≤ u - 2 := by omega
    have hpm : P10 x ≤ P10 (u - 2) := P10_mono (by omega) hle
    omega
  · have hge : u ≤ x := by omega
    have hpm : P10 u ≤ P10 x := P10_mono (by omega) hge
    omega

private lemma checkBlock10_sound {f : ℕ → Bool} {start k : ℕ} (h : checkBlock10 f start k = true) :
    ∀ j < k, f (start + j) = true := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    simp only [checkBlock10, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
    · exact h.1
    · exact ih h.2 j hlt

private lemma checkGrid10_sound {f : ℕ → Bool} {start bs b : ℕ} (h : checkGrid10 f start bs b = true) :
    ∀ j < b * bs, f (start + j) = true := by
  induction b with
  | zero => intro j hj; simp at hj
  | succ b ih =>
    simp only [checkGrid10, Bool.and_eq_true] at h
    intro j hj
    by_cases hlt : j < b * bs
    · exact ih h.2 j hlt
    · have hj_ge : b * bs ≤ j := Nat.le_of_not_lt hlt
      have hsub : j - b * bs < bs := by
        have : (b + 1) * bs = b * bs + bs := by ring
        omega
      have hstep := checkBlock10_sound h.1 (j - b * bs) hsub
      have heq : start + b * bs + (j - b * bs) = start + j := by omega
      rwa [heq] at hstep

private lemma base10_lt_sound {n : ℕ} (hn : n < 9730) :
    ∀ m : ℕ, P10 (2 * m + 11) ≠ 25 * P10 (2 * n + 11) := by
  by_cases h9000 : n < 9000
  · have hstep := checkGrid10_sound base10_main_ok n (by omega)
    simpa [stepBase10] using check10_v_sound hstep
  · have hstep := checkBlock10_sound base10_tail_ok (n - 9000) (by omega)
    have heq : 9000 + (n - 9000) = n := by omega
    rw [heq] at hstep
    simpa [stepBase10] using check10_v_sound hstep

/-! ### Asymptotic Exclusion for n ≥ 9730 (v ≥ 19471) -/

private lemma P10Z_sq (x : ℤ) : 64 * P10Z x = Q10Z x ^ 2 + R10Z x := by
  dsimp only [P10Z, Q10Z, R10Z]
  ring

private lemma Q10Z_pos {v : ℤ} (hv : 11 ≤ v) : 0 < Q10Z v := by
  have ht : 0 ≤ v - 11 := by omega
  have hid : Q10Z v =
      8 * (v - 11) ^ 5 + 440 * (v - 11) ^ 4 + 9020 * (v - 11) ^ 3 +
      84700 * (v - 11) ^ 2 + 353947 * (v - 11) + 496705 := by
    dsimp only [Q10Z]; ring
  rw [hid]
  positivity

private lemma Q10Z_odd (k : ℤ) : Q10Z (2 * k + 1) % 2 = 1 := by
  dsimp only [Q10Z]
  have hid : 8 * (2 * k + 1) ^ 5 - 660 * (2 * k + 1) ^ 3 + 7887 * (2 * k + 1) =
      2 * (128 * k ^ 5 + 320 * k ^ 4 - 2320 * k ^ 3 - 3640 * k ^ 2 + 6017 * k + 3617) + 1 := by
    ring
  rw [hid]
  omega

private lemma Q10Z_mod5 (x : ℤ) : Q10Z x % 5 = 0 := by
  set q := x / 5
  set r := x % 5
  have hqr : x = 5 * q + r := by omega
  have hr0 : 0 ≤ r := Int.emod_nonneg x (by norm_num)
  have hr5 : r < 5 := Int.emod_lt_of_pos x (by norm_num)
  dsimp only [Q10Z]
  rw [hqr]
  interval_cases r <;> ring_nf <;> omega

private lemma P10Z_2v_gt {v : ℤ} (hv : 11 ≤ v) : 25 * P10Z v < P10Z (2 * v) := by
  have ht : 0 ≤ v - 11 := by omega
  have hid : P10Z (2 * v) - 25 * P10Z v =
      999 * (v - 11) ^ 10 + 109890 * (v - 11) ^ 9 + 5401440 * (v - 11) ^ 8 +
      156206160 * (v - 11) ^ 7 + 2942744112 * (v - 11) ^ 6 + 37725922080 * (v - 11) ^ 5 +
      333215768160 * (v - 11) ^ 4 + 2001549939840 * (v - 11) ^ 3 +
      7822148542164 * (v - 11) ^ 2 + 17952468308280 * (v - 11) + 18367784197875 := by
    dsimp only [P10Z]; ring
  linarith [show 0 < P10Z (2 * v) - 25 * P10Z v by rw [hid]; positivity]

private lemma poly10_pos {v : ℤ} (hv : 19471 ≤ v) : 0 < 100 * Q10Z v + 24 * R10Z v - 100 := by
  have ht : 0 ≤ v - 19471 := by omega
  have hid : 100 * Q10Z v + 24 * R10Z v - 100 =
      800 * (v - 19471) ^ 5 + 62308000 * (v - 19471) ^ 4 +
      1819837478000 * (v - 19471) ^ 3 + 23623711808111000 * (v - 19471) ^ 2 +
      115009035002427984700 * (v - 19471) + 114547937465300647000 := by
    dsimp only [Q10Z, R10Z]; ring
  rw [hid]
  positivity

private lemma asymp10_impossible {m n : ℕ} (hnm : n < m) (hn : 9730 ≤ n)
    (heq : P10 (2 * m + 11) = 25 * P10 (2 * n + 11)) : False := by
  set u : ℤ := 2 * (m : ℤ) + 11
  set v : ℤ := 2 * (n : ℤ) + 11
  have hv19471 : 19471 ≤ v := by omega
  have hv11 : 11 ≤ v := by omega
  have huv : v < u := by omega
  have hu9 : 9 ≤ u := by omega
  have heqZ : P10Z u = 25 * P10Z v := by
    have h1 := P10_cast (x := 2 * m + 11) (by omega)
    have h2 := P10_cast (x := 2 * n + 11) (by omega)
    have h3 : ((P10 (2 * m + 11) : ℕ) : ℤ) = ((25 * P10 (2 * n + 11) : ℕ) : ℤ) := by exact_mod_cast heq
    push_cast at h1 h2 h3
    linarith
  have hu_lt_2v : u < 2 * v := by
    by_contra hge
    push Not at hge
    have hmono := P10Z_mono (by omega) hge
    have h2v := P10Z_2v_gt hv11
    linarith
  have hsq_diff : (5 * Q10Z v) ^ 2 - Q10Z u ^ 2 = -25 * R10Z v + R10Z u := by
    have hsu := P10Z_sq u
    have hsv := P10Z_sq v
    nlinarith
  have hR_pos : 0 < -25 * R10Z v + R10Z u := by
    have h1 : -25 * R10Z v + R10Z u =
        649000 * (25 * v ^ 4 - u ^ 4) - 5457375 * (25 * v ^ 2 - u ^ 2) + 1371686400 := by
      dsimp only [R10Z]; ring
    have hu2_lt : u ^ 2 < 4 * v ^ 2 := by nlinarith
    have hu4_lt : u ^ 4 < 16 * v ^ 4 := by nlinarith
    have hv2_ge : 121 ≤ v ^ 2 := by nlinarith
    have hu2_pos : 0 < u ^ 2 := by nlinarith
    have hmain : 5457375 * (25 * v ^ 2 - u ^ 2) < 649000 * (25 * v ^ 4 - u ^ 4) := by
      nlinarith
    linarith
  have hR_ub : -25 * R10Z v + R10Z u < -24 * R10Z v := by
    have h1 : -25 * R10Z v + R10Z u - (-24 * R10Z v) =
        -(u ^ 2 - v ^ 2) * (649000 * (u ^ 2 + v ^ 2) - 5457375) := by
      dsimp only [R10Z]; ring
    have h2 : 0 < u ^ 2 - v ^ 2 := by nlinarith
    have h3 : 0 < 649000 * (u ^ 2 + v ^ 2) - 5457375 := by nlinarith
    nlinarith
  have hQu_pos : 0 < Q10Z u := Q10Z_pos (by omega)
  have hQv_pos : 0 < Q10Z v := Q10Z_pos hv11
  have hdiff_pos : 0 < 5 * Q10Z v - Q10Z u := by
    have hmul : (5 * Q10Z v - Q10Z u) * (5 * Q10Z v + Q10Z u) = (5 * Q10Z v) ^ 2 - Q10Z u ^ 2 := by ring
    nlinarith
  have hdiff_mod10 : (5 * Q10Z v - Q10Z u) % 10 = 0 := by
    have hov : Q10Z v % 2 = 1 := by
      have : v = 2 * ((n : ℤ) + 5) + 1 := by ring
      rw [this]; exact Q10Z_odd _
    have hou : Q10Z u % 2 = 1 := by
      have : u = 2 * ((m : ℤ) + 5) + 1 := by ring
      rw [this]; exact Q10Z_odd _
    have h5u : Q10Z u % 5 = 0 := Q10Z_mod5 u
    omega
  set d : ℤ := (5 * Q10Z v - Q10Z u) / 10
  have hd_eq : 5 * Q10Z v - Q10Z u = 10 * d := by omega
  have hd_ge1 : 1 ≤ d := by omega
  have hprod_d : 10 * d * (10 * Q10Z v - 10 * d) = -25 * R10Z v + R10Z u := by
    have : 10 * d * (10 * Q10Z v - 10 * d) = (5 * Q10Z v) ^ 2 - Q10Z u ^ 2 := by
      rw [← hd_eq]; ring
    linarith
  have hd_lt : 10 * d < 5 * Q10Z v := by omega
  have hquad_d : 10 * (10 * Q10Z v - 10) ≤ 10 * d * (10 * Q10Z v - 10 * d) := by
    have hid : 10 * d * (10 * Q10Z v - 10 * d) - 10 * (10 * Q10Z v - 10) =
        10 * (d - 1) * (10 * Q10Z v - 10 * d - 10) := by ring
    have h1 : 0 ≤ d - 1 := by omega
    have h2 : 0 ≤ 10 * Q10Z v - 10 * d - 10 := by omega
    nlinarith
  have hpoly_neg : 100 * Q10Z v + 24 * R10Z v - 100 < 0 := by linarith
  have hpoly_pos : 0 < 100 * Q10Z v + 24 * R10Z v - 100 := poly10_pos hv19471
  linarith

/-! ### Main Theorems -/

private lemma prod10_pos (n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 10, (n + i) := by
  have hP11 : 0 < P10 11 := by decide
  have hPpos : 0 < P10 (2 * n + 11) := lt_of_lt_of_le hP11 (P10_mono (by omega) (by omega))
  linarith [prod10_midpoint n]

/-- Unconditional length-10 product exclusion for ratio 25 (no disjointness hypothesis needed). -/
theorem length_ten (m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 10, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 10, (n + i)) := by
  intro heq
  have hmid : P10 (2 * m + 11) = 25 * P10 (2 * n + 11) := by
    have hm := prod10_midpoint m
    have hn := prod10_midpoint n
    have hmul : 2 ^ 10 * (∏ i ∈ Finset.Icc 1 10, (m + i)) =
        25 * (2 ^ 10 * (∏ i ∈ Finset.Icc 1 10, (n + i))) := by
      calc 2 ^ 10 * (∏ i ∈ Finset.Icc 1 10, (m + i))
          = 2 ^ 10 * (25 * (∏ i ∈ Finset.Icc 1 10, (n + i))) := by rw [heq]
        _ = 25 * (2 ^ 10 * (∏ i ∈ Finset.Icc 1 10, (n + i))) := by ring
    linarith
  have hnm : n < m := by
    by_contra hle
    have hmono : P10 (2 * m + 11) ≤ P10 (2 * n + 11) := P10_mono (by omega) (by omega)
    have hpos : 0 < P10 (2 * n + 11) := by
      have : 0 < ∏ i ∈ Finset.Icc 1 10, (n + i) := prod10_pos n
      linarith [prod10_midpoint n]
    omega
  by_cases hn9730 : 9730 ≤ n
  · exact asymp10_impossible hnm hn9730 hmid
  · exact base10_lt_sound (by omega) m hmid

/-- Exclusion of ratio 25 for length-10 consecutive blocks with `m ≥ n + 10` (`Finset.Icc` form). -/
theorem erdos686_n25_k10_Icc :
    ¬ ∃ (m n : ℕ), m ≥ n + 10 ∧ (∏ i ∈ Finset.Icc 1 10, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 10, (n + i)) := by
  rintro ⟨m, n, _, heq⟩
  exact length_ten m n heq

/-- Exclusion of ratio 25 for length-10 consecutive blocks with `m ≥ n + 10` (`Finset.range` form). -/
theorem erdos686_n25_k10_range :
    ¬ ∃ (m n : ℕ), m ≥ n + 10 ∧
      (∏ i ∈ Finset.range 10, (m + i + 1)) = 25 * (∏ i ∈ Finset.range 10, (n + i + 1)) := by
  rintro ⟨m, n, hmn, heq⟩
  rw [prod10_range_eq_Icc m, prod10_range_eq_Icc n] at heq
  exact length_ten m n heq

/-- Direct interface to the `k = 10` case of `Erdos686.erdos_686.variants.twenty_five` (no disjointness needed). -/
theorem no_ratio_twenty_five_ten (m n : ℕ) :
    (25 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 10, (m + i)) / (∏ i ∈ Finset.Icc 1 10, (n + i)) := by
  intro h
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 10, (n + i) := prod10_pos n
  have hd : ((∏ i ∈ Finset.Icc 1 10, (n + i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hz := (eq_div_iff hd).mp h
  have hn : 25 * (∏ i ∈ Finset.Icc 1 10, (n + i)) = ∏ i ∈ Finset.Icc 1 10, (m + i) := by
    exact_mod_cast hz
  exact length_ten m n hn.symm

/-- Existential target-shaped exclusion for `k = 10` matching `FormalConjectures.ErdosProblems.«686»`. -/
theorem no_sol_twenty_five_ten :
    ¬ ∃ (n : ℕ), ∃ m ≥ n + 10,
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 10, (m + i)) / (∏ i ∈ Finset.Icc 1 10, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  exact no_ratio_twenty_five_ten m n h

end Contribution.Erdos686TenTwentyFive
