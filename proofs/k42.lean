import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat

/-!
# Unconditional Exclusion of k = 42 for Erdős Problem #686 (N = 25)

Proves via exact scaled polynomial square-completion (`68719476736 * P_42(x) = Q_42(x)^2 + R_42(x)`, `S = 262144`),
modular congruence (`1500282 ∣ 5 * Q_42(2*b + 1) - Q_42(2*a + 1)` from `Q_42(2*a + 1) ≡ 1 [MOD 2]`
and `2187 ∣ Q_42(x)`, `343 ∣ Q_42(x)`), Level-1 Taylor-shift positivity above `v_0 = 2516412910686858690420444848673`,
an exact 21th-power sandwich (`(x^2 - 588)^21 < P_42(x) < (x^2 - 587)^21`)
feeding a 56-window continued-fraction lattice elimination across `644 ≤ v < 2516412910686858690420444848673`
(`decide +kernel`), and finite bracket verification over `0 ≤ n < 514` (`decide +kernel`),
that no integers `m, n : ℕ` satisfy `∏ i ∈ Finset.Icc 1 42, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 42, (n + i)`
(nor `Finset.range 42`, nor rational quotient `25`).
-/

namespace Contribution.Erdos686FortyTwoTwentyFive

def P42 (x : ℕ) : ℕ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) * (x2 - 529) *
    (x2 - 625) * (x2 - 729) * (x2 - 841) * (x2 - 961) * (x2 - 1089) * (x2 - 1225) *
    (x2 - 1369) * (x2 - 1521) * (x2 - 1681)

def P42Z (x : ℤ) : ℤ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) * (x2 - 529) *
    (x2 - 625) * (x2 - 729) * (x2 - 841) * (x2 - 961) * (x2 - 1089) * (x2 - 1225) *
    (x2 - 1369) * (x2 - 1521) * (x2 - 1681)

def Q42Z (x : ℤ) : ℤ :=
  262144 * x ^ 21 - 1617559552 * x ^ 19 + 4135695384576 * x ^ 17 - 5706350995521536 * x ^ 15 + 4640350357706233856 * x ^ 13 - 2282553833866833644544 * x ^ 11 + 671398101033448523119360 * x ^ 9 - 112882407910528201993280128 * x ^ 7 + 9680391819472991540796591768 * x ^ 5 - 631688102624983828822393621788 * x ^ 3 - 424056468885429021367036551794127 * x

def R42Z (x : ℤ) : ℤ :=
  -366079940326223512560511784014546345918464 * x ^ 20 + 1662081398743442766831405227488748789556412416 * x ^ 18 - 3065025401705631291176162183372104188323993812992 * x ^ 16 + 2969495465294909804788506838712587816078154967441408 * x ^ 14 - 1635900931076125848630099588615500504977270664534722560 * x ^ 12 + 518478262035634680467669554830370917731199795011886097344 * x ^ 10 - 91646532014349200528202286221820412140760615744527367125440 * x ^ 8 + 8022936809467212472852263984418116703600345679537147218177728 * x ^ 6 - 538567671920286601707625870167425128008391638359007672216718152 * x ^ 4 - 179809451434597953907120369239979716273567431434459248733567692129 * x ^ 2 - 11816493851825960677788043623046447946092897779056640000000000

def negR42_s5 (t : ℤ) : ℤ :=
  366079940326223512560511784014546345918464 * t ^ 20 + 2518629989444417766416321074020078859919032320 * t ^ 19 + 8124509595984776923571327335338337791683787227136 * t ^ 18 + 16329879197215751938796497010277621681824849127800832 * t ^ 17 + 22923872551064072604508929505904443445761704957648568320 * t ^ 16 + 23876502099398288075469513880141220815425863323624685961216 * t ^ 15 + 19132484539167445365765950501870521062522258972997968187097088 * t ^ 14 + 12069074676642360138983880736468630989526364003283628945362124800 * t ^ 13 + 6082256924338091572923333178146715910903374743671636489131064819712 * t ^ 12 + 2470716003294364765317853844785050313838946776929108027594579271221248 * t ^ 11 + 812629634479838462680923338015264517248612614729369735305672236633948160 * t ^ 10 + 216552524554347774795013799339888458999039280893163524078271390601889972224 * t ^ 9 + 46617303440596200111477046388287991047856945902565997128074221251403775475712 * t ^ 8 + 8051652514629448618945210346545487701218382329447231104209454263184170816634880 * t ^ 7 + 1103188879803385117427670723481126728395930696541584831002842759797495541050376192 * t ^ 6 + 117857557218764948507227845347861925771409846486515280709605293323255523083412307968 * t ^ 5 + 9568828365542960033960020321437260819365046505836328528978544763875560336259232563200 * t ^ 4 + 567763806662037746683379704658941776042055081401083466682987762356108363313781516795904 * t ^ 3 + 23104479351502651027016364695427270796267531324142557805094410998276452070551562563354624 * t ^ 2 + 573459527960434494082225021723708087315934057644643543427220985064883635712874630243942400 * t + 6514029733383025016301549863466140695132397469904700179033330064066046722064511464898560000

def D2 : ℤ := 10000000000000000000000000000000000000000000000000000000000000000000000
def M2_lo : ℤ := 11656510838719691042258451793121271761726573219621449774031310304179289
def M2_hi : ℤ := 11656510838719691042258451793121271761726573219621449774031310304179290
def D1 : ℤ := 10000000000000000000000000000000000000000000000000000000000000000000000
def A_lo : ℤ := 10796532238973628444494464796840261447080232254772265468913038559930843
def A_hi : ℤ := 10796532238973628444494464796840261447080232254772265468913038559930844

private lemma mul_lt_mul_nat {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hd : 0 < d) :
    a * c < b * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt hcd))
    (Nat.mul_lt_mul_of_pos_right hab hd)

private lemma P42_strictMono {a b : ℕ} (ha : 41 ≤ a) (hab : a < b) : P42 a < P42 b := by
  have hb : 41 ≤ b := by omega
  have hab2 : a * a < b * b := mul_lt_mul_nat hab hab (by omega)
  have ha2 : 1681 ≤ a * a := Nat.mul_le_mul ha ha
  dsimp only [P42]
  have p1 := mul_lt_mul_nat (by omega : a * a - 1 < b * b - 1) (by omega : a * a - 9 < b * b - 9) (by omega)
  have p2 := mul_lt_mul_nat p1 (by omega : a * a - 25 < b * b - 25) (by omega)
  have p3 := mul_lt_mul_nat p2 (by omega : a * a - 49 < b * b - 49) (by omega)
  have p4 := mul_lt_mul_nat p3 (by omega : a * a - 81 < b * b - 81) (by omega)
  have p5 := mul_lt_mul_nat p4 (by omega : a * a - 121 < b * b - 121) (by omega)
  have p6 := mul_lt_mul_nat p5 (by omega : a * a - 169 < b * b - 169) (by omega)
  have p7 := mul_lt_mul_nat p6 (by omega : a * a - 225 < b * b - 225) (by omega)
  have p8 := mul_lt_mul_nat p7 (by omega : a * a - 289 < b * b - 289) (by omega)
  have p9 := mul_lt_mul_nat p8 (by omega : a * a - 361 < b * b - 361) (by omega)
  have p10 := mul_lt_mul_nat p9 (by omega : a * a - 441 < b * b - 441) (by omega)
  have p11 := mul_lt_mul_nat p10 (by omega : a * a - 529 < b * b - 529) (by omega)
  have p12 := mul_lt_mul_nat p11 (by omega : a * a - 625 < b * b - 625) (by omega)
  have p13 := mul_lt_mul_nat p12 (by omega : a * a - 729 < b * b - 729) (by omega)
  have p14 := mul_lt_mul_nat p13 (by omega : a * a - 841 < b * b - 841) (by omega)
  have p15 := mul_lt_mul_nat p14 (by omega : a * a - 961 < b * b - 961) (by omega)
  have p16 := mul_lt_mul_nat p15 (by omega : a * a - 1089 < b * b - 1089) (by omega)
  have p17 := mul_lt_mul_nat p16 (by omega : a * a - 1225 < b * b - 1225) (by omega)
  have p18 := mul_lt_mul_nat p17 (by omega : a * a - 1369 < b * b - 1369) (by omega)
  have p19 := mul_lt_mul_nat p18 (by omega : a * a - 1521 < b * b - 1521) (by omega)
  exact mul_lt_mul_nat p19 (by omega : a * a - 1681 < b * b - 1681) (by omega)

private lemma P42_mono {a b : ℕ} (ha : 41 ≤ a) (hab : a ≤ b) : P42 a ≤ P42 b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P42_strictMono ha hlt)

private lemma P42_cast {x : ℕ} (hx : 41 ≤ x) : (P42 x : ℤ) = P42Z (x : ℤ) := by
  have h1681 : 1681 ≤ x * x := Nat.mul_le_mul hx hx
  dsimp only [P42, P42Z]
  zify [show 1 ≤ x * x by omega, show 9 ≤ x * x by omega, show 25 ≤ x * x by omega, show 49 ≤ x * x by omega, show 81 ≤ x * x by omega, show 121 ≤ x * x by omega, show 169 ≤ x * x by omega, show 225 ≤ x * x by omega, show 289 ≤ x * x by omega, show 361 ≤ x * x by omega, show 441 ≤ x * x by omega, show 529 ≤ x * x by omega, show 625 ≤ x * x by omega, show 729 ≤ x * x by omega, show 841 ≤ x * x by omega, show 961 ≤ x * x by omega, show 1089 ≤ x * x by omega, show 1225 ≤ x * x by omega, show 1369 ≤ x * x by omega, show 1521 ≤ x * x by omega, h1681]

private lemma prod42_midpoint (m : ℕ) :
    2 ^ 42 * (∏ i ∈ Finset.Icc 1 42, (m + i)) = P42 (2 * m + 43) := by
  have hIcc : Finset.Icc 1 42 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  zify
  rw [P42_cast (by omega)]
  dsimp only [P42Z]
  push_cast
  ring

private lemma prod42_range_eq_Icc (m : ℕ) :
    (∏ i ∈ Finset.range 42, (m + i + 1)) = ∏ i ∈ Finset.Icc 1 42, (m + i) := by
  have hIcc : Finset.Icc 1 42 = (Finset.range 42).image (· + 1) := by decide
  rw [hIcc, Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-! ## 1. Finite Bracket Verification for 0 ≤ n < 514 -/

def advanceBracket42 (rhs u : ℕ) : ℕ → ℕ
  | 0 => u
  | fuel + 1 => if P42 u < rhs then advanceBracket42 rhs (u + 2) fuel else u

def findBracket42 (v : ℕ) : ℕ :=
  let rhs := 25 * P42 v
  let u0 := if v < 250 then v + 2 else 2 * ((v * 10796532238) / 20000000000) - 1
  advanceBracket42 rhs u0 40

def check42_v (v : ℕ) : Bool :=
  let rhs := 25 * P42 v
  let u := findBracket42 v
  decide (u ≥ 43 ∧ u % 2 = 1 ∧ P42 (u - 2) < rhs ∧ rhs < P42 u)

def stepBase42 (n : ℕ) : Bool := check42_v (2 * n + 43)

def checkBlock (stepFn : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepFn (start + k) && checkBlock stepFn start k

theorem base42_ok : checkBlock stepBase42 0 514 = true := by
  decide +kernel

private lemma check42_v_sound {v : ℕ} (hc : check42_v v = true) :
    ∀ m : ℕ, P42 (2 * m + 43) ≠ 25 * P42 v := by
  simp only [check42_v, decide_eq_true_eq] at hc
  rcases hc with ⟨hu43, hu_odd, hlo, hhi⟩
  intro m heq
  set u := findBracket42 v
  set x := 2 * m + 43
  by_cases hxu : x < u
  · have hle : x ≤ u - 2 := by omega
    have hpm : P42 x ≤ P42 (u - 2) := P42_mono (by omega) hle
    omega
  · have hge : u ≤ x := by omega
    have hpm : P42 u ≤ P42 x := P42_mono (by omega) hge
    omega

private lemma checkBlock_sound {f : ℕ → Bool} {start k : ℕ} (h : checkBlock f start k = true) :
    ∀ j < k, f (start + j) = true := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    simp only [checkBlock, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
    · exact h.1
    · exact ih h.2 j hlt

private lemma base42_excl : ∀ n < 514, ∀ m : ℕ, P42 (2 * m + 43) ≠ 25 * P42 (2 * n + 43) := by
  intro n hn m
  have hcell := checkBlock_sound base42_ok n hn
  simp only [Nat.zero_add, stepBase42] at hcell
  exact check42_v_sound hcell m

/-! ## 2. Exact 21th-Power Sandwich & Continued-Fraction Lattice Exclusion (644 ≤ v < 2516412910686858690420444848673) -/

def checkPair42 (v u : ℤ) : Bool :=
  if v < 644 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1 then true
  else if ¬ (M2_lo * (v * v - 588) < D2 * (u * u - 587) ∧
             D2 * (u * u - 588) < M2_hi * (v * v - 587)) then true
  else decide (P42 u.toNat ≠ 25 * P42 v.toNat)

def checkRangeA (pk qk pk1 qk1 B A_lo_w : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let A := A_lo_w + (k : ℤ)
    checkPair42 (A * qk + B * qk1) (A * pk + B * pk1) && checkRangeA pk qk pk1 qk1 B A_lo_w k

def checkRangeB (pk qk pk1 qk1 det : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let b : ℤ := -(k : ℤ)
    let B : ℤ := b * det
    let A_lo_w : ℤ := (qk - B * qk1) / qk
    let A_hi_w : ℤ := (qk1 - B * qk1) / qk
    let len : ℕ := (A_hi_w - A_lo_w).toNat + 1
    checkRangeA pk qk pk1 qk1 B A_lo_w len && checkRangeB pk qk pk1 qk1 det k

def checkWindow (pk qk pk1 qk1 det : ℤ) : Bool :=
  decide (0 < qk ∧ qk < qk1 ∧ (det = 1 ∨ det = -1) ∧ pk1 * qk - pk * qk1 = det ∧
    -D1 < (qk * A_lo - D1 * pk) * qk1 ∧ (qk * A_hi - D1 * pk) * qk1 < D1) &&
  checkRangeB pk qk pk1 qk1 det 48

def checkChain (lo : ℤ) : List (ℤ × ℤ × ℤ × ℤ × ℤ) → ℤ → Bool
  | [], hi => decide (hi ≤ lo)
  | (pk, qk, pk1, qk1, det) :: rest, hi =>
    decide (qk ≤ lo) && checkWindow pk qk pk1 qk1 det && checkChain qk1 rest hi

def cfWindows42 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (122, 113, 1247, 1155, 1),
  (1247, 1155, 1369, 1268, -1),
  (1369, 1268, 2616, 2423, 1),
  (2616, 2423, 3985, 3691, -1),
  (3985, 3691, 18556, 17187, 1),
  (18556, 17187, 22541, 20878, -1),
  (22541, 20878, 108720, 100699, 1),
  (108720, 100699, 131261, 121577, -1),
  (131261, 121577, 502503, 465430, 1),
  (502503, 465430, 633764, 587007, -1),
  (633764, 587007, 3037559, 2813458, 1),
  (3037559, 2813458, 3671323, 3400465, -1),
  (3671323, 3400465, 6708882, 6213923, 1),
  (6708882, 6213923, 37215733, 34470080, -1),
  (37215733, 34470080, 118356081, 109624163, 1),
  (118356081, 109624163, 3942966406, 3652067459, -1),
  (3942966406, 3652067459, 8004288893, 7413759081, 1),
  (8004288893, 7413759081, 91990144229, 85203417350, -1),
  (91990144229, 85203417350, 99994433122, 92617176431, 1),
  (99994433122, 92617176431, 591962309839, 548289299505, -1),
  (591962309839, 548289299505, 691956742961, 640906475936, 1),
  (691956742961, 640906475936, 3359789281683, 3111915203249, -1),
  (3359789281683, 3111915203249, 77967110221670, 72214956150663, 1),
  (77967110221670, 72214956150663, 81326899503353, 75326871353912, -1),
  (81326899503353, 75326871353912, 728582306248494, 674829926981959, 1),
  (728582306248494, 674829926981959, 809909205751847, 750156798335871, -1),
  (809909205751847, 750156798335871, 4778128335007729, 4425613918661314, 1),
  (4778128335007729, 4425613918661314, 34256807550805950, 31729454228965069, -1),
  (34256807550805950, 31729454228965069, 39034935885813679, 36155068147626383, 1),
  (39034935885813679, 36155068147626383, 151361615208246987, 140194658671844218, -1),
  (151361615208246987, 140194658671844218, 190396551094060666, 176349726819470601, 1),
  (190396551094060666, 176349726819470601, 532154717396368319, 492894112310785420, -1),
  (532154717396368319, 492894112310785420, 7640562594643217132, 7076867299170466481, 1),
  (7640562594643217132, 7076867299170466481, 15813279906682802583, 14646628710651718382, -1),
  (15813279906682802583, 14646628710651718382, 165773361661471242962, 153543154405687650301, 1),
  (165773361661471242962, 153543154405687650301, 1010453449875510260355, 935905555144777620188, -1),
  (1010453449875510260355, 935905555144777620188, 2186680261412491763672, 2025354264695242890677, 1),
  (2186680261412491763672, 2025354264695242890677, 3197133711288002024027, 2961259819840020510865, -1),
  (3197133711288002024027, 2961259819840020510865, 5383813972700493787699, 4986614084535263401542, 1),
  (5383813972700493787699, 4986614084535263401542, 8580947683988495811726, 7947873904375283912407, -1),
  (8580947683988495811726, 7947873904375283912407, 13964761656688989599425, 12934487988910547313949, 1),
  (13964761656688989599425, 12934487988910547313949, 50475232654055464610001, 46751337871106925854254, -1),
  (50475232654055464610001, 46751337871106925854254, 64439994310744454209426, 59685825860017473168203, 1),
  (64439994310744454209426, 59685825860017473168203, 114915226964799918819427, 106437163731124399022457, -1),
  (114915226964799918819427, 106437163731124399022457, 409185675205144210667707, 378997317053390670235574, 1),
  (409185675205144210667707, 378997317053390670235574, 524100902169944129487134, 485434480784515069258031, -1),
  (524100902169944129487134, 485434480784515069258031, 4601992892564697246564779, 4262473163329511224299822, 1),
  (4601992892564697246564779, 4262473163329511224299822, 14330079579864035869181471, 13272853970773048742157497, -1),
  (14330079579864035869181471, 13272853970773048742157497, 18932072472428733115746250, 17535327134102559966457319, 1),
  (18932072472428733115746250, 17535327134102559966457319, 260447021721437566373882721, 241232106714106328306102644, -1),
  (260447021721437566373882721, 241232106714106328306102644, 11739048049937119219940468695, 10872980129268887333741076299, 1),
  (11739048049937119219940468695, 10872980129268887333741076299, 11999495071658556786314351416, 11114212235982993662047178943, -1),
  (11999495071658556786314351416, 11114212235982993662047178943, 95735513551547016724140928607, 88672465781149842968071328900, 1),
  (95735513551547016724140928607, 88672465781149842968071328900, 203470522174752590234596208630, 188459143798282679598189836743, -1),
  (203470522174752590234596208630, 188459143798282679598189836743, 502676557901052197193333345867, 465590753377715202164451002386, 1),
  (502676557901052197193333345867, 465590753377715202164451002386, 2716853311680013576201262937965, 2516412910686858690420444848673, -1)
]

theorem cf_chain42_ok : checkChain 644 cfWindows42 2516412910686858690420444848673 = true := by
  decide +kernel

private lemma P42Z_lt_pow21 {x : ℤ} (hx : 43 ≤ x) : P42Z x < (x ^ 2 - 587) ^ 21 := by
  set y := x - 43
  have hy0 : 0 ≤ y := by omega
  have heq : (x ^ 2 - 587) ^ 21 - P42Z x =
      14 * y ^ 40 + 24080 * y ^ 39 + 22922648 * y ^ 38 + 15460790352 * y ^ 37 + 7894064008368 * y ^ 36 + 3138737792368128 * y ^ 35 + 993336407863252432 * y ^ 34 + 255268743860502259552 * y ^ 33 + 54218910709142128079200 * y ^ 32 + 9663132186496463947259904 * y ^ 31 + 1463427411359018301479427584 * y ^ 30 + 190293170687612040804395222016 * y ^ 29 + 21427713738484704417022182171648 * y ^ 28 + 2104049514402035160224784402219008 * y ^ 27 + 181187767726062824227298255287915008 * y ^ 26 + 13746409854402533273566161949817404416 * y ^ 25 + 922215877460835857680087545728920058880 * y ^ 24 + 54866843785928595238592015008547312762880 * y ^ 23 + 2901150765458555387079660571522229660938240 * y ^ 22 + 136549846505710997697442198311183160809103360 * y ^ 21 + 5726659509692056000586214774369343696901840896 * y ^ 20 + 214089236517721144760119387500741258496007208960 * y ^ 19 + 7134093789902632675580187817737582743828425285632 * y ^ 18 + 211774998026013808734855565811131460776493367410688 * y ^ 17 + 5593872588799898311968965998783400447233998672084992 * y ^ 16 + 131255886466148063461420668065416445553594207297339392 * y ^ 15 + 2729575879260666226602608145341146723966134829396656128 * y ^ 14 + 50158943429005643938606520870619095830216188866827911168 * y ^ 13 + 811421281706267291249489548821966174471501674377585623040 * y ^ 12 + 11501584459391406387482241058039479276059855173261455261696 * y ^ 11 + 142025382334098704566098265757131460751387467106402098282496 * y ^ 10 + 1516874138954182914661046311404118286561342077945029028347904 * y ^ 9 + 13886930780319866692309891245378504473464023784938090173693952 * y ^ 8 + 107743857951517821555588914285830358186437777439795537900470272 * y ^ 7 + 698100695348504809115082843450569728603887020783448468167852032 * y ^ 6 + 3704116569726777934971629774458735073926820194970986241483341824 * y ^ 5 + 15665050612881128476407689230927860161401101069998327295151964160 * y ^ 4 + 50749574409908569450850713177426453407522128711928952687092039680 * y ^ 3 + 118221541827619108932713814184597543204200713008353016384639205376 * y ^ 2 + 176260956477923815708327375066861657226448119285729708110937849856 * y + 126330046216295884143157244167086078025678736763737055527658586112 := by
    have hx_eq : x = 43 + y := by omega
    rw [hx_eq]
    dsimp only [P42Z]
    ring
  have hpos : 0 < (x ^ 2 - 587) ^ 21 - P42Z x := by
    rw [heq]
    positivity
  omega

private lemma pow21_lt_P42Z {x : ℤ} (hx : 644 ≤ x) : (x ^ 2 - 588) ^ 21 < P42Z x := by
  set y := x - 644
  have hy0 : 0 ≤ y := by omega
  have heq : P42Z x - (x ^ 2 - 588) ^ 21 =
      7 * y ^ 40 + 180320 * y ^ 39 + 2261480242 * y ^ 38 + 18399057895344 * y ^ 37 + 109169041718869294 * y ^ 36 + 503511344962109129184 * y ^ 35 + 1878925029928825997641313 * y ^ 34 + 5829998939030647442416770184 * y ^ 33 + 15340918397683155165317848187699 * y ^ 32 + 34744158823201826391267159429470592 * y ^ 31 + 68503182512629137810028469119593813496 * y ^ 30 + 118639081309421183899584584770489028830272 * y ^ 29 + 181772190089732156526228289417022722244479560 * y ^ 28 + 247792771056140239789477653570343292232425643904 * y ^ 27 + 301924938427274116823216850827961849043562712690402 * y ^ 26 + 330022122133966055738416792876101561918163848179596752 * y ^ 25 + 324538032044341850361027900355886982259633508373097492790 * y ^ 24 + 287751218793363418279094650046574396626401876025914502706240 * y ^ 23 + 230402141458034203951707616168233256048328912094386507060282060 * y ^ 22 + 166771855245923773696837216164838958796046944389455916673793151520 * y ^ 21 + 109181578293262550298167996049209581355039730781826034217746288828788 * y ^ 20 + 64650337164083436632541286873508369445978954836821864956869896713307200 * y ^ 19 + 34607683369520756769657322854991053938422912010627973262992014807326836778 * y ^ 18 + 16730712486676100901286172711630633816128379538488689405013883488078862902736 * y ^ 17 + 7293179472787889248545990838031126311051045555810291417415976157439821742166526 * y ^ 16 + 2860478361375511481174206752292135719736178237764513004594653254616032265299246976 * y ^ 15 + 1006571170718903640471050906317320302364875155731858615161849130761302849660980279352 * y ^ 14 + 316635524037985107580054144842492808070849464552405853688617980272393635749639449224256 * y ^ 13 + 88635297621153969594038984408164427974397398304726654670301370569705655509785341804144776 * y ^ 12 + 21954197019368493288551947776042744650078981836549167149596991602877728984733458923116673408 * y ^ 11 + 4777592347861115259564256187960212680984844746571446911346385895917008456150024076061070433149 * y ^ 10 + 905324316507980824351552217586655495810612363609592677682624952227614982083877341688193138757768 * y ^ 9 + 147695004268358177788256816066968688657814618328422454538994957854021393531209788878633485882047375 * y ^ 8 + 20440261519755843431902394156948454320981632275648274868336977410985565122030696420786913358228935136 * y ^ 7 + 2352995893844243273980636303945732593870776131336291907429968515864236945591163139856791173486544391858 * y ^ 6 + 219244655695902379501418789795260513917982935269770857887960763268240789839647451032064757601915229809328 * y ^ 5 + 15887984915628103856095218342911780987484709545060879318014160642068472023857428086508171196749898270621710 * y ^ 4 + 840273876134459192732740453847260365150220575530064595558208256759280161198914414864561927137443409926691040 * y ^ 3 + 28864675274237484655156437985849837710067253269107384643482016136976571558678029610363575728705711408179504149 * y ^ 2 + 484551069240112796472403857748488592104143846780422568351307120786244039227872298460974281477645320051387133352 * y + 77735290530771056457261658384896093559176368067024753082908416574278552755427110714106218662694336176686998127 := by
    have hx_eq : x = 644 + y := by omega
    rw [hx_eq]
    dsimp only [P42Z]
    ring
  have hpos : 0 < P42Z x - (x ^ 2 - 588) ^ 21 := by
    rw [heq]
    positivity
  omega

private lemma quad_and_lin_bounds {u v : ℤ} (hv : 644 ≤ v) (hvu : v < u)
    (hPeq : P42Z u = 25 * P42Z v) :
    M2_lo * (v * v - 588) < D2 * (u * u - 587) ∧
    D2 * (u * u - 588) < M2_hi * (v * v - 587) ∧
    A_lo * v ^ 2 - 47 * D1 < D1 * u * v ∧
    D1 * u < A_hi * v := by
  have hu_lo_bnd : 644 ≤ u := by omega
  have hM2_lo_pow : M2_lo ^ 21 < 25 * D2 ^ 21 := by dsimp [M2_lo, D2]; norm_num
  have hM2_hi_pow : 25 * D2 ^ 21 < M2_hi ^ 21 := by dsimp [M2_hi, D2]; norm_num
  have hv_lo_pos : 0 < v ^ 2 - 588 := by nlinarith
  have hv_hi_pos : 0 < v ^ 2 - 587 := by nlinarith
  have hu_lo_pos : 0 < u ^ 2 - 588 := by nlinarith
  have hu_hi_pos : 0 < u ^ 2 - 587 := by nlinarith
  have hD2_pos : 0 < D2 := by dsimp [D2]; norm_num
  have hM2_lo_pos : 0 < M2_lo := by dsimp [M2_lo]; norm_num
  have hM2_hi_pos : 0 < M2_hi := by dsimp [M2_hi]; norm_num
  have hquad_lo : M2_lo * (v ^ 2 - 588) < D2 * (u ^ 2 - 587) := by
    have hpow : (M2_lo * (v ^ 2 - 588)) ^ 21 < (D2 * (u ^ 2 - 587)) ^ 21 := by
      rw [mul_pow, mul_pow]
      have h1 : (v ^ 2 - 588) ^ 21 < P42Z v := pow21_lt_P42Z hv
      have h2 : P42Z u < (u ^ 2 - 587) ^ 21 := P42Z_lt_pow21 (by omega)
      have h3 : 25 * (v ^ 2 - 588) ^ 21 < (u ^ 2 - 587) ^ 21 := by linarith only [h1, h2, hPeq]
      have hD2_r_pos : 0 < D2 ^ 21 := pow_pos hD2_pos 21
      have hv_r_pos : 0 < (v ^ 2 - 588) ^ 21 := pow_pos hv_lo_pos 21
      calc M2_lo ^ 21 * (v ^ 2 - 588) ^ 21
          < (25 * D2 ^ 21) * (v ^ 2 - 588) ^ 21 := mul_lt_mul_of_pos_right hM2_lo_pow hv_r_pos
        _ = D2 ^ 21 * (25 * (v ^ 2 - 588) ^ 21) := by ring
        _ < D2 ^ 21 * (u ^ 2 - 587) ^ 21 := mul_lt_mul_of_pos_left h3 hD2_r_pos
    exact lt_of_pow_lt_pow_left₀ 21 (mul_nonneg (le_of_lt hD2_pos) (le_of_lt hu_hi_pos)) hpow
  have hquad_hi : D2 * (u ^ 2 - 588) < M2_hi * (v ^ 2 - 587) := by
    have hpow : (D2 * (u ^ 2 - 588)) ^ 21 < (M2_hi * (v ^ 2 - 587)) ^ 21 := by
      rw [mul_pow, mul_pow]
      have h1 : (u ^ 2 - 588) ^ 21 < P42Z u := pow21_lt_P42Z hu_lo_bnd
      have h2 : P42Z v < (v ^ 2 - 587) ^ 21 := P42Z_lt_pow21 (by omega)
      have h3 : (u ^ 2 - 588) ^ 21 < 25 * (v ^ 2 - 587) ^ 21 := by linarith only [h1, h2, hPeq]
      have hD2_r_pos : 0 < D2 ^ 21 := pow_pos hD2_pos 21
      have hv_r_pos : 0 < (v ^ 2 - 587) ^ 21 := pow_pos hv_hi_pos 21
      calc D2 ^ 21 * (u ^ 2 - 588) ^ 21
          < D2 ^ 21 * (25 * (v ^ 2 - 587) ^ 21) := mul_lt_mul_of_pos_left h3 hD2_r_pos
        _ = (25 * D2 ^ 21) * (v ^ 2 - 587) ^ 21 := by ring
        _ < M2_hi ^ 21 * (v ^ 2 - 587) ^ 21 := mul_lt_mul_of_pos_right hM2_hi_pow hv_r_pos
    exact lt_of_pow_lt_pow_left₀ 21 (mul_nonneg (le_of_lt hM2_hi_pos) (le_of_lt hv_hi_pos)) hpow
  have hlin_hi : D1 * u < A_hi * v := by
    have hc_cmp : 588 * D2 < 587 * M2_hi := by dsimp [D2, M2_hi]; norm_num
    have hu2_lt : D2 * u ^ 2 < M2_hi * v ^ 2 := by linarith only [hquad_hi, hc_cmp]
    have hA_hi_sq : M2_hi * D1 ^ 2 < A_hi ^ 2 * D2 := by dsimp [M2_hi, D1, A_hi, D2]; norm_num
    have hD1_sq_pos : 0 < D1 ^ 2 := by dsimp [D1]; norm_num
    have hv_sq_pos : 0 < v ^ 2 := by positivity
    have hsq : D2 * (D1 * u) ^ 2 < D2 * (A_hi * v) ^ 2 := by
      calc D2 * (D1 * u) ^ 2
          = D1 ^ 2 * (D2 * u ^ 2) := by ring
        _ < D1 ^ 2 * (M2_hi * v ^ 2) := mul_lt_mul_of_pos_left hu2_lt hD1_sq_pos
        _ = (M2_hi * D1 ^ 2) * v ^ 2 := by ring
        _ < (A_hi ^ 2 * D2) * v ^ 2 := mul_lt_mul_of_pos_right hA_hi_sq hv_sq_pos
        _ = D2 * (A_hi * v) ^ 2 := by ring
    have hsq' : (D1 * u) ^ 2 < (A_hi * v) ^ 2 := lt_of_mul_lt_mul_left hsq (le_of_lt hD2_pos)
    have hA_hi_pos : 0 < A_hi := by dsimp [A_hi]; norm_num
    have hAv_pos : 0 < A_hi * v := mul_pos hA_hi_pos (by omega)
    nlinarith only [hsq', hAv_pos]
  have hlin_lo : A_lo * v ^ 2 - 47 * D1 < D1 * u * v := by
    have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
    have hA_lo_pos : 0 < A_lo := by dsimp [A_lo]; norm_num
    have hc4 : 0 < D1 ^ 2 * M2_lo - D2 * A_lo ^ 2 := by dsimp [D1, M2_lo, D2, A_lo]; norm_num
    have hc2 : 0 < (D1 ^ 2 * (587 * D2 - 588 * M2_lo) + 94 * D1 * D2 * A_lo) * 644 ^ 2 - 2209 * D1 ^ 2 * D2 := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hc2_pos : 0 < D1 ^ 2 * (587 * D2 - 588 * M2_lo) + 94 * D1 * D2 * A_lo := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hv_sq_ge : 644 ^ 2 ≤ v ^ 2 := by nlinarith only [hv]
    have hv_sq_pos : 0 < v ^ 2 := by positivity
    have hpoly_pos : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
        (D1 ^ 2 * (587 * D2 - 588 * M2_lo) + 94 * D1 * D2 * A_lo) * v ^ 2 - 2209 * D1 ^ 2 * D2 := by
      have hv4_pos : 0 < v ^ 4 := by positivity
      have h1 : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 := mul_pos hc4 hv4_pos
      have h2 : (D1 ^ 2 * (587 * D2 - 588 * M2_lo) + 94 * D1 * D2 * A_lo) * 644 ^ 2 ≤
          (D1 ^ 2 * (587 * D2 - 588 * M2_lo) + 94 * D1 * D2 * A_lo) * v ^ 2 :=
        mul_le_mul_of_nonneg_left hv_sq_ge (le_of_lt hc2_pos)
      linarith only [h1, h2, hc2]
    have hsq_le : D2 * (A_lo * v ^ 2 - 47 * D1) ^ 2 <
        D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 588) + 587 * D2) := by
      have hid : D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 588) + 587 * D2) -
          D2 * (A_lo * v ^ 2 - 47 * D1) ^ 2 =
          (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
          (D1 ^ 2 * (587 * D2 - 588 * M2_lo) + 94 * D1 * D2 * A_lo) * v ^ 2 - 2209 * D1 ^ 2 * D2 := by
        ring
      linarith only [hid, hpoly_pos]
    have hmul_u2 : M2_lo * (v ^ 2 - 588) + 587 * D2 < D2 * u ^ 2 := by linarith only [hquad_lo]
    have hD1v_sq_pos : 0 < D1 ^ 2 * v ^ 2 := mul_pos (pow_pos hD1_pos 2) hv_sq_pos
    have hsq_lt : D2 * (A_lo * v ^ 2 - 47 * D1) ^ 2 < D2 * (D1 * u * v) ^ 2 := by
      calc D2 * (A_lo * v ^ 2 - 47 * D1) ^ 2
          < D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 588) + 587 * D2) := hsq_le
        _ < D1 ^ 2 * v ^ 2 * (D2 * u ^ 2) := mul_lt_mul_of_pos_left hmul_u2 hD1v_sq_pos
        _ = D2 * (D1 * u * v) ^ 2 := by ring
    have hsq' : (A_lo * v ^ 2 - 47 * D1) ^ 2 < (D1 * u * v) ^ 2 :=
      lt_of_mul_lt_mul_left hsq_lt (le_of_lt hD2_pos)
    have hrhs_pos : 0 < D1 * u * v := mul_pos (mul_pos hD1_pos (by omega)) (by omega)
    nlinarith only [hsq', hrhs_pos]
  refine ⟨?_, ?_, hlin_lo, hlin_hi⟩
  · simpa [sq] using hquad_lo
  · simpa [sq] using hquad_hi

private lemma checkRangeA_sound {pk qk pk1 qk1 B A_lo_w : ℤ} {k : ℕ}
    (h : checkRangeA pk qk pk1 qk1 B A_lo_w k = true) :
    ∀ t < k, checkPair42 ((A_lo_w + (t : ℤ)) * qk + B * qk1) ((A_lo_w + (t : ℤ)) * pk + B * pk1) = true := by
  induction k with
  | zero => intro t ht; omega
  | succ k ih =>
    simp only [checkRangeA, Bool.and_eq_true] at h
    intro t ht
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | hlt
    · exact h.1
    · exact ih h.2 t hlt

private lemma checkRangeB_sound {pk qk pk1 qk1 det : ℤ} {k : ℕ}
    (h : checkRangeB pk qk pk1 qk1 det k = true) :
    ∀ j < k,
      let b : ℤ := -(j : ℤ)
      let B : ℤ := b * det
      let A_lo_w : ℤ := (qk - B * qk1) / qk
      let A_hi_w : ℤ := (qk1 - B * qk1) / qk
      checkRangeA pk qk pk1 qk1 B A_lo_w ((A_hi_w - A_lo_w).toNat + 1) = true := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    simp only [checkRangeB, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
    · exact h.1
    · exact ih h.2 j hlt

private lemma checkWindow_sound {pk qk pk1 qk1 det : ℤ} {m n : ℕ}
    (hw : checkWindow pk qk pk1 qk1 det = true)
    (hv_ge : (644 : ℤ) ≤ ((2 * n + 43 : ℕ) : ℤ))
    (hv_lo : qk ≤ ((2 * n + 43 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 43 : ℕ) : ℤ) ≤ qk1)
    (hmn : n < m)
    (hmid : P42 (2 * m + 43) = 25 * P42 (2 * n + 43)) : False := by
  simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hqk_pos, hqk_lt, hdet_pm, hdet_eq, herr_lo, herr_hi⟩, hRB⟩
  set u : ℤ := ((2 * m + 43 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 43 : ℕ) : ℤ)
  have hPeq : P42Z u = 25 * P42Z v := by
    have hzm : (P42 (2 * m + 43) : ℤ) = P42Z u := P42_cast (by omega)
    have hzn : (P42 (2 * n + 43) : ℤ) = P42Z v := P42_cast (by omega)
    have hmidz : (P42 (2 * m + 43) : ℤ) = 25 * (P42 (2 * n + 43) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  obtain ⟨hquad_lo, hquad_hi, hlin_lo, hlin_hi⟩ :=
    quad_and_lin_bounds (by omega) (by omega) hPeq
  set b : ℤ := qk * u - pk * v
  have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
  have hv_pos : 0 < v := by omega
  have hb_lo : -47 ≤ b := by
    have hmul : qk * (A_lo * v ^ 2 - 47 * D1) < qk * (D1 * u * v) :=
      mul_lt_mul_of_pos_left hlin_lo hqk_pos
    have h1 : (qk * A_lo - D1 * pk) * v ^ 2 - 47 * D1 * qk < (D1 * v) * b := by
      have hrhs : (D1 * v) * b = qk * (D1 * u * v) - D1 * pk * v ^ 2 := by dsimp [b]; ring
      have hlhs : (qk * A_lo - D1 * pk) * v ^ 2 - 47 * D1 * qk =
          qk * (A_lo * v ^ 2 - 47 * D1) - D1 * pk * v ^ 2 := by ring
      linarith only [hmul, hrhs, hlhs]
    have h2 : -(D1 * v) < (qk * A_lo - D1 * pk) * v ^ 2 := by
      by_cases hneg : qk * A_lo - D1 * pk < 0
      · have hle : (qk * A_lo - D1 * pk) * qk1 ≤ (qk * A_lo - D1 * pk) * v := by
          nlinarith only [hneg, hv_hi]
        have hlt : -D1 < (qk * A_lo - D1 * pk) * v := lt_of_lt_of_le herr_lo hle
        nlinarith only [hlt, hv_pos]
      · have hnn : 0 ≤ (qk * A_lo - D1 * pk) * v ^ 2 := by nlinarith only [hneg, hv_pos]
        nlinarith only [hnn, hD1_pos, hv_pos]
    have h3 : -47 * (D1 * v) ≤ -47 * D1 * qk := by nlinarith only [hv_lo, hD1_pos]
    have h4 : (D1 * v) * (-48) < (D1 * v) * b := by linarith only [h1, h2, h3]
    have h5 : -48 < b := lt_of_mul_lt_mul_left h4 (mul_nonneg (le_of_lt hD1_pos) (le_of_lt hv_pos))
    omega
  have hb_hi : b ≤ 0 := by
    have hmul : qk * (D1 * u) < qk * (A_hi * v) := mul_lt_mul_of_pos_left hlin_hi hqk_pos
    have h1 : D1 * b < (qk * A_hi - D1 * pk) * v := by
      have hlhs : D1 * b = qk * (D1 * u) - D1 * pk * v := by dsimp [b]; ring
      have hrhs : (qk * A_hi - D1 * pk) * v = qk * (A_hi * v) - D1 * pk * v := by ring
      linarith only [hmul, hlhs, hrhs]
    have h2 : (qk * A_hi - D1 * pk) * v < D1 := by
      by_cases hpos : 0 < qk * A_hi - D1 * pk
      · have hle : (qk * A_hi - D1 * pk) * v ≤ (qk * A_hi - D1 * pk) * qk1 := by
          nlinarith only [hpos, hv_hi]
        exact lt_of_le_of_lt hle herr_hi
      · have hnp : (qk * A_hi - D1 * pk) * v ≤ 0 := by nlinarith only [hpos, hv_pos]
        linarith only [hnp, hD1_pos]
    have h3 : D1 * b < D1 * 1 := by linarith only [h1, h2]
    have h4 : b < 1 := lt_of_mul_lt_mul_left h3 (le_of_lt hD1_pos)
    omega
  have hdet2 : det * det = 1 := by rcases hdet_pm with rfl | rfl <;> norm_num
  set B : ℤ := b * det
  set A : ℤ := det * (pk1 * v - qk1 * u)
  have hv_lin : A * qk + B * qk1 = v := by
    have hlin : (A * qk + B * qk1) = det * (pk1 * qk - pk * qk1) * v := by
      dsimp [A, B, b]; ring
    rw [hlin, hdet_eq, hdet2, one_mul]
  have hu_lin : A * pk + B * pk1 = u := by
    have hlin : (A * pk + B * pk1) = det * (pk1 * qk - pk * qk1) * u := by
      dsimp [A, B, b]; ring
    rw [hlin, hdet_eq, hdet2, one_mul]
  set j : ℕ := (-b).toNat
  have hj_lt : j < 48 := by omega
  have hj_eq : -(j : ℤ) = b := by omega
  have hRA := checkRangeB_sound hRB j hj_lt
  dsimp only at hRA
  rw [hj_eq] at hRA
  set A_lo_w : ℤ := (qk - B * qk1) / qk
  set A_hi_w : ℤ := (qk1 - B * qk1) / qk
  have hcomm_A : A * qk = qk * A := mul_comm A qk
  have hA_ge : A_lo_w ≤ A := by
    have hdiv := Int.mul_ediv_add_emod (qk - B * qk1) qk
    have hrem : 0 ≤ (qk - B * qk1) % qk := Int.emod_nonneg _ (ne_of_gt hqk_pos)
    have hmul : qk * A_lo_w ≤ qk * A := by dsimp [A_lo_w]; linarith only [hdiv, hrem, hv_lo, hv_lin, hcomm_A]
    exact le_of_mul_le_mul_left hmul hqk_pos
  have hA_le : A ≤ A_hi_w := by
    have hdiv := Int.mul_ediv_add_emod (qk1 - B * qk1) qk
    have hrem : (qk1 - B * qk1) % qk < qk := Int.emod_lt_of_pos _ hqk_pos
    have hmul : qk * A < qk * (A_hi_w + 1) := by dsimp [A_hi_w]; linarith only [hdiv, hrem, hv_hi, hv_lin, hcomm_A]
    have hlt : A < A_hi_w + 1 := lt_of_mul_lt_mul_left hmul (le_of_lt hqk_pos)
    omega
  set t : ℕ := (A - A_lo_w).toNat
  have ht_lt : t < (A_hi_w - A_lo_w).toNat + 1 := by omega
  have ht_eq : A_lo_w + (t : ℤ) = A := by omega
  have hpair := checkRangeA_sound hRA t ht_lt
  rw [ht_eq, hv_lin, hu_lin] at hpair
  dsimp only [checkPair42] at hpair
  have hcond1 : ¬ (v < 644 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1) := by omega
  have hcond2 : ¬ ¬ (M2_lo * (v * v - 588) < D2 * (u * u - 587) ∧
      D2 * (u * u - 588) < M2_hi * (v * v - 587)) := not_not.mpr ⟨hquad_lo, hquad_hi⟩
  simp only [hcond1, hcond2, ↓reduceIte, decide_eq_true_eq] at hpair
  have hu_toNat : u.toNat = 2 * m + 43 := by dsimp [u]; omega
  have hv_toNat : v.toNat = 2 * n + 43 := by dsimp [v]; omega
  rw [hu_toNat, hv_toNat] at hpair
  exact hpair hmid

private lemma checkChain_sound {lo hi : ℤ} {ws : List (ℤ × ℤ × ℤ × ℤ × ℤ)} {m n : ℕ}
    (hc : checkChain lo ws hi = true)
    (hv_ge : (644 : ℤ) ≤ ((2 * n + 43 : ℕ) : ℤ))
    (hv_lo : lo ≤ ((2 * n + 43 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 43 : ℕ) : ℤ) < hi)
    (hmn : n < m)
    (hmid : P42 (2 * m + 43) = 25 * P42 (2 * n + 43)) : False := by
  induction ws generalizing lo with
  | nil =>
    simp only [checkChain, decide_eq_true_eq] at hc
    omega
  | cons w rest ih =>
    rcases w with ⟨pk, qk, pk1, qk1, det⟩
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hle : ((2 * n + 43 : ℕ) : ℤ) ≤ qk1
    · exact checkWindow_sound hc.1.2 hv_ge (le_trans hc.1.1 hv_lo) hle hmn hmid
    · exact ih hc.2 (by omega)

/-! ## 3. Exact Square Completion, Modular Divisibility, and Level-1 Asymptotic Bound -/

private lemma P42Z_eq (x : ℤ) : 68719476736 * P42Z x = Q42Z x ^ 2 + R42Z x := by
  dsimp only [P42Z, Q42Z, R42Z]
  ring

private lemma Q42Z_shift43 (y : ℤ) :
    Q42Z (43 + y) = 262144 * y ^ 21 + 236716032 * y ^ 20 + 100170334208 * y ^ 19 + 26398690246656 * y ^ 18 + 4856563077316608 * y ^ 17 + 662599884254773248 * y ^ 16 + 69520825148603023360 * y ^ 15 + 5740438814463750684672 * y ^ 14 + 378609914773263623690240 * y ^ 13 + 20129378672405896404166656 * y ^ 12 + 866854633194563070612194304 * y ^ 11 + 30271768672046790481776755712 * y ^ 10 + 855320529173037451683662139136 * y ^ 9 + 19441608466414547134298915321088 * y ^ 8 + 352091452699519758906000865016192 * y ^ 7 + 5007300709858920054277161226572672 * y ^ 6 + 54759434646738333047143975691980824 * y ^ 5 + 446660917229923055373583197813975336 * y ^ 4 + 2595872350331228950708983421542451668 * y ^ 3 + 9987050697255906512768957138998790196 * y ^ 2 + 22239085804002960120888727030220650869 * y + 20743361908520213829913516451465657775 := by
  dsimp only [Q42Z]
  ring

private lemma negR42Z_shift43 (y : ℤ) :
    -R42Z (43 + y) = 366079940326223512560511784014546345918464 * y ^ 20 + 314828748680552220802040134252509857489879040 * y ^ 19 + 126945462437262139430801989614661527995059175424 * y ^ 18 + 31894295307062015505461908223198479847314158452736 * y ^ 17 + 5596648572037127100710187867652452013125416249425920 * y ^ 16 + 728653018170113771834396785892981592267634989124288512 * y ^ 15 + 72984636456174642050803949363214573144997630969993469952 * y ^ 14 + 5754983270951442784778538101419749731791669847146810982400 * y ^ 13 + 362530763407831881816585849413079971724949761847951202936832 * y ^ 12 + 18408268714654183129354222452529149605623981184729248490889216 * y ^ 11 + 756820323392598389350737759857684855580900436946535236486859840 * y ^ 10 + 25210031838429599860102613379700162797123110025790930269084799872 * y ^ 9 + 678371047842610279789035068654455114270341377451637485182061518592 * y ^ 8 + 14645870605144316175838340034798398303279795672000966268041255285760 * y ^ 7 + 250836110308997630779156389390010810619953803448330479796559929990848 * y ^ 6 + 3349713245448951639310389661769190916271834523926011135859121546993024 * y ^ 5 + 33995307424358714008718679343123130889257220509010183665234254007272200 * y ^ 4 + 252137780282008060110223592724195363264729810648871340587268258184798048 * y ^ 3 + 1282556247400737427345272217728404151386030836120708420738623700600802961 * y ^ 2 + 3979174822702175693416200436850677697147680001198446649213348487900712950 * y + 5650020150855237559534656000917920890627350076055365207660973317417950625 := by
  dsimp only [R42Z]
  ring

private lemma Q42Z_pos {v : ℤ} (hv : 43 ≤ v) : 0 < Q42Z v := by
  set y := v - 43
  have hy0 : 0 ≤ y := by omega
  have hsh := Q42Z_shift43 y
  rw [show 43 + y = v by omega] at hsh
  rw [hsh]
  positivity

private lemma R42Z_lt_of_lt {v u : ℤ} (hv : 43 ≤ v) (hvu : v < u) : R42Z u < R42Z v := by
  set xlo := v - 43
  set xhi := u - 43
  have hx0 : 0 ≤ xlo := by omega
  have hlt : xlo < xhi := by omega
  have h1 := negR42Z_shift43 xlo
  have h2 := negR42Z_shift43 xhi
  rw [show 43 + xlo = v by omega] at h1
  rw [show 43 + xhi = u by omega] at h2
  have hneg : -R42Z v < -R42Z u := by
    rw [h1, h2]
    have hpow20 : xlo ^ 20 ≤ xhi ^ 20 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 20
    have hm20 : (366079940326223512560511784014546345918464 : ℤ) * xlo ^ 20 ≤ (366079940326223512560511784014546345918464 : ℤ) * xhi ^ 20 := by linarith only [hpow20]
    have hpow19 : xlo ^ 19 ≤ xhi ^ 19 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 19
    have hm19 : (314828748680552220802040134252509857489879040 : ℤ) * xlo ^ 19 ≤ (314828748680552220802040134252509857489879040 : ℤ) * xhi ^ 19 := by linarith only [hpow19]
    have hpow18 : xlo ^ 18 ≤ xhi ^ 18 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 18
    have hm18 : (126945462437262139430801989614661527995059175424 : ℤ) * xlo ^ 18 ≤ (126945462437262139430801989614661527995059175424 : ℤ) * xhi ^ 18 := by linarith only [hpow18]
    have hpow17 : xlo ^ 17 ≤ xhi ^ 17 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 17
    have hm17 : (31894295307062015505461908223198479847314158452736 : ℤ) * xlo ^ 17 ≤ (31894295307062015505461908223198479847314158452736 : ℤ) * xhi ^ 17 := by linarith only [hpow17]
    have hpow16 : xlo ^ 16 ≤ xhi ^ 16 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 16
    have hm16 : (5596648572037127100710187867652452013125416249425920 : ℤ) * xlo ^ 16 ≤ (5596648572037127100710187867652452013125416249425920 : ℤ) * xhi ^ 16 := by linarith only [hpow16]
    have hpow15 : xlo ^ 15 ≤ xhi ^ 15 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 15
    have hm15 : (728653018170113771834396785892981592267634989124288512 : ℤ) * xlo ^ 15 ≤ (728653018170113771834396785892981592267634989124288512 : ℤ) * xhi ^ 15 := by linarith only [hpow15]
    have hpow14 : xlo ^ 14 ≤ xhi ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 14
    have hm14 : (72984636456174642050803949363214573144997630969993469952 : ℤ) * xlo ^ 14 ≤ (72984636456174642050803949363214573144997630969993469952 : ℤ) * xhi ^ 14 := by linarith only [hpow14]
    have hpow13 : xlo ^ 13 ≤ xhi ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 13
    have hm13 : (5754983270951442784778538101419749731791669847146810982400 : ℤ) * xlo ^ 13 ≤ (5754983270951442784778538101419749731791669847146810982400 : ℤ) * xhi ^ 13 := by linarith only [hpow13]
    have hpow12 : xlo ^ 12 ≤ xhi ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 12
    have hm12 : (362530763407831881816585849413079971724949761847951202936832 : ℤ) * xlo ^ 12 ≤ (362530763407831881816585849413079971724949761847951202936832 : ℤ) * xhi ^ 12 := by linarith only [hpow12]
    have hpow11 : xlo ^ 11 ≤ xhi ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 11
    have hm11 : (18408268714654183129354222452529149605623981184729248490889216 : ℤ) * xlo ^ 11 ≤ (18408268714654183129354222452529149605623981184729248490889216 : ℤ) * xhi ^ 11 := by linarith only [hpow11]
    have hpow10 : xlo ^ 10 ≤ xhi ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 10
    have hm10 : (756820323392598389350737759857684855580900436946535236486859840 : ℤ) * xlo ^ 10 ≤ (756820323392598389350737759857684855580900436946535236486859840 : ℤ) * xhi ^ 10 := by linarith only [hpow10]
    have hpow9 : xlo ^ 9 ≤ xhi ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 9
    have hm9 : (25210031838429599860102613379700162797123110025790930269084799872 : ℤ) * xlo ^ 9 ≤ (25210031838429599860102613379700162797123110025790930269084799872 : ℤ) * xhi ^ 9 := by linarith only [hpow9]
    have hpow8 : xlo ^ 8 ≤ xhi ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 8
    have hm8 : (678371047842610279789035068654455114270341377451637485182061518592 : ℤ) * xlo ^ 8 ≤ (678371047842610279789035068654455114270341377451637485182061518592 : ℤ) * xhi ^ 8 := by linarith only [hpow8]
    have hpow7 : xlo ^ 7 ≤ xhi ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 7
    have hm7 : (14645870605144316175838340034798398303279795672000966268041255285760 : ℤ) * xlo ^ 7 ≤ (14645870605144316175838340034798398303279795672000966268041255285760 : ℤ) * xhi ^ 7 := by linarith only [hpow7]
    have hpow6 : xlo ^ 6 ≤ xhi ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 6
    have hm6 : (250836110308997630779156389390010810619953803448330479796559929990848 : ℤ) * xlo ^ 6 ≤ (250836110308997630779156389390010810619953803448330479796559929990848 : ℤ) * xhi ^ 6 := by linarith only [hpow6]
    have hpow5 : xlo ^ 5 ≤ xhi ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 5
    have hm5 : (3349713245448951639310389661769190916271834523926011135859121546993024 : ℤ) * xlo ^ 5 ≤ (3349713245448951639310389661769190916271834523926011135859121546993024 : ℤ) * xhi ^ 5 := by linarith only [hpow5]
    have hpow4 : xlo ^ 4 ≤ xhi ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 4
    have hm4 : (33995307424358714008718679343123130889257220509010183665234254007272200 : ℤ) * xlo ^ 4 ≤ (33995307424358714008718679343123130889257220509010183665234254007272200 : ℤ) * xhi ^ 4 := by linarith only [hpow4]
    have hpow3 : xlo ^ 3 ≤ xhi ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 3
    have hm3 : (252137780282008060110223592724195363264729810648871340587268258184798048 : ℤ) * xlo ^ 3 ≤ (252137780282008060110223592724195363264729810648871340587268258184798048 : ℤ) * xhi ^ 3 := by linarith only [hpow3]
    have hpow2 : xlo ^ 2 ≤ xhi ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 2
    have hm2 : (1282556247400737427345272217728404151386030836120708420738623700600802961 : ℤ) * xlo ^ 2 ≤ (1282556247400737427345272217728404151386030836120708420738623700600802961 : ℤ) * xhi ^ 2 := by linarith only [hpow2]
    have hlt1 : (3979174822702175693416200436850677697147680001198446649213348487900712950 : ℤ) * xlo < (3979174822702175693416200436850677697147680001198446649213348487900712950 : ℤ) * xhi := by linarith only [hlt]
    linarith only [hm20, hm19, hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]
  omega

private lemma negR42_s5_strictMono {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    negR42_s5 a < negR42_s5 b := by
  have hx0 : 0 ≤ a := ha
  dsimp only [negR42_s5]
  have hpow20 : a ^ 20 ≤ b ^ 20 := pow_le_pow_left₀ hx0 (le_of_lt hab) 20
  have hm20 : (366079940326223512560511784014546345918464 : ℤ) * a ^ 20 ≤ (366079940326223512560511784014546345918464 : ℤ) * b ^ 20 := by linarith only [hpow20]
  have hpow19 : a ^ 19 ≤ b ^ 19 := pow_le_pow_left₀ hx0 (le_of_lt hab) 19
  have hm19 : (2518629989444417766416321074020078859919032320 : ℤ) * a ^ 19 ≤ (2518629989444417766416321074020078859919032320 : ℤ) * b ^ 19 := by linarith only [hpow19]
  have hpow18 : a ^ 18 ≤ b ^ 18 := pow_le_pow_left₀ hx0 (le_of_lt hab) 18
  have hm18 : (8124509595984776923571327335338337791683787227136 : ℤ) * a ^ 18 ≤ (8124509595984776923571327335338337791683787227136 : ℤ) * b ^ 18 := by linarith only [hpow18]
  have hpow17 : a ^ 17 ≤ b ^ 17 := pow_le_pow_left₀ hx0 (le_of_lt hab) 17
  have hm17 : (16329879197215751938796497010277621681824849127800832 : ℤ) * a ^ 17 ≤ (16329879197215751938796497010277621681824849127800832 : ℤ) * b ^ 17 := by linarith only [hpow17]
  have hpow16 : a ^ 16 ≤ b ^ 16 := pow_le_pow_left₀ hx0 (le_of_lt hab) 16
  have hm16 : (22923872551064072604508929505904443445761704957648568320 : ℤ) * a ^ 16 ≤ (22923872551064072604508929505904443445761704957648568320 : ℤ) * b ^ 16 := by linarith only [hpow16]
  have hpow15 : a ^ 15 ≤ b ^ 15 := pow_le_pow_left₀ hx0 (le_of_lt hab) 15
  have hm15 : (23876502099398288075469513880141220815425863323624685961216 : ℤ) * a ^ 15 ≤ (23876502099398288075469513880141220815425863323624685961216 : ℤ) * b ^ 15 := by linarith only [hpow15]
  have hpow14 : a ^ 14 ≤ b ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hab) 14
  have hm14 : (19132484539167445365765950501870521062522258972997968187097088 : ℤ) * a ^ 14 ≤ (19132484539167445365765950501870521062522258972997968187097088 : ℤ) * b ^ 14 := by linarith only [hpow14]
  have hpow13 : a ^ 13 ≤ b ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hab) 13
  have hm13 : (12069074676642360138983880736468630989526364003283628945362124800 : ℤ) * a ^ 13 ≤ (12069074676642360138983880736468630989526364003283628945362124800 : ℤ) * b ^ 13 := by linarith only [hpow13]
  have hpow12 : a ^ 12 ≤ b ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hab) 12
  have hm12 : (6082256924338091572923333178146715910903374743671636489131064819712 : ℤ) * a ^ 12 ≤ (6082256924338091572923333178146715910903374743671636489131064819712 : ℤ) * b ^ 12 := by linarith only [hpow12]
  have hpow11 : a ^ 11 ≤ b ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hab) 11
  have hm11 : (2470716003294364765317853844785050313838946776929108027594579271221248 : ℤ) * a ^ 11 ≤ (2470716003294364765317853844785050313838946776929108027594579271221248 : ℤ) * b ^ 11 := by linarith only [hpow11]
  have hpow10 : a ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hab) 10
  have hm10 : (812629634479838462680923338015264517248612614729369735305672236633948160 : ℤ) * a ^ 10 ≤ (812629634479838462680923338015264517248612614729369735305672236633948160 : ℤ) * b ^ 10 := by linarith only [hpow10]
  have hpow9 : a ^ 9 ≤ b ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hab) 9
  have hm9 : (216552524554347774795013799339888458999039280893163524078271390601889972224 : ℤ) * a ^ 9 ≤ (216552524554347774795013799339888458999039280893163524078271390601889972224 : ℤ) * b ^ 9 := by linarith only [hpow9]
  have hpow8 : a ^ 8 ≤ b ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hab) 8
  have hm8 : (46617303440596200111477046388287991047856945902565997128074221251403775475712 : ℤ) * a ^ 8 ≤ (46617303440596200111477046388287991047856945902565997128074221251403775475712 : ℤ) * b ^ 8 := by linarith only [hpow8]
  have hpow7 : a ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hab) 7
  have hm7 : (8051652514629448618945210346545487701218382329447231104209454263184170816634880 : ℤ) * a ^ 7 ≤ (8051652514629448618945210346545487701218382329447231104209454263184170816634880 : ℤ) * b ^ 7 := by linarith only [hpow7]
  have hpow6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hab) 6
  have hm6 : (1103188879803385117427670723481126728395930696541584831002842759797495541050376192 : ℤ) * a ^ 6 ≤ (1103188879803385117427670723481126728395930696541584831002842759797495541050376192 : ℤ) * b ^ 6 := by linarith only [hpow6]
  have hpow5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hab) 5
  have hm5 : (117857557218764948507227845347861925771409846486515280709605293323255523083412307968 : ℤ) * a ^ 5 ≤ (117857557218764948507227845347861925771409846486515280709605293323255523083412307968 : ℤ) * b ^ 5 := by linarith only [hpow5]
  have hpow4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hab) 4
  have hm4 : (9568828365542960033960020321437260819365046505836328528978544763875560336259232563200 : ℤ) * a ^ 4 ≤ (9568828365542960033960020321437260819365046505836328528978544763875560336259232563200 : ℤ) * b ^ 4 := by linarith only [hpow4]
  have hpow3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hab) 3
  have hm3 : (567763806662037746683379704658941776042055081401083466682987762356108363313781516795904 : ℤ) * a ^ 3 ≤ (567763806662037746683379704658941776042055081401083466682987762356108363313781516795904 : ℤ) * b ^ 3 := by linarith only [hpow3]
  have hpow2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hab) 2
  have hm2 : (23104479351502651027016364695427270796267531324142557805094410998276452070551562563354624 : ℤ) * a ^ 2 ≤ (23104479351502651027016364695427270796267531324142557805094410998276452070551562563354624 : ℤ) * b ^ 2 := by linarith only [hpow2]
  have hlt1 : (573459527960434494082225021723708087315934057644643543427220985064883635712874630243942400 : ℤ) * a < (573459527960434494082225021723708087315934057644643543427220985064883635712874630243942400 : ℤ) * b := by linarith only [hab]
  linarith only [hm20, hm19, hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]

private lemma negR42_s5_eval (u : ℤ) : -8 ^ 20 * R42Z u = negR42_s5 (8 * u - 344) := by
  dsimp only [R42Z, negR42_s5]
  ring

private lemma Q42Z_2adic (a : ℤ) : ∃ m : ℤ, Q42Z (2 * a + 1) = 2 * m + 1 := by
  refine ⟨274877906944 * a ^ 21 + 2886218022912 * a ^ 20 - 409602441084928 * a ^ 19 - 3982620094365696 * a ^ 18 + 253012320781860864 * a ^ 17 + 2252627663262842880 * a ^ 16 - 84380088058851098624 * a ^ 15 - 678312104523183685632 * a ^ 14 + 16592824827534053998592 * a ^ 13 + 118279526813122103869440 * a ^ 12 - 1974624884607465947136000 * a ^ 11 - 12184580024627892765327360 * a ^ 10 + 140581639879476474706591744 * a ^ 9 + 726002820821922643875692544 * a ^ 8 - 5725273141587546484277616640 * a ^ 7 - 23514432653634164197247201280 * a ^ 6 + 118294541267698856695526769024 * a ^ 5 + 356279368388261459448177630144 * a ^ 4 - 2155116186253886222115945163440 * a ^ 3 - 3601213750187635197211021669320 * a ^ 2 - 425903915393526925435050823048875 * a - 212339294404761130442398831914986, ?_⟩
  dsimp only [Q42Z]
  ring

private lemma Q42Z_2187_dvd (x : ℤ) : (2187 : ℤ) ∣ Q42Z x := by
  set q := x / 3
  set r := x % 3
  have hx_eq : x = 3 * q + r := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with h | h | h
  · refine ⟨1253826625536 * q ^ 21 - 859637465874432 * q ^ 19 + 244208676763828224 * q ^ 17 - 37439368881616797696 * q ^ 15 + 3382815410767844481024 * q ^ 13 - 184886860543213525208064 * q ^ 11 + 6042582909301036708074240 * q ^ 9 - 112882407910528201993280128 * q ^ 7 + 1075599091052554615644065752 * q ^ 5 - 7798618550925726281757945948 * q ^ 3 - 581696116440917724783314885863 * q, ?_⟩
    rw [hx_eq, h]; dsimp only [Q42Z]; ring
  · refine ⟨1253826625536 * q ^ 21 + 8776786378752 * q ^ 20 - 830381511278592 * q ^ 19 - 5382608046391296 * q ^ 18 + 227968208768434176 * q ^ 17 + 1353102731201249280 * q ^ 16 - 33790146347297488896 * q ^ 15 - 181087472240259121152 * q ^ 14 + 2953166332830157559808 * q ^ 13 + 14034143074017905879040 * q ^ 12 - 156195913723832755584000 * q ^ 11 - 642546212236236532546560 * q ^ 10 + 4942323277012844813903616 * q ^ 9 + 17015691113013811965836544 * q ^ 8 - 89457392837305413816837760 * q ^ 7 - 244942006808689210387991680 * q ^ 6 + 821489869914575393718935896 * q ^ 5 + 1649441520316025275223044584 * q ^ 4 - 6651593167450266117641806060 * q ^ 3 - 7409904835777027154755188620 * q ^ 2 - 584230336616635014314198659875 * q - 194183168179937019151713609433, ?_⟩
    rw [hx_eq, h]; dsimp only [Q42Z]; ring
  · refine ⟨1253826625536 * q ^ 21 + 17553572757504 * q ^ 20 - 742613647491072 * q ^ 19 - 10394640667901952 * q ^ 18 + 180358531056893952 * q ^ 17 + 2524246752529022976 * q ^ 16 - 23330501873879040000 * q ^ 15 - 326497957622031089664 * q ^ 14 + 1748415424401141995520 * q ^ 13 + 24466827341352976699392 * q ^ 12 - 77447882379316228770816 * q ^ 11 - 1083704437277033623640064 * q ^ 10 + 1984676332929211635450624 * q ^ 9 + 27775961897207727808958976 * q ^ 8 - 27752662153219298597481088 * q ^ 7 - 387304912486589962999083264 * q ^ 6 + 165092110833431433538735576 * q ^ 5 + 2511451441365748563780583632 * q ^ 4 - 3755212453778001139725290652 * q ^ 3 - 12709975251836177802937171512 * q ^ 2 - 591099238208346948739749836599 * q - 389972921757138793887323735610, ?_⟩
    rw [hx_eq, h]; dsimp only [Q42Z]; ring

private lemma Q42Z_343_dvd (x : ℤ) : (343 : ℤ) ∣ Q42Z x := by
  set q := x / 7
  set r := x % 7
  have hx_eq : x = 7 * q + r := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hr with h | h | h | h | h | h | h
  · refine ⟨426878854210636742656 * q ^ 21 - 53756244283810898378752 * q ^ 19 + 2804924032094561518977024 * q ^ 17 - 78983242998725844556660736 * q ^ 15 + 1310784122740307477325830144 * q ^ 13 - 13158468624029356460900895744 * q ^ 11 + 78989315188484185296469584640 * q ^ 9 - 271030661393178212985865587328 * q ^ 7 + 474339199154176585499032996632 * q ^ 5 - 631688102624983828822393621788 * q ^ 3 - 8654213650723041252388501057023 * q, ?_⟩
    rw [hx_eq, h]; dsimp only [Q42Z]; ring
  · refine ⟨426878854210636742656 * q ^ 21 + 1280636562631910227968 * q ^ 20 - 51926763480051026624512 * q ^ 19 - 144254561376465887821824 * q ^ 18 + 2618389795979775656165376 * q ^ 17 + 6660609897124318706565120 * q ^ 16 - 71284731010023721078439936 * q ^ 15 - 163726155319128706677424128 * q ^ 14 + 1144302325383560536921806848 * q ^ 13 + 2330569111895845616484648960 * q ^ 12 - 11116522958408207323745664000 * q ^ 11 - 19598682787543220100851543040 * q ^ 10 + 64606599024142686612327390976 * q ^ 9 + 95327573512141045903271598336 * q ^ 8 - 214787200202370298574227461760 * q ^ 7 - 252045325006141197489243438720 * q ^ 6 + 362277032632327748630050730136 * q ^ 5 + 311744447339728777017155426376 * q ^ 4 - 538779046563471555528986290860 * q ^ 3 - 257229553584831085515072976380 * q ^ 2 - 8691916640684222968062261694875 * q - 1238129996529219419489206016997, ?_⟩
    rw [hx_eq, h]; dsimp only [Q42Z]; ring
  · refine ⟨426878854210636742656 * q ^ 21 + 2561273125263820455936 * q ^ 20 - 46438321068771411361792 * q ^ 19 - 278577655532521043263488 * q ^ 18 + 2071556116918803295076352 * q ^ 17 + 12425533194920513168277504 * q ^ 16 - 49218743633566296688640000 * q ^ 15 - 295195767325524810045751296 * q ^ 14 + 677481594462487326569093120 * q ^ 13 + 4063064753373715514433835008 * q ^ 12 - 5511995429483513270792948736 * q ^ 11 - 33054711236608892648644786176 * q ^ 10 + 25943909543643202188792273664 * q ^ 9 + 155610197202123427095057836544 * q ^ 8 - 66634141829879535932552092288 * q ^ 7 - 398536754948701071926056678656 * q ^ 6 + 72805620877543262190582389016 * q ^ 5 + 474664322418126478554530306448 * q ^ 4 - 304172208756018092317748542812 * q ^ 3 - 441217712313741600873390382488 * q ^ 2 - 8794109074569080114924033283279 * q - 2486503731436917032745122477490, ?_⟩
    rw [hx_eq, h]; dsimp only [Q42Z]; ring
  · refine ⟨426878854210636742656 * q ^ 21 + 3841909687895730683904 * q ^ 20 - 37290917049972052590592 * q ^ 19 - 393037815247754733944832 * q ^ 18 + 1202730082761800117747712 * q ^ 17 + 16461104293436901673107456 * q ^ 16 - 15803045496155903770050560 * q ^ 15 - 366514014417705114308296704 * q ^ 14 + 3808877019718233564846080 * q ^ 13 + 4717868714013962168739796992 * q ^ 12 + 2193883889773293087945114624 * q ^ 11 - 35809793360453751342884619264 * q ^ 10 - 24693319501671671974689095936 * q ^ 9 + 156840387733717974370757143296 * q ^ 8 + 118145065692514554744262658432 * q ^ 7 - 372906610023187853636445657984 * q ^ 6 - 271100782704784041298209821544 * q ^ 5 + 402538275813113711100585409752 * q ^ 4 - 41754744217495216071140578092 * q ^ 3 - 513867626697488034526346792052 * q ^ 2 - 8933251703381520018359156452539 * q - 3752497684965019742440570519695, ?_⟩
    rw [hx_eq, h]; dsimp only [Q42Z]; ring
  · refine ⟨426878854210636742656 * q ^ 21 + 5122546250527640911872 * q ^ 20 - 24484551423652950310912 * q ^ 19 - 477703573301756227485696 * q ^ 18 + 75756839925692260909056 * q ^ 17 + 18057699591474687574671360 * q ^ 16 + 24169026164685256212004864 * q ^ 15 - 358205742093208785471209472 * q ^ 14 - 735223926899794460976719872 * q ^ 13 + 4036166648756696496387072000 * q ^ 12 + 9894173016199624990151193600 * q ^ 11 - 26158886354432863829312040960 * q ^ 10 - 70404569030026950212263073024 * q ^ 9 + 94224161497526255952211252224 * q ^ 8 + 267243354693732435773149377920 * q ^ 7 - 174220685340222343712010938880 * q ^ 6 - 516314473941486452613934841064 * q ^ 5 + 111120240681031160408181889824 * q ^ 4 + 113418666296659991513932599780 * q ^ 3 - 492522032123019845798844751920 * q ^ 2 - 9078622292046701773871346822975 * q - 5039136803634281409124687790628, ?_⟩
    rw [hx_eq, h]; dsimp only [Q42Z]; ring
  · refine ⟨426878854210636742656 * q ^ 21 + 6403182813159551139840 * q ^ 20 - 8019224189814104522752 * q ^ 19 - 522643462474114791505920 * q ^ 18 - 1219980406605823684018176 * q ^ 17 + 16691758485964401825054720 * q ^ 16 + 64482967211437641468657664 * q ^ 15 - 262665855689417399189913600 * q ^ 14 - 1370536264655756542418937856 * q ^ 13 + 2051211686048049041843988480 * q ^ 12 + 15281245346822772498692883456 * q ^ 11 - 5931268444427832043550530560 * q ^ 10 - 94340241205494254795070767360 * q ^ 9 - 14792979523035115229001081600 * q ^ 8 + 315588402772740731547156236672 * q ^ 7 + 127637123741409592554339903360 * q ^ 6 - 539774453627625641828515896168 * q ^ 5 - 281562095044615669905864360600 * q ^ 4 + 65542855479484614961911520212 * q ^ 3 - 446095725477009962097996145260 * q ^ 2 - 9212223712686676224644086492923 * q - 6345789229954913178210058665945, ?_⟩
    rw [hx_eq, h]; dsimp only [Q42Z]; ring
  · refine ⟨426878854210636742656 * q ^ 21 + 7683819375791461367808 * q ^ 20 + 12105064651544484773888 * q ^ 19 - 517926015544419693625344 * q ^ 18 - 2569560393282280670920704 * q ^ 17 + 12087804371342345507635200 * q ^ 16 + 97999274601595910150078464 * q ^ 15 - 86698384153945628949577728 * q ^ 14 - 1731915317317968634461202432 * q ^ 13 - 884218679689755366822727680 * q ^ 12 + 16378039679424053554418611200 * q ^ 11 + 19605311120142554480808744960 * q ^ 10 - 84781871817901585399555745024 * q ^ 9 - 133871849424837355588825711104 * q ^ 8 + 229471811001499974190688101760 * q ^ 7 + 411583078032176649860036993280 * q ^ 6 - 302512281397745951796715730664 * q ^ 5 - 596982641250866344598881817424 * q ^ 4 - 193582074443769679541457649500 * q ^ 3 - 467035734729829671353116257480 * q ^ 2 - 9340010340038844406941520637775 * q - 7670882017804401631216322585622, ?_⟩
    rw [hx_eq, h]; dsimp only [Q42Z]; ring

private lemma Q42Z_diff_1500282_dvd (a b : ℤ) :
    (1500282 : ℤ) ∣ 5 * Q42Z (2 * b + 1) - Q42Z (2 * a + 1) := by
  obtain ⟨ka, hka⟩ := Q42Z_2adic a
  obtain ⟨kb, hkb⟩ := Q42Z_2adic b
  obtain ⟨q2187a, hq2187a⟩ := Q42Z_2187_dvd (2 * a + 1)
  obtain ⟨q2187b, hq2187b⟩ := Q42Z_2187_dvd (2 * b + 1)
  obtain ⟨q343a, hq343a⟩ := Q42Z_343_dvd (2 * a + 1)
  obtain ⟨q343b, hq343b⟩ := Q42Z_343_dvd (2 * b + 1)
  set Z := 5 * Q42Z (2 * b + 1) - Q42Z (2 * a + 1)
  have h_2 : Z = 2 * (5 * kb - ka + 2) := by linarith only [hka, hkb]
  have h_2187 : Z = 2187 * (5 * q2187b - q2187a) := by linarith only [hq2187a, hq2187b]
  have h_343 : Z = 343 * (5 * q343b - q343a) := by linarith only [hq343a, hq343b]
  set q_4374 := (-1093) * (5 * q2187b - q2187a) + (1) * (5 * kb - ka + 2)
  have h_4374 : Z = 4374 * q_4374 := by
    calc Z = ((-1093) * 2 + (1) * 2187) * Z := by ring
      _ = (-1093) * 2 * Z + (1) * 2187 * Z := by ring
      _ = (-1093) * 2 * (2187 * (5 * q2187b - q2187a)) + (1) * 2187 * (2 * (5 * kb - ka + 2)) := by
          rw [← h_2187, ← h_2]
      _ = 4374 * q_4374 := by dsimp [q_4374]; ring
  refine ⟨(-113) * (5 * q343b - q343a) + (1441) * q_4374, ?_⟩
  calc Z = ((-113) * 4374 + (1441) * 343) * Z := by ring
    _ = (-113) * 4374 * Z + (1441) * 343 * Z := by ring
    _ = (-113) * 4374 * (343 * (5 * q343b - q343a)) + (1441) * 343 * (4374 * q_4374) := by
        rw [← h_343, ← h_4374]
    _ = 1500282 * ((-113) * (5 * q343b - q343a) + (1441) * q_4374) := by ring

private lemma P42Z_prod_scaled5 (u : ℤ) :
    8 ^ 42 * P42Z u =
      ∏ j ∈ Finset.Icc (1 : ℕ) 21, ((8 * u) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2) := by
  have hIcc : Finset.Icc (1 : ℕ) 21 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  dsimp only [P42Z]
  ring

private lemma P42Z_hom65_gt {v : ℤ} (hv : 2516412910686858690420444848673 ≤ v) :
    25 * 8 ^ 42 * P42Z v <
      ∏ j ∈ Finset.Icc (1 : ℕ) 21, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2) := by
  set y := v - 2516412910686858690420444848673
  have hy0 : 0 ≤ y := by omega
  have hprod : (∏ j ∈ Finset.Icc (1 : ℕ) 21, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 8 ^ 42 * P42Z v = 9845750389306154391956648730268495784081 * y ^ 42 + 1040590882592107227065089493435919505995523171584350860376465530149729546 * y ^ 41 + 53680404799805141514017026372453656022328591372028807707838655375629678653120261837119570634087078798765 * y ^ 40 + 1801094182521686348430438834023928737958854994845424788923503924584408533084720164089605727208562590035283489942511390361555384776385880 * y ^ 39 + 44189892379040509468495456299982991731618517189406321885618232573472551286219949960068820100389453018322542176602942666781188619333465542417766565235938652764848727002 * y ^ 38 + 845120119354050759170783973348400787547782397925160449658487525984563244490799995653089375283204089329789894182520335520079721750164537427113835889858971977864922412942496507563362454328117132363052 * y ^ 37 + 13114472273113139119200956059556781002406233183924285325180296122715634503628663682152879607041016103946664347395044006438111784239546276129458621260727236467946261355140150839094962914297325268581536317252751050551362572297921530 * y ^ 36 + 169721626345234654737852205611988336569735229581759675726991020347947180575045232453081390194382565572678332474248975482697350385705018557572434632903505524271027038423896790472363121700162745801527966665690914192706484576981989493583829349893150157729790246040 * y ^ 35 + 1868517401440897270740424571578488101986185212865907310215763580072304475816233846177050182750308833204725342729151877197641952292337556749079062002703268020030566358666465497390594808724699962853208795836455142432370931269778313409145349709196217080261294996474828883060904087556034075804793 * y ^ 34 + 17762964959575972546835579697304897174957000092208698432474030422400392358172392957093001473044664536474813570650291165541531650563388573683538844677453211799467705186137618988714405794488246586928219954102851652115803197226387087605117651142447951334725283486550034145122007670908847024308773828374469812100758959715448898 * y ^ 33 + 147506549375972332566178075404432352153780603818357165137745516990082855170331367297110152921412629259136405669232448814671290303804962980030943051386255046546831357954835892909727377505262412894621588543525133366331252617615832829809569999656455875782007485188235422500227602922766787369639678893557883891643413071541521565949877454205492704922819265645 * y ^ 32 + 1079817848030735641615019580974468489624642946971521841467537517440319931826538858234240880448417547942142033135137229203033349958672626996976457728033290244639579607980548886402196251001855581678149071314230752809279172385960638299674389045315289396433802410044061785666575496344066749547291460761140768388830769943572338589319918438639773537204157001653590482448836214352510226118880 * y ^ 31 + 7019607899434495755732804889090965688149866745038480718258789097136406148780596081612533064432394538070395600664828050868083418485425253424708854537139449515899757908009628806221358649780325875501905776919515988760146502041491788565540335206280060858801914181073376137535155603133657769224529811768654244707360527522714950481860975962903858380119535138546054493746505193016823117005096388409401821383127817027456664 * y ^ 30 + 40763612183299443480315748177002347419544110613556376014621768819091283031186704828202112492038396933091130651163142097641272671676974556341350918687250276809359329122168586341697882785082345022505668920993573850680375448187553034582363952424589729399171860663199331050643705227576927322692595975963677745173465641511925198739245252189505479536205234657158837421148941890354448840147417451287451386617963798914181465697386466808368487037257308944 * y ^ 29 + 212483165681737040733613210940567775711567654292836434346851255492664392802542468149102047005676441169274110981824030755168061367982953590861824512218584148738442932024424642138186958738384796319800646054753177027917731510616268220939466487730553994453219374734440868379880054152164633501977870037750191679372787234937242095897363913955382402758174160558851945263709107635558397557504004452201724716262931568076092075042005043413643252112855427265975260340469964696061328611160 * y ^ 28 + 998098045326924172295109140492126623131865927153479048178481205558360892378523796494374706028663086967310688984194642673218691148977388959432641035914418515212603885507505542456428412684684995146551358041606942624449612490378664625510527395937960627958150440731673587558974639483272179203218598762578894559732176461587482479515958304036891146730347966713079114443793520925424863851646117060214727705698231193589130115498851818960116064546913488856139706959329998535580028227173367847575939969662083007509600 * y ^ 27 + 4238370237473982237508200975375517287176453881398671939882842586827584835884266037754362778691645264725616360193438428862770416810076406925838667910340769418935185304485953815946693249015305059043414923297878589373462441674780240857324634591277846565482665669756750973804805684939508340516655420660881797408363161473806547148786652235282088627588425259639977598769165671381153413614516720394150176930696298133399655529762735980018150930148991308718375096328957724555772198679787412746547149478578231533321987090991896825649538069465723170 * y ^ 26 + 16311925248947756422501294330954551126550324740049857958071661800126418758444361246779441661762489553869220204974950674843749332453909508695792080780137228443809256901599026879380556851578674142621201773475374257428875787967100166203629521566704988438336434680817295676642306642313511657828996673430691583018955633983080782895710619174919727954996897911268862905238921789192598848802353646281015880064975608142997328258450565555220635864232054572082368498021410463571452178009641056233599445463596448003583594214673261917611687782334252731358887765053071039589176228020 * y ^ 25 + 57010471242515396933119606033029580454321626283332022093645723605428045583000800711634091320509609460526730858506862148782538789143768088809455771730270859702950036382787831534761950574516943377654151244842545575309823108303439065502419774213294231060640826899906267364505830704638807427686301842285515630025409959570681932683414349461423695441421055235608396108299399767592930637941001375363568559599558387922581336047331432037608491061046170367209235929185004040689685091334264505852168525487756552626164716565983129455291821448007998678145414853639382322324890662365925365934591159228689860933050 * y ^ 24 + 181215013741904366316837650516561529129750822434581231672850413593509535863034223458884975997764414377921302268910028451761060016472829616489853670354973301839422948082109737186240539372602504511230565653122253036802540182270771415409405168079974106611706390412825847999948447714828085942629284051410304102772014778655568765150316616534209569716980660105072234389768421142041087838782749703763705312189523188794651971611941903246220488033214973100422554394804029428999259540544300398486559035966467100963654073862297540998046636516017025082128488837194380770673724006572375255057473691457258842445366101090610479311658359695470800 * y ^ 23 + 524413570218988361769598778965237045722277585333794889765988369005475120095974659768005959779921949855984184477666608982460088091938145942969270635794006571681361404705606277301617220125898528885920499189980944243482816913799088392536523948925419577551857377445566131810503065296485895812597895265768216507644274408391145784995351840383491110228425563071353951095035250046843273795784738587347676977251041266551469604716066380077313151107275428067105637206763730326442596188362281348685770550376689768185394570413532828946923459003139838205361805986159348882738598191451630960481497909049458707334245304388144383188196885051011599209408650836072269897586043964 * y ^ 22 + 1382481130002187661574954735246293380753820857368961065060512605276702922272569897471776976909741439681449083423121662227854856228432440911464187319321070224098286879294653643739572407046513928048386351242008694855503356196088849662791538041441135245021141034781667329438177396247433920223371081593022352010218421065431318062803871836108637654130769402993817350889063053230354588938681661672240466186097695807478889549168007726149594830194491003947354849546217582081149557979851893796421662330838349377735176323892933668450918176071690959525711287582936825798851949481116825591218039465247960563267703264340434659010760829476118594379644938069906795207627583101403833366934273325449716511624 * y ^ 21 + 3320761847758532422936287939013626122095635097738296579127468281546773265137109971630928428955872543809442649221344272481262779418154963334230181424736319266440034479865674601006137584398918648241221928400860756014793141291065712251426385427455592874294819789212210449501732369691626006981956723873163387237062969167835586215395074094676051419805138791515314093852042297290218040597451886880946797001148334905427075587385293692285708870059626219053430236427778838483873342800156966050242512903711619358979393842161839554738541191634366356378916333578982420582744925151842743986153354770511225560527056018654328208670024036530659309081125702683058022426694478963313653516862399556502958601295009356301492503868368913177660 * y ^ 20 + 7266441727839930161460919396618812309229915792877468155534726316835752520707411642840278466443405628953376840732351211486208588053650724363567287959808318726833758204102844495428137985099137742154625917432857340853742137915311181488455738470282923893570793571618605601445864642701068465759113481689986801371609519710445389266788388449336938827233955343950416263756033394503498483310783793093629617934611655933568650527679840897245500840846346493193660914898320830281930079728875673904018450912017377132270169690445851620631153521559916321208717467837214944923638400597689790071059868949317623835239255955131907142049216732271143752589180034817815280658144581759623902749973551665657634739258841235703486054449583574586149602243335333801060208409997520 * y ^ 19 + 14475916158129682545791073695006699540782462985506851962095626866261986514869067821721486604643108862994147382814975043498056862574125113046306624298580623635066075552473570410198044136066836619267400551455151237411913109185811349544916813022913974684004675662914147682425302245132948170033764147017242351118930282251426881560549589838133142869359004889919917297216505839981906700744332164100078303847769713439425492461935321488229601465380918713091752081111865418903410033847442034989965634998129834930695673610261226447036050128481446387097956648768656073334675147396033529973940944010787305191034263015453621974135444438066768225882933752803571134192947584022536395655703188172134375737450011875205389660307864157908439526154110241874741598260069893444787236620936365541567794618 * y ^ 18 + 26227715266323391267756393193449478209994265541610384651677664743220219120454426340634708542497177244213881746602408110053708093760610324278643098976632231119966572346653121138877168508604390760814392156321886131391621339825963570042458587517122013898509622879657210432856642519025345373692608589164932213228084252320211602207217932831284589986577483834416242792012752315662743008413328960704089322627325667261638402560221323680632448175175103597313643838117661695003072682245820132277105423661411790518650241786869915471763032952493251130114639910701862732085339297845338161609885266507809065608423398573760615323103611730937661566067202647113006890810541969912096951246372186417770275464302940235645808865515645830067028674956190370828286700649061481970959433463924737279988375544576229105770849834559556876468 * y ^ 17 + 43153690089919810426503115990681946925053429632962417187664122565837185173579423721606716704677629719777166135173095222475612669529854833898042690119669119369585930407044704032630994376241220364520958717069585120676088092499138702695660125768881951879658538014536936577635994212045280708304806047353903155848936564844204365148121528837748469493125406857117493414866472729183322374146479551968725590751413921664563372087496332401123590506569313999520070603185940138125703788746197990708656132259497950910073957670803035228739992362500946267280649330716153709893352901550880834441529867441631061918286153962435796112782880484211072154067685854983698744127546702139615684371644799402696852728070948822398135307973604955566969200344106041793061316316711140714097156596516433246463898826084231570134729628218262388437642524554674381048617625876770 * y ^ 16 + 64351112821365190449764205705667340405269959840604534913493324173868743959595267939657893952668126078781618675555826644359666134300084346510509933902360898452789486916956705408813204943277811138208282111379966795693418793756260747857784700565332174680250121752221103328740540613600772200094007642011227391350578047793173530605961251677924060739910951377730121699897541726227148523454891715889902191823956890582010860502708530465506346843272229284917879839950128911556897300202152296415909801329652492195373474519268279466346259060544393986845548470706217568566609690722054495263540054657414507536667299174601119295775696466142147927880707302177217216947600947077776595467957169060141133042297225209429455453418828238037838014429935530373581942893403184350521903062223684538198136128769894686747311275774895215767455841021939095692632970920816890466005202765708783969956960 * y ^ 15 + 86750341671830362581416006951614578364817191211291751261693915915153315113524532285696673348184528961342690290715611305008716520459005382510163967617812214631890938643897838483590262006017973962995594457013158050441625643913013889685553560726273821074577316980522388087701131767727994036177313128210451316833653614100842587854227339446633423923986452906174237358228225103134671644585293314366344886405662664809092216704333509558006510023360120475987074647508211872033839145469216329857221537698838718708531205095982987108735834302778385289231620081277502568581082683935441395993127549445402654700174595397579412288086424088715499964007599991274995682583725311757225988047589868105563294372392478722779118071754396157613403802475336671019331295113395521373178323931168086362194048302308139069326045871877089328092361678810847729949249900527738403245803115441194531560228286331744934268942960699864708952 * y ^ 14 + 105386052312167650801977240756271030959037109643860482959266260851088782173222798873898553618102566916334972955743232809931626049381779241944831429868325095680114922036114771902746077178814879230428011133556645410052568545970707661007003925872256599505815895044386459525800525444359329205548277086363616566816445430978983193029557406558661201217921868497852955670758113938387935266428530537133906333761042173354476420875255681576561920539410177928491380453590285496768546096790509713398188484777456043958067277704171127151385971595871025136642332228294351726869764099440304718273000433332435242364688999387045386380271896233722034787032793935713691212585319843304542301536672712374518582188895197189663297957554853653353463896879576820167935317716685165796673217370222053765949637232443731829729710444022530468739991371169530479590347577799599201849829750632333791703941185170059813071935140264949542781389407752239316599830850624272 * y ^ 13 + 114917756479352386058279451091250402065151022678309734282368106197313670100687549833408182591841214712258095623495626106563578438064256930775791689523834054942637191059462133374378446640569849397384496586028845665614658884068479902735336973092085594460404440938109515871473235267454125550183150944996253090790637534996172628023362982480405470495958752356554400590951951388713204069420811406377413262274471118877767418414971706702101200332847170794330049092718393248761006682966809154977308293403530459369427493854491367419971959571561637476866445922833820715429688089127598114844721188220496584378123006949128344896991358196485772112114581747358988348274447640443417986056637883394788752527346269681336474076588076020016334634670334520324001461582032196607642361148220866736378824522540349886408127848970285364907314788107439534014588528965908683036748438768183073554485123982913395856451457407991580646626351526293131585540209040214305156404375496886390428528280 * y ^ 12 + 111940848801991259008189158883704064426531662566961521971518583109920368240040257057238804635291314157604090098058483853033045160752278393560289773426136596375699098229649707106800860143751719481591019402393318554077909284739623790921653977989800201734261615245732196035606407023721278028277536338751115625962432775441870091074444219566120960713028286191469492097728044058705963851950764401088432583695511436668362931656618401666467351110682011479421953303293195568389170273012750236210914221373624816257001843247819429320844954460139629931923440261131484048107649983664394679184038525412723973878139064197104204479297279536679712604960276352449397951563154771835212629802248458328540771321895498990143604530620897205733114158082721854922464242264176178572375756455198369961160933098557172138311027969487311207506511821378831735334022357787824798079864043900093669978427288680344307117038456619709513124079279679884127361713112582867117573791998592923058294763267964463822948007293931249514720 * y ^ 11 + 96830730273260631549017096036955933897577583419913642957241355010208539115407741581595482095091116911621487455909518013574153729675280295453918469432996934730260828771543409238878316567051847504965967770027326623085260974442630474134213498753154955039277422578695900547407851330626438408901797435565266523789599664229099293399334337418397678061720460152169009935154836831164198676020195217182482343663122961416453739273996642771455264384372881107833799497788387423266491454196273679249490107834342234101986930209312115775434179597980044870116207475731929045810797721493090016199195464553726554166845717807549088586408864505704564204895883972850064827108228707035030002112783181873129253385277214211335762159618907163778428208670866932368367146671294275247466459111312517970952104401722805717093252594420589396454823824226216877342390566692867167089717062936725763573607955976433607134773559225260050723515318044437182826669676512211848566912433416312382123199496045761843383863728193525658171886576424647061670154317238381 * y ^ 10 + 73838212063899972609893042251234378394676816822496127571825327747640688127717226726669567870162582397121025901390339452571434946855864994146854548566360704073660102950621608322351832740246435412959801780334086637909093921655773261056630247697767421649367055475376324928527617437013549615407136956554365352032359214206133738192578369866315509564753873217605190393504317458006846078897799837758127515622389710092992294838485663196784971926456619686447308746816942786783620892042071509627431836270734334984091035169447400478424105796542262416577201183751293621670043662767494067621765330751059929753981036968463606367856926881155266965966065230308251126534238206712994816981086087893193749996524375199316199203276433298500120232851129321576877981131945828830079316085817568601801875105394360917637288004565313207419849153319646502729548396344455569169403767881324218523931372194867463503380195233689751578202280603581820600077641145347925845660514345350460709497329565458060656503554236923366092310736812246020737795895516860635868420300952231569791375426 * y ^ 9 + 49184319742843778911423766280584111362719521868265311713226874677376860921675472624590966731532812862631931047877623167547674766067054229005482598446818161580023481039096867191784091323778573699623765659040503019099085133720526505840155839437583626795738539346673753768719608425655662053465587844830046606385887339117589507141847672874549422436088384682475219162390451190191776161587665291256120819354983107545707772155667782160672346122555238051605428404300708415735427873044448324564119093040116828339204858275699702508966923284231148121830473867170450014148991420283158078576591786988954458910690755479028534478700747018826737923322252440485460798852207763386325691103987958523610963977098689078593908275665772244006729917973084389761351522697277208128164493681148488115152830263111685643686317248872972045236872533215814182217887798766244685148146937473789311584020020147383268903872940028531678841569380554259573179630063104856685270399420800563625144406740389467400041942087096947907806451751656144087482373740619360686680244764422458363560545936304100894484888691297897990265 * y ^ 8 + 28289841646684032643127456155062649877820870123098903334432247943556998208543322243196171444299341705325219310456057004337400787584434663894073405747253949794879164698773524099531976320214560399063444877098844169182811947239609143432411751002892480773143179000820473194005612007118797896851019560715446440809863346261641575556270430772060169980377972120911089353893269386817870149092432273599910398117451445741021768237568707687188041832615562600658399116655406670886112866654033773705015759518104609092551844385046618270307679475084369295364118762090800186736009405130446228221155888722988084270845624494735902231541424943817383309279847601491635926576740675992599419181505776608390429336998257138906988880532875627832096412672575791344386708620394391782951388515745470119873120519051884192890073690658050012694183459917073762358250826358791776530576966178566572281895699013205390038573891795024408124179991411160056820154073313191981617489623435408200245547244843865707750255338915417418045211330419766399994762565358293946091715502046120086481591741057858647754489199469788020979634562797157417621386696424600 * y ^ 7 + 13842290536861593726047043443763973361155436396483994861391902629018431578837966255924280579063747588530995929413671448439822855801318675499849212969538379297132501673345945433315846326678140526965899030585809088028298637035623365815286391582975787957465663808874700105982849414877080417621509188922300346979993411709731940966107311606711799924390436041921823874244512651779236989034100437242886522106544947063148732442788126951197018456966250843311827528929104127640162022998769480390023257746851377360849967476933328208671585981602045807266114561190877375285026741231311236903802961103615358529195209452711446474709985764939316081258138081807696288107365070003474016374355513595946798169370102857742772459936916423094815373785536621489512868824628383973614207606696667082133684153271162125077684972300507594612052929847962225291436913625982087333938492155508398455912176869597930004045538470469045955338843681273456569072693678074012937243610333816158438944266854094006640372118863617296104908268033151165893381693768366065732912226599278864129034667529352059927879596732991046885866637844156523075504912823794517196152160648836987260640250 * y ^ 6 + 5648581397908709657183976343339765199928308023139468719881997017720938419588483533200302572599513216501566526135231318163575136602060952975165828617276155199877709143252278378920382370849700205295109426542140980404465785717071678176075562801675680211039682822288173003362970441629598792830620173509051085310759827517242438315378171371012452184377485913491420307947149543461322482838253083000852474076889046658980646048613635471757270694631765556202019045185625813761564548958583918551974015574568917022653036746386877047284888627339215720435841290665451816286374145723914581937292738781982225109825501912946236625510031401084517511814063852789189137991949671377207893113204647726589427057510032702294554402734695880878299102560930121943624053643250521230246444423542330543388295140406573975416185941562993235493655218469497258296770129178514251221360795585656383035156156254473554652745132762430371812143762038393099041314247768043200232848438764758982224059033229694842225196689356246292615808650774812930294046656060228692783087072452454719491025028113186738920606472706920968365574812424248314312071782871710004111324187572224438976638693186116963903319644678024627500 * y ^ 5 + 1870284625889881737431617673855179338964352286185655661953765602346752881699879242318710400237128947169083373194988867723527037219286486172031240776763656597501855342004663302542503616417566185299772923297603756578266645451433393393864519439428380743470583887395269666768296072386173784911226118822521113158632039166734169107531409514335784973667116312941425054001517467917494312409667936127868932649399259693411115374519247744333693667163799456348604406652272401272587996503624885259508592884122538132937341214298069416527451663824549038218053570479788747352960850248316909992501597221130785554961198679310171368581869056398576175991757518330890235193178902639400184450040714496428740159370174550958868858871942579652016785376030106900690286696435702551644052177392316241003406019024427083715024555399608225826987342153500293542077587765008139432937338645775240825254318247150272575639308795290511475219650377195555593778855545007332734169234440375328976471816904868412510479059184923724921006580609112948649069324784658662572694626610110860887631374313394441750087839440621949990533145420181450208489473967890062274040606520262221060130825916355093870595124843461952524238770812442217363044879756250 * y ^ 4 + 482708551717788706799832692062385372721690324696548992639064399756562372008931520774248161448109367757064279671931395319093646517002602040237504594056433216523314088826551698470871045661709673161283462713387538752819714814177864701603480232251062068161358808775415814901352806846054081327203818406850569875190169648071888780459986603431303002060771269416806463176242457905535523180636118019383977223310118302962937985642492931119918035304570266727692777327685180638455177469815997954469112710307335277995963278182251935609878584201549567568656235450463061878743642049654687197409847559358583788558930851106006304473073339277500019357342181903125945847611985434241634843561140124995742679785154024139376606876285305633886517427247788679986333178901367857086567538580368595896566736582720377440634014066466917288481665793610142946385370040995636304211864056054373069256965046565617107259967117091534040712394207120626581434951455783908469644873076372933149987022786017539352742777189075876753475620481867942812205349383875920480898285652518099275062460903427992269224587467433989020879156374325134719796969576973780849252673112924966261637515431916110617404055680703843011864349950840566202815812499489702499570262894503254178375000 * y ^ 3 + 91102052373119905659820027273148768957535810584036812113036213134167383419708911704565114911498567151735807139811298994085621066846589618155469546130030143617419325227091077591332155797982376963963739539298540073172802320382224198501660051127816626140403945652871538865474950472924293851609758199897757458335926662367924291384448334893429664490089060151006550050822456413895790764814638988170294814951101239326679114233249757987773501266571898415712713078590924149878527751601493361427529228437704347496242774990435966680489399084365736934431519633660324791691125907285697716389383987850288717146875827515423289213982185277712522682462177967918399894028556365826513750274424551798142516434733588601748109595870701048538358261638760059195789097627808852462175500734943429649991828472851627209595422159776709505433104337025247126926136795276503066440420077089892493292886477517799010438846722397373977955104981723060003656759073909922428787193295873433946323336832578374547842595263168798858343955544717003973944157700342265592945143478513367389136584734891240397743021162874354152452630044854357541645017256243600408930411958511442473161543789655035515702031429367982888783648193358064176397801620982197826329024879800519930278662217642448133116096821490078125 * y ^ 2 + 11182945403989722144778980641216943775218373597343626995262453189096914695707592502686313709296369851624941841279488073095188368205978024815916142812965350254569986199596930782278195629957663018981613333069765377825976743514574802688285896091371514212199262422816107679123066397689773425698787774396813628146813094050636207343666504789838615108490344834381798746252471615512137518338826541714633140801378867019974176044317848072466360887175100287947070339004609015836980243395671961739566467509768999747261356365496368123172513500037724300663496500872922038065240577881314310710304804838282870813403871048660039132008298168962612763425069085158751297222423865551999442589736034834640114707984814710954837375883007756786219473030098353939251534704782016874218615453067842678598146602819708604567332439135129926086247663517055259174906693559123320105134896513437950605012901293301538052933998843233174278982463922510020840758017817752126722268174703245894417860690604918459456431701524899945928355391951282197587304769591538289968274112415716657194279152403711180510651431206423956596548981604053507137408374750052607998433279445476816676355564356678150719827122081952940866990087593731189718010345909666861209754033934949369839494719503837174167467396847898626552001950345715397446628906250 * y + 670021623669190608277676883241051333025576164512772515767577868865338990493061140094511170894808845763261676496439943744966951867828441891915132406006238263886147547034730404175120369771253496446911166808617407938227925847249806166038738578596489758560321262187609695832869507583959117733204560837058497703217680226745364866122047971725528049753160195350187400522782275191274313730837119565454341996829046827419025106730238360160919124007418339868563399693720969233721971989345517611069369489443442405187415597907122628218967722831792007972076677010771231629623732300943110389379983176694886552977662666017346403445227673094393923108013944533658140625587034022452984565848319353385179080846476280209694262306511282262478638126559198502002526287159347538926964605329010785648606072921537089224702598893740597366888463084519939764439239426438296855114265445371701688645537824316514481759147924238040526697759922655598193680882240271106953645621547831250958093291100697904498014358749641681422609329829292806685408415242503586008580485556094790254209998924319290956876893727433769180406159821118170644992900093201110255137654164394365010527271920919087637972418103258610530505385577977363881927594700625496320666174722985312287276492718101842747185827269224019196338415431798721473438747904684268315471973842090869140625 := by
    have hIcc : Finset.Icc (1 : ℕ) 21 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21} := by decide
    rw [hIcc]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have hv_eq : v = 2516412910686858690420444848673 + y := by omega
    rw [hv_eq]
    dsimp only [P42Z]
    ring
  have hpos : 0 < (∏ j ∈ Finset.Icc (1 : ℕ) 21, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 8 ^ 42 * P42Z v := by
    rw [hprod]
    positivity
  omega

private lemma negR42_s5_upper65 {v : ℤ} (hv : 2516412910686858690420444848673 ≤ v) :
    negR42_s5 (9 * v - 344) < 25 * 8 ^ 20 * (-R42Z v) := by
  set y := v - 2516412910686858690420444848673
  have hy0 : 0 ≤ y := by omega
  have hdiff : 25 * 8 ^ 20 * (-R42Z v) - negR42_s5 (9 * v - 344) =
      6100858444424609904922923011026266264752414663891100124839936 * y ^ 20 + 307045579116460670560798317767609030401543725983753598574777838111023892999673165997340098560 * y ^ 19 + 7340207864850857018138806377818422376329626471182363568232679335574434372897311821336771307312520705780444563517110329278464 * y ^ 18 + 110825963029415504318843434937725953030998925494785264520924203589741044354806486995449958630192278293045597898563726452314859879258317458937970211381313536 * y ^ 17 + 1185256507877734057775536220343221208748313975718866487247293853854752362060682068147320163633027320202528740415141286203158542121680721565814508166741787517447522765811731569950444486656 * y ^ 16 + 9544303292477281335508017008735097380288422605494725316415648510472855861850918648049600762389428698938907077170291904062503098012005933572133775778052069559543082934515591810244345880373662830213625598596574099800064 * y ^ 15 + 60043520071752310737052252189109737688451473161165099083268571747835841968186061497318648376801398196993247474553918043059041460815225338190209487485216456893174664803463918453914153343438857370747202379890519616389539561185285320045656845783662592 * y ^ 14 + 302188578223286109251534779241876576231744797863903699199243954791260271944971119827391949389975716070913453065219933588296710403765134706929576805234392420865820524143264445226965637140277555200594075653876211856644120502504299874556854058499056518714318922225136810511543828480 * y ^ 13 + 1235700764517672178444379393420614614065171275647159017879579702425016663897054701260415973427562046980089385857273528475414985223393805873812077911088870179045106535916700639110083555970830516069109357941978033678240930960054325932983914008196443585355512337188582391003385533307918451740452413227932083290112 * y ^ 12 + 4146044476770522669137881117093465906528549198433958023574542295386379172968952983522407614369216779459392163980883163434312662422088459848664228486813538322120434413251208279337799147764387591069016102872927884773192898986549113038951277167931105391373016428012622796549150023229098963903315288688896152999938957868960401227881077832417280 * y ^ 11 + 11476475834590013534986316515552465365135505716302997166587536387763236914501623636787545653264726175431067898027736057681404531633214025999120158870530281785923060685916166713988726088127693218380879084288252915131067486994509654158146000526057853906037251644755449532049987664395598375939016440270005873852582177426660185503463918268325911003580140050699188601959219200 * y ^ 10 + 26254138144861865253547892802162681615151750099416492383560818376495643012371985871838707951714452437947638429820110930496433808880538803798219178274734120210630442287474160863069246821249493957347720639002302772550415656526370392240776304298174700189160906715962274810152991097594865136803774098488564579270894808150201243645997642592772727269230322045711983390184875544251687717252279800752318185472 * y ^ 9 + 49549689140015048126254206666767366495968398589424231043156668521527698917847992357768067858241305880607605408107223531185445379673835032223128499402940016008005336619987893082590481974644086752868646977698162849760356243005490822450061726160954412143241572598235490719313271362850861368963373542585871127553453353688880946488447827296569491428370151169152010801259121030902188073698157193734355005811055444612240702210346397990912 * y ^ 8 + 76730755367664184180078935191763203959179817334746056704515468206725885064712627075137541767896256353460327264345639275252051468702808789957490712104068741340071438171009604918788144501662485822581614842864501751720900430414735965639738449876026314992849675265608100252825261352321147581540036275437045711900018884577765334451564498717606717977606264212395835859027760621785413996624364308974129045300275494910257102940448611708607840834119871259453663970590720 * y ^ 7 + 96543131726972567881086869035288272011663933451048842998236908852441483352060745035034032058494162081467453570956868835517925464900235858962773351217914539526826374870102828048219542047982578600380102646889263338471749636130319593188962293979334180727550952997366109944396447509023713363019373653929627514399094877915363575111823777222447709976632062209127932204655831914028630796785609354166702825421797675714135387003487333851996438800458141482319183840589785958157524905670752521389342720 * y ^ 6 + 97176953246358341623558088048793016943483299165681785053848782375079297033150546239009889160958207616232272238746423103322328110733487663667798413128184667615500552461489570980926075395180866635172934279690672914741338058131197037442255101257194673108415649700257795921231983153162608557058258296288484106037749643618045107785962426961913519301475753503409542785874339129184346969497928254187912415431261457586419771481752809918365488094275688114435514886102781431153740700455370496621519181171786212499812072959787401216 * y ^ 5 + 76417918678234180060485756281624177588367768609488314253829501408391094188426327251985616869560712384379091173815599766993237800258818340446449585173360187215278901414123416157380895595873021445627066814285070015737887766857172431307168286102606850363749462803580489781064901230151281212429865709862807896542028977644936674333448954128775708552790008825552131757462345006622901270356246922570405548117883554661157765699369722680882921822989489088613777780837698848847731140586890200578591510834494711065048178152373705087812403294178923316255079530496 * y ^ 4 + 45246832275229867824813863214667725550386856525689935008140191909807873191070308650476216897884891515967735182157674457211854642855254325074670358371524740214131938379920705671956837501494161255279554857505622667348235417382503554178126648203952992745415668977146902226031015259877340534858436298039065866752623139410317785366052997064785108657345474286059024308690447916298294944651386566633099614127372579813233847100966295118963551349910709220445738931724750139421032127091406233800505758212863603442906182240936851502486355001228731601760209442137355918545482032865642602823680 * y ^ 3 + 18976618817511882095698854625380066596781643401010939593499891501485230226097908287244388722835425264948410372477048917232741435927671791308514594479994881576061747294174570302995011676898230071362382021511306227909494796366884085842772515149309961628467494388509583600842639982224821387706782122399321108512200484389851455999943146640894304739572793001607700798701177185015869793633291619058087137364479737414320670226727825248678956677863497180749310722749461023743607402184466397804290517051420674649173880241569967064166787974804025620556651807869447058490694573582267605169229931927701305254386083045048320 * y ^ 2 + 5026632483533693656170382660448396908778485077604819100228376590178770608470983643672806474153246188429227114686611342757714520035765147342489294129104803021648723594588813347740185808795852552652648980413309111485887406960959494561054595978639467654880944381528561450660845607715053876600602267843402949616923082357915919499907802688802071161751169860775908348014564989668653770594986957577305187022375517083404252602724602255831683676297682290510585251573686450729784247880626213273226111038456837862216794625457019291677200393785156283510742722028927163515812303329497906420539029602027366251413147499416363062191119381965011899934310400 * y + 632454143942106767061853660790255090728693476163374390162661527255223933677925737412784042028024464554544267839340990551386779498787690529356725887740544481456870137144144902586583355164064260277014037132288817564493906133963889301098106240312378054710915223186705636712928026388639000054401540841079735185250944627127981071441154763529328895296129189413560274195720818648119327450535988567977764340175776178538107439045344031369341184774363047172624374862911551631740395318520941372539169233140996309147964250364247141669467046362397469677131634988834366955693909368874316925856894396808131265708870807178180828989288812030774918562980946937295351854315607184549085184 := by
    have hv_eq : v = 2516412910686858690420444848673 + y := by omega
    rw [hv_eq]
    dsimp only [R42Z, negR42_s5]
    ring
  have hpos : 0 < 25 * 8 ^ 20 * (-R42Z v) - negR42_s5 (9 * v - 344) := by
    rw [hdiff]
    positivity
  omega

private lemma thresh_42_pos {v : ℤ} (hv : 2516412910686858690420444848673 ≤ v) :
    0 < 1500282 * (10 * Q42Z v - 1500282) + 24 * R42Z v := by
  set y := v - 2516412910686858690420444848673
  have hy0 : 0 ≤ y := by omega
  have heq : 1500282 * (10 * Q42Z v - 1500282) + 24 * R42Z v =
      3932899246080 * y ^ 21 + 199046848656763458987427054118500376855445504 * y ^ 20 + 4787750608750835772860103941710016735567672311883930371118863407455600640000 * y ^ 19 + 72780157031750514334287535022636007478593912361752972905027030597158141810880339928866808106026451770015744 * y ^ 18 + 784251724800836446382591001895486572375727108083807437779494629338487693406187787637647949594420759200939309598834456240617807317909241856 * y ^ 17 + 6368523573258907991792139706462627727226604478188169444225296176737128226649439686229749288050432080585548100193420707204054690736906901862154079257051885351284709130240 * y ^ 16 + 40444749125786025455581428376629361428665996831200043933808994285686723397491290026156048487493960814404024824362218872677410591169464620908392543327261704497598082543205186753718364212414107737587712 * y ^ 15 + 205737992572725463286792932383931739959566431449166244172772111827675512367450724474970025632705155375919263025399144377611499961546972450127944103290742904876546770587561622640335469425442257355159412577803057659917132996268654592 * y ^ 14 + 851614877054969152028951528897609546963174001389053585519730403539561553530049956913579759493583560569016452539050194350596508123325490490006509558482129697639305310405412274695195457800966864226352807495155038312883593704233640877152719900412078970344077680640 * y ^ 13 + 2897738156747908634277852884685273337535343067758097680345630662873363789798747407987562539001093668614721577271047649580353748344199140745678913808859259845363507726301106694934060489955525559487871173836306210040372860494394820256354000915003197371421972984815983938356338943500321723850752 * y ^ 12 + 8153210071329959895179454919822718420221943034516141855099883163313692581663494087843197249591908017669083578848849203295881571243106380741427508564987489527209966891856764530959492484013943799689548860661032895594369056838982875198861791461769140943843031349728868564714146875810785987455611461523694327473122670627721216 * y ^ 11 + 19014351369207486776827704011111028226127916757598380007442026979739647554941362607861414622746359139641088658038976040934116696101194451363407586055790684771872227188057064754673749288739569505935574657571661462042895738885896982475008625615871682467857481046801709750815144090377353515831733903798490819705642385350207248220448768402657056041079605760 * y ^ 10 + 36722558097386849814168856682178740827328067791776043058608641304935893998553140841553462885280994898381005496241717075270320330714440762775407462655940279709827025779643057448545952826153529109222090213246349890844880044282452318663488012537989510526065796317531860033180874089058124042407534163020571006907891796505322857728490734840952078729561384213420891020750449926360126062592 * y ^ 9 + 58486536851928095754236310827962147899554719984669000603942311923960197447763958061417623514852348050218334025559002026009304381308848674564846316671956945249523748443610990278203663088937051988492960393105748504708121075738263773926501436077305009574710773125852377036927900572146755487619935617189526516672517891856527644044238202192281515577793599792700040914057844721744500868468545937516419813493761153262592 * y ^ 8 + 76207810077316656117405715864746076029146806504945145718695490198445534312438680949664689592034018722625900640811717043105709904459839120848643661978484128603989486914252656122116420012960867509360975316821859249857823971360963633359204636730408631729123456495211571668614471958466608423554326003571943173835996107092996753084052661180029920896225845962150670864153614393230143147789280679864217760958882209186517360686032032187262456193902080 * y ^ 7 + 80223954117016894448666645421475148884029392416657452885155884661343769701819080699469356107685267715635004854637880688498726349612121802502239337701529438208443236884788297698647533856575795400477711277255601451913301021920601771068010624643810046929013372904747506038019718698503862146876266322935053442827738886737695610796741345399807559499966251562243359503577037244760614450824501554681102263036495968842623638189267328265556798379530629979200044829195971768915929088 * y ^ 6 + 66957117560872452978649996751188037547525856455031351072488285245163933547838414700358660117777260936205423239742955801641921788391726795420235733733798999102899472804317208494377752427946007518566068756346927502027957861935919423683071150923443201684196295432222607637192258988325728842381229203848244662152709479800435536320157786469044213457258870177512118496159855390948357622282294141734035473965058117134388915904653254511431715202563837224789334790986544096466588442598488949146760945576509019744 * y ^ 5 + 43082848522689514702955409133826641801172667976698592147558075314917233361137248615648433545448073855942849050550877610076321111772304554223227186832465755834635098412863370341279970262841355096513469829061926701193300678601588689217900438907932444739411533342158045822989855796032676727791117175629628160694500157594955002119600475999011329117916350602905714400626732316089469500758086622591040157409695496261305548145509339228850452527378863911449421914244361297986456983764377321242217283839113245049180360640641890993014132460320 * y ^ 4 + 20472024748503486754462826572517863738153874381868000578012392802637122892101549972413405922352200314483063026854218112102714209725692560118714092372010207451598968988742509911733367068660369659844700433133956310644557674649279265106565829129164231040739401268293989719728161667572621168875851462322504721471916356619370901622650209127612815100198651066563013833552467156234606273341214030704732183167375070115250415101212820730686060131437461263581651925737931108827940653232333722335595762802316073936979714801355432819201637609639933629131110777935744881181008 * y ^ 3 + 6695776233662374756195684316468497121650538880622537317734406490473362542566424045090963906716825557248354303867383682798811165902138656272090267955073647846139339649306421229993681504754455868352677747227823182436057777236225180158582049960539274581457805866983662399731362926465821824777043637529740051404882875748694577143288667275115350146826064840855136605573057457830199209360809590750661747180748370215116929230238939744907327257501776003420187643336628739947644547119245405594068499447024699010837771348319565049110027986572910143126440726890888821156057650303139806518849422742370776 * y ^ 2 + 1322988124783491420761410842885730457680181072442504533796370595922875559245337275978077981205499810924057324237973164112115580833069523416202222214065088739286576838351133433528882973924399432212635910544465732022003579845344905779810887720058396877335541990116494415441549961469263930758194926270708018138992199520956536338781971473145256594081295690798097400137898824240096961923556893582496273864350569845457164685371443805905771169795334359952494629596046114258932953095301125812992011777485457639519026258307811629969168664308784706439844363975781547069442644822261230386828431656024421041192976379745301387918227940 * y + 115160937515973297205576025482709910130688585659841310742389500352941339820642373859594243648019671078288756316505357184699250482049966309380201764062638803213171457508106655599406346356644646294371692315366882898097258663990414077732958454020859163400742189384851821230403933729699065718864420953850452703769192911958269307203794217052461107591977389720041280734133694491831095323721863146935079916541853919003652108515278331512145123979363385082132119569715675815813769341123038662650757194961559249637815488494478276536343734088815120793640943698728040761548528862533540187667647698867780910644453482675891288975276838039604335723288134622042454776 := by
    have hv_eq : v = 2516412910686858690420444848673 + y := by omega
    rw [hv_eq]
    dsimp only [Q42Z, R42Z]
    ring
  rw [heq]
  positivity

private lemma finset_prod_le_prod_int {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℤ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hps_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
    exact mul_le_mul hga (ih hfs hgs) hps_nn (le_trans hfa hga)

private lemma finset_prod_le_prod_nat {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℕ}
    (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih fun i hi => hfg i (Finset.mem_insert_of_mem hi))

private lemma asymp42_excl {m n : ℕ} (hmn : n < m) (hv_ge : (2516412910686858690420444848673 : ℤ) ≤ ((2 * n + 43 : ℕ) : ℤ))
    (hmid : P42 (2 * m + 43) = 25 * P42 (2 * n + 43)) : False := by
  set u : ℤ := ((2 * m + 43 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 43 : ℕ) : ℤ)
  have hv43 : 43 ≤ v := by omega
  have hvu : v < u := by omega
  have hPeq : P42Z u = 25 * P42Z v := by
    have hzm : (P42 (2 * m + 43) : ℤ) = P42Z u := P42_cast (by omega)
    have hzn : (P42 (2 * n + 43) : ℤ) = P42Z v := P42_cast (by omega)
    have hmidz : (P42 (2 * m + 43) : ℤ) = 25 * (P42 (2 * n + 43) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  have hu65 : 8 * u < 9 * v := by
    by_contra hge
    have h65 : 9 * v ≤ 8 * u := by omega
    have hprod_le : (∏ j ∈ Finset.Icc (1 : ℕ) 21, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2)) ≤
        ∏ j ∈ Finset.Icc (1 : ℕ) 21, ((8 * u) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2) := by
      refine finset_prod_le_prod_int ?_ ?_
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have h2j : 2 * (j : ℤ) - 1 ≤ 41 := by omega
        have h1 : 0 ≤ 2 * (j : ℤ) - 1 := by omega
        have hsq : (2 * (j : ℤ) - 1) ^ 2 ≤ 1681 := by nlinarith
        nlinarith
      · intro j _
        have hsq : (9 * v) ^ 2 ≤ (8 * u) ^ 2 := by nlinarith
        omega
    have hgt := P42Z_hom65_gt hv_ge
    rw [← P42Z_prod_scaled5 u] at hprod_le
    linarith only [hPeq, hgt, hprod_le]
  have hR_bound : 25 * R42Z v < R42Z u := by
    have hs5_lt : negR42_s5 (8 * u - 344) < negR42_s5 (9 * v - 344) :=
      negR42_s5_strictMono (by omega) (by omega)
    have hup65 := negR42_s5_upper65 hv_ge
    rw [← negR42_s5_eval u] at hs5_lt
    linarith only [hs5_lt, hup65]
  have hQu_lt_5Qv : Q42Z u < 5 * Q42Z v := by
    have hsq_eq : Q42Z u ^ 2 + R42Z u = 25 * Q42Z v ^ 2 + 25 * R42Z v := by
      linarith only [P42Z_eq u, P42Z_eq v, hPeq]
    have hsq_lt : Q42Z u ^ 2 < (5 * Q42Z v) ^ 2 := by linarith only [hsq_eq, hR_bound]
    have hQv_pos := Q42Z_pos hv43
    nlinarith only [hsq_lt, hQv_pos]
  obtain ⟨d, hd⟩ := Q42Z_diff_1500282_dvd ((m : ℤ) + 21) ((n : ℤ) + 21)
  have hu_eq : 2 * ((m : ℤ) + 21) + 1 = u := by dsimp [u]; ring
  have hv_eq : 2 * ((n : ℤ) + 21) + 1 = v := by dsimp [v]; ring
  rw [hu_eq, hv_eq] at hd
  have hd_pos : 1 ≤ d := by nlinarith only [hd, hQu_lt_5Qv]
  have hQu_le : Q42Z u ≤ 5 * Q42Z v - 1500282 := by nlinarith only [hd, hd_pos]
  have hQu_nonneg : 0 ≤ Q42Z u := le_of_lt (Q42Z_pos (by omega))
  have hsq_le : Q42Z u ^ 2 ≤ (5 * Q42Z v - 1500282) ^ 2 := by nlinarith only [hQu_le, hQu_nonneg]
  have hRu_lt : R42Z u < R42Z v := R42Z_lt_of_lt hv43 hvu
  have hsq_eq : Q42Z u ^ 2 + R42Z u = 25 * Q42Z v ^ 2 + 25 * R42Z v := by
    linarith only [P42Z_eq u, P42Z_eq v, hPeq]
  have hneg_t : 1500282 * (10 * Q42Z v - 1500282) + 24 * R42Z v < 0 := by
    linarith only [hsq_le, hRu_lt, hsq_eq]
  exact absurd (thresh_42_pos hv_ge) (not_lt.mpr (le_of_lt hneg_t))

/-! ## 4. Main Theorems -/

/-- No integers `m ≥ n + 42` satisfy `∏_{i=1}^{42} (m + i) = 25 * ∏_{i=1}^{42} (n + i)`. -/
theorem no_sol_twenty_five_forty_two_Icc :
    ¬ ∃ (m n : ℕ), m ≥ n + 42 ∧
      (∏ i ∈ Finset.Icc 1 42, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 42, (n + i)) := by
  rintro ⟨m, n, hmn, heq⟩
  have hmid : P42 (2 * m + 43) = 25 * P42 (2 * n + 43) := by
    have hm := prod42_midpoint m
    have hn := prod42_midpoint n
    have hmul : 2 ^ 42 * (∏ i ∈ Finset.Icc 1 42, (m + i)) =
        25 * (2 ^ 42 * (∏ i ∈ Finset.Icc 1 42, (n + i))) := by
      calc 2 ^ 42 * (∏ i ∈ Finset.Icc 1 42, (m + i))
          = 2 ^ 42 * (25 * (∏ i ∈ Finset.Icc 1 42, (n + i))) := by rw [heq]
        _ = 25 * (2 ^ 42 * (∏ i ∈ Finset.Icc 1 42, (n + i))) := by ring
    linarith only [hm, hn, hmul]
  by_cases hn_base : n < 514
  · exact base42_excl n hn_base m hmid
  · by_cases hv_cut : ((2 * n + 43 : ℕ) : ℤ) < 2516412910686858690420444848673
    · exact checkChain_sound cf_chain42_ok (by omega) (by omega) hv_cut (by omega) hmid
    · exact asymp42_excl (by omega) (by omega) hmid

/-- Official `Finset.range 42` formulation matching Erdős #686 (`N = 25`, `k = 42`). -/
theorem no_sol_twenty_five_forty_two :
    ¬ ∃ (m n : ℕ), m ≥ n + 42 ∧
      (∏ i ∈ Finset.range 42, (m + i + 1)) = 25 * (∏ i ∈ Finset.range 42, (n + i + 1)) := by
  rintro ⟨m, n, hmn, heq⟩
  rw [prod42_range_eq_Icc m, prod42_range_eq_Icc n] at heq
  exact no_sol_twenty_five_forty_two_Icc ⟨m, n, hmn, heq⟩

private lemma prod42_pos (n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 42, (n + i) := by
  apply Nat.pos_of_ne_zero
  intro h0
  obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.mp h0
  rw [Finset.mem_Icc] at hi
  omega

/-- Full unrestricted length-42 exclusion (`m, n : ℕ`, no disjointness assumption needed). -/
theorem length_forty_two (m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 42, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 42, (n + i)) := by
  intro heq
  by_cases hmn : m ≥ n + 42
  · exact no_sol_twenty_five_forty_two_Icc ⟨m, n, hmn, heq⟩
  · by_cases hn_base : n < 514
    · have hmid : P42 (2 * m + 43) = 25 * P42 (2 * n + 43) := by
        have hm := prod42_midpoint m
        have hn := prod42_midpoint n
        have hmul : 2 ^ 42 * (∏ i ∈ Finset.Icc 1 42, (m + i)) =
            25 * (2 ^ 42 * (∏ i ∈ Finset.Icc 1 42, (n + i))) := by
          calc 2 ^ 42 * (∏ i ∈ Finset.Icc 1 42, (m + i))
              = 2 ^ 42 * (25 * (∏ i ∈ Finset.Icc 1 42, (n + i))) := by rw [heq]
            _ = 25 * (2 ^ 42 * (∏ i ∈ Finset.Icc 1 42, (n + i))) := by ring
        linarith only [hm, hn, hmul]
      exact base42_excl n hn_base m hmid
    · have h_pt : ∀ i ∈ Finset.Icc 1 42, 515 * (m + i) ≤ 556 * (n + i) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        omega
      have hprod : ∏ i ∈ Finset.Icc 1 42, (515 * (m + i)) ≤
          ∏ i ∈ Finset.Icc 1 42, (556 * (n + i)) := finset_prod_le_prod_nat h_pt
      have hcard : (Finset.Icc 1 42).card = 42 := by simp [Nat.card_Icc]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard,
          Finset.prod_mul_distrib, Finset.prod_const, hcard, heq] at hprod
      have hP : 0 < ∏ i ∈ Finset.Icc 1 42, (n + i) := prod42_pos n
      have hpow : 556 ^ 42 < 515 ^ 42 * 25 := by norm_num
      nlinarith

/-- Direct interface to the `k = 42` case of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem no_ratio_twenty_five_forty_two (m n : ℕ) :
    (25 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 42, (m + i)) / (∏ i ∈ Finset.Icc 1 42, (n + i)) := by
  intro h
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 42, (n + i) := prod42_pos n
  have hd : ((∏ i ∈ Finset.Icc 1 42, (n + i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hz := (eq_div_iff hd).mp h
  have hn : 25 * (∏ i ∈ Finset.Icc 1 42, (n + i)) = ∏ i ∈ Finset.Icc 1 42, (m + i) := by
    exact_mod_cast hz
  exact length_forty_two m n hn.symm

/-- Bridge theorem discharging the `k = 42` branch of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem erdos_686_variants_twenty_five_k42_bridge :
    ¬ ∃ (n : ℕ), ∃ m ≥ n + 42,
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 42, (m + i)) / (∏ i ∈ Finset.Icc 1 42, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  exact no_ratio_twenty_five_forty_two m n h

end Contribution.Erdos686FortyTwoTwentyFive
