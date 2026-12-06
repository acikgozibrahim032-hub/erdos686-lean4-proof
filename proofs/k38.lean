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
import Mathlib.Data.Int.ModEq

/-!
# Unconditional Exclusion of k = 38 for Erdős Problem #686 (N = 25)

Proves via exact scaled polynomial square-completion (`4294967296 * P_38(x) = Q_38(x)^2 + R_38(x)`,
`S = 65536`), modular congruence (`38 ∣ 5 * Q_38(2*b + 1) - Q_38(2*a + 1)` from oddness
and `19 ∣ Q_38(x)`), Level-1 Taylor-shift positivity above
`v_0 = 11855179813690195974495871755706`, an exact 19th-power sandwich (`(x^2 - 482)^19 < P_38(x) < (x^2 - 481)^19`)
feeding a 45-window continued-fraction lattice elimination across `305 ≤ v < 11855179813690195974495871755706`
(`decide +kernel`), and finite bracket verification over `0 ≤ n < 418` (`decide +kernel`),
that no integers `m, n : ℕ` satisfy `∏ i ∈ Finset.Icc 1 38, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 38, (n + i)`
(nor `Finset.range 38`, nor rational quotient `25`).
-/

namespace Contribution.Erdos686ThirtyEightTwentyFive

def P38 (x : ℕ) : ℕ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) * (x2 - 529) *
    (x2 - 625) * (x2 - 729) * (x2 - 841) * (x2 - 961) * (x2 - 1089) * (x2 - 1225) *
    (x2 - 1369)

def P38Z (x : ℤ) : ℤ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) * (x2 - 529) *
    (x2 - 625) * (x2 - 729) * (x2 - 841) * (x2 - 961) * (x2 - 1089) * (x2 - 1225) *
    (x2 - 1369)

def Q38Z (x : ℤ) : ℤ :=
  65536 * x ^ 19 - 299466752 * x ^ 17 + 554687291392 * x ^ 15 - 539155934932992 * x ^ 13 + 297677586622121472 * x ^ 11 - 94535783047058705664 * x ^ 9 + 16683712262141878550976 * x ^ 7 - 1514693311986506900473056 * x ^ 5 + 41296782939729521022002886 * x ^ 3 - 22042605091436216106721826561 * x

def R38Z (x : ℤ) : ℤ :=
  -3726529077771961985593124338937724928 * x ^ 18 + 12094782589102436725706356901877535473664 * x ^ 16 - 15521494189911891967173236743354268226222080 * x ^ 14 + 10092866581198842180113690800186304531255146496 * x ^ 12 - 3551501261911305714980622546633448368624480621312 * x ^ 10 + 668048534961040793685015111591662080400304000142848 * x ^ 8 - 63387218576377666205052649969439662525099959930432228 * x ^ 6 + 1751967382435746948075268826887666076780978295303070092 * x ^ 4 - 485523885121096059625065246221523661365160145823301086721 * x ^ 2 - 288849568558179749758292775401919428469719040000000000

def negR38_s5 (t : ℤ) : ℤ :=
  3726529077771961985593124338937724928 * t ^ 18 + 20928187300767338511090986287474263195648 * t ^ 17 + 54727486635932425780968088792661583724544000 * t ^ 16 + 88490445828973450296449251381744175282034573312 * t ^ 15 + 99076356317303039569934872806317015600145398497280 * t ^ 14 + 81509156037586531793634934616745269569127320532287488 * t ^ 13 + 51023132223244309857017745051372034646456955758448738304 * t ^ 12 + 24827172270432536686783738097939168215863947292840856387584 * t ^ 11 + 9510235237424995358091088642858861913225880730640186729299968 * t ^ 10 + 2886168871021547624896283808270768356061424635191854991167979520 * t ^ 9 + 694735607802810081875816721115354240157978300349518455091069190144 * t ^ 8 + 132147550082733069445015217244662831142388844140976356937037363806208 * t ^ 7 + 19684884204752195952344272602581407836775060767728413792688228102307840 * t ^ 6 + 2261262739833513304135102608041407649446752792126554439240232008582955008 * t ^ 5 + 195520852781881139473739716988016501603332741970118422821969705658684014592 * t ^ 4 + 12251102446997133044986471976628739404760110042898650202381034976852622442496 * t ^ 3 + 522532153097321028645827040054467189966518289860886222639085279665168431710208 * t ^ 2 + 13501727351613924388075831646682582454314556203676066328427468876072304584425472 * t + 158678944991895699137824320381825343221395887480744029594651942940930169829851136

def D2 : ℤ := 1000000000000000000000000000000000000000000000000000000000000000000000000
def M2_lo : ℤ := 1184611078712464611844656530833522692247512321851710658915315771813338663
def M2_hi : ℤ := 1184611078712464611844656530833522692247512321851710658915315771813338664
def D1 : ℤ := 1000000000000000000000000000000000000000000000000000000000000000000000000
def A_lo : ℤ := 1088398400730387242075691680292155727636091866315222489919108776976571191
def A_hi : ℤ := 1088398400730387242075691680292155727636091866315222489919108776976571193

private lemma mul_lt_mul_nat {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hd : 0 < d) :
    a * c < b * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt hcd))
    (Nat.mul_lt_mul_of_pos_right hab hd)

private lemma P38_strictMono {a b : ℕ} (ha : 37 ≤ a) (hab : a < b) : P38 a < P38 b := by
  have hb : 37 ≤ b := by omega
  have hab2 : a * a < b * b := mul_lt_mul_nat hab hab (by omega)
  have ha2 : 1369 ≤ a * a := Nat.mul_le_mul ha ha
  dsimp only [P38]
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
  exact mul_lt_mul_nat p17 (by omega : a * a - 1369 < b * b - 1369) (by omega)

private lemma P38_mono {a b : ℕ} (ha : 37 ≤ a) (hab : a ≤ b) : P38 a ≤ P38 b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P38_strictMono ha hlt)

private lemma P38_cast {x : ℕ} (hx : 37 ≤ x) : (P38 x : ℤ) = P38Z (x : ℤ) := by
  have h1369 : 1369 ≤ x * x := Nat.mul_le_mul hx hx
  dsimp only [P38, P38Z]
  zify [show 1 ≤ x * x by omega, show 9 ≤ x * x by omega, show 25 ≤ x * x by omega, show 49 ≤ x * x by omega, show 81 ≤ x * x by omega, show 121 ≤ x * x by omega, show 169 ≤ x * x by omega, show 225 ≤ x * x by omega, show 289 ≤ x * x by omega, show 361 ≤ x * x by omega, show 441 ≤ x * x by omega, show 529 ≤ x * x by omega, show 625 ≤ x * x by omega, show 729 ≤ x * x by omega, show 841 ≤ x * x by omega, show 961 ≤ x * x by omega, show 1089 ≤ x * x by omega, show 1225 ≤ x * x by omega, h1369]

private lemma prod38_midpoint (m : ℕ) :
    2 ^ 38 * (∏ i ∈ Finset.Icc 1 38, (m + i)) = P38 (2 * m + 39) := by
  have hIcc : Finset.Icc 1 38 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  zify
  rw [P38_cast (by omega)]
  dsimp only [P38Z]
  push_cast
  ring

private lemma prod38_range_eq_Icc (m : ℕ) :
    (∏ i ∈ Finset.range 38, (m + i + 1)) = ∏ i ∈ Finset.Icc 1 38, (m + i) := by
  have hIcc : Finset.Icc 1 38 = (Finset.range 38).image (· + 1) := by decide
  rw [hIcc, Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-! ## 1. Finite Bracket Verification for 0 ≤ n < 418 -/

def advanceBracket38 (rhs u : ℕ) : ℕ → ℕ
  | 0 => u
  | fuel + 1 => if P38 u < rhs then advanceBracket38 rhs (u + 2) fuel else u

def findBracket38 (v : ℕ) : ℕ :=
  let rhs := 25 * P38 v
  let u0 := if v < 250 then v + 2 else 2 * ((v * 10883984007) / 20000000000) - 1
  advanceBracket38 rhs u0 40

def check38_v (v : ℕ) : Bool :=
  let rhs := 25 * P38 v
  let u := findBracket38 v
  decide (u ≥ 39 ∧ u % 2 = 1 ∧ P38 (u - 2) < rhs ∧ rhs < P38 u)

def stepBase38 (n : ℕ) : Bool := check38_v (2 * n + 39)

def checkBlock (stepFn : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepFn (start + k) && checkBlock stepFn start k

theorem base38_ok : checkBlock stepBase38 0 418 = true := by
  decide +kernel

private lemma check38_v_sound {v : ℕ} (hc : check38_v v = true) :
    ∀ m : ℕ, P38 (2 * m + 39) ≠ 25 * P38 v := by
  simp only [check38_v, decide_eq_true_eq] at hc
  rcases hc with ⟨hu39, hu_odd, hlo, hhi⟩
  intro m heq
  set u := findBracket38 v
  set x := 2 * m + 39
  by_cases hxu : x < u
  · have hle : x ≤ u - 2 := by omega
    have hpm : P38 x ≤ P38 (u - 2) := P38_mono (by omega) hle
    omega
  · have hge : u ≤ x := by omega
    have hpm : P38 u ≤ P38 x := P38_mono (by omega) hge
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

private lemma base38_excl : ∀ n < 418, ∀ m : ℕ, P38 (2 * m + 39) ≠ 25 * P38 (2 * n + 39) := by
  intro n hn m
  have hcell := checkBlock_sound base38_ok n hn
  simp only [Nat.zero_add, stepBase38] at hcell
  exact check38_v_sound hcell m

/-! ## 2. Exact 19th-Power Sandwich & Continued-Fraction Lattice Exclusion (305 ≤ v < 11855179813690195974495871755706) -/

def checkPair38 (v u : ℤ) : Bool :=
  if v < 305 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1 then true
  else if ¬ (M2_lo * (v * v - 482) < D2 * (u * u - 481) ∧
             D2 * (u * u - 482) < M2_hi * (v * v - 481)) then true
  else decide (P38 u.toNat ≠ 25 * P38 v.toNat)

def checkRangeA (pk qk pk1 qk1 B A_lo_w : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let A := A_lo_w + (k : ℤ)
    checkPair38 (A * qk + B * qk1) (A * pk + B * pk1) && checkRangeA pk qk pk1 qk1 B A_lo_w k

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
  checkRangeB pk qk pk1 qk1 det 44

def checkChain (lo : ℤ) : List (ℤ × ℤ × ℤ × ℤ × ℤ) → ℤ → Bool
  | [], hi => decide (hi ≤ lo)
  | (pk, qk, pk1, qk1, det) :: rest, hi =>
    decide (qk ≤ lo) && checkWindow pk qk pk1 qk1 det && checkChain qk1 rest hi

def cfWindows38 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (197, 181, 9813, 9016, 1),
  (9813, 9016, 49262, 45261, -1),
  (49262, 45261, 59075, 54277, 1),
  (59075, 54277, 285562, 262369, -1),
  (285562, 262369, 630199, 579015, 1),
  (630199, 579015, 915761, 841384, -1),
  (915761, 841384, 7956287, 7310087, 1),
  (7956287, 7310087, 183910362, 168973385, -1),
  (183910362, 168973385, 191866649, 176283472, 1),
  (191866649, 176283472, 951376958, 874107273, -1),
  (951376958, 874107273, 2094620565, 1924498018, 1),
  (2094620565, 1924498018, 3045997523, 2798605291, -1),
  (3045997523, 2798605291, 5140618088, 4723103309, 1),
  (5140618088, 4723103309, 8186615611, 7521708600, -1),
  (8186615611, 7521708600, 13327233699, 12244811909, 1),
  (13327233699, 12244811909, 21513849310, 19766520509, -1),
  (21513849310, 19766520509, 981450452649, 901738234814, 1),
  (981450452649, 901738234814, 13761820186396, 12644101807905, -1),
  (13761820186396, 12644101807905, 14743270639045, 13545840042719, 1),
  (14743270639045, 13545840042719, 57991632103531, 53281621936062, -1),
  (57991632103531, 53281621936062, 72734902742576, 66827461978781, 1),
  (72734902742576, 66827461978781, 930810465014443, 855211165681434, -1),
  (930810465014443, 855211165681434, 14965702342973664, 13750206112881725, 1),
  (14965702342973664, 13750206112881725, 15896512807988107, 14605417278563159, -1),
  (15896512807988107, 14605417278563159, 126241291998890413, 115988127062823838, 1),
  (126241291998890413, 115988127062823838, 142137804806878520, 130593544341386997, -1),
  (142137804806878520, 130593544341386997, 694792511226404493, 638362304428371826, 1),
  (694792511226404493, 638362304428371826, 836930316033283013, 768955848769758823, -1),
  (836930316033283013, 768955848769758823, 43378238628923838156, 39855110591686071799, 1),
  (43378238628923838156, 39855110591686071799, 477997555234195502729, 439175172357316548612, -1),
  (477997555234195502729, 439175172357316548612, 521375793863119340885, 479030282949002620411, 1),
  (521375793863119340885, 479030282949002620411, 3606252318412911548039, 3313356870051332271078, -1),
  (3606252318412911548039, 3313356870051332271078, 11340132749101853985002, 10419100893102999433645, 1),
  (11340132749101853985002, 10419100893102999433645, 117007579809431451398059, 107504365801081326607528, -1),
  (117007579809431451398059, 107504365801081326607528, 128347712558533305383061, 117923466694184326041173, 1),
  (128347712558533305383061, 117923466694184326041173, 1143789280277697894462547, 1050892099354555934936912, -1),
  (1143789280277697894462547, 1050892099354555934936912, 5847294113947022777695796, 5372383963466964000725733, 1),
  (5847294113947022777695796, 5372383963466964000725733, 30380259850012811782941527, 27912811916689375938565577, -1),
  (30380259850012811782941527, 27912811916689375938565577, 36227553963959834560637323, 33285195880156339939291310, 1),
  (36227553963959834560637323, 33285195880156339939291310, 102835367777932480904216173, 94483203677002055817148197, -1),
  (102835367777932480904216173, 94483203677002055817148197, 4252477632859191551633500416, 3907096546637240628442367387, 1),
  (4252477632859191551633500416, 3907096546637240628442367387, 4355313000637124032537716589, 4001579750314242684259515584, -1),
  (4355313000637124032537716589, 4001579750314242684259515584, 43450294638593307844472949717, 39921314299465424786778007643, 1),
  (43450294638593307844472949717, 39921314299465424786778007643, 47805607639230431877010666306, 43922894049779667471037523227, -1),
  (47805607639230431877010666306, 43922894049779667471037523227, 12903158749591579482760342186031, 11855179813690195974495871755706, 1)
]

theorem cf_chain38_ok : checkChain 305 cfWindows38 11855179813690195974495871755706 = true := by
  decide +kernel

private lemma P38Z_lt_pow19 {x : ℤ} (hx : 39 ≤ x) : P38Z x < (x ^ 2 - 481) ^ 19 := by
  set y := x - 39
  have hy0 : 0 ≤ y := by omega
  have heq : (x ^ 2 - 481) ^ 19 - P38Z x =
      1754688 * y ^ 34 + 2326716288 * y ^ 33 + 1483212030976 * y ^ 32 + 605343327793152 * y ^ 31 + 177724397763301376 * y ^ 30 + 39984612857246932992 * y ^ 29 + 7170674348942051770368 * y ^ 28 + 1052782443656717329760256 * y ^ 27 + 128973317171173977689653248 * y ^ 26 + 13370750357481652069675892736 * y ^ 25 + 1185566200878956998190956019712 * y ^ 24 + 90645340964630356474012737994752 * y ^ 23 + 6013530776533501005689677402865664 * y ^ 22 + 347814161745177025222677748512718848 * y ^ 21 + 17601190497815263700362615636996653056 * y ^ 20 + 781292156925932488886937279338907697152 * y ^ 19 + 30470039886447701053355421555763902939136 * y ^ 18 + 1044913125843759635704749246058131747766272 * y ^ 17 + 31511040755924917601106984552993327157346304 * y ^ 16 + 835071468291594161884014483579612803931045888 * y ^ 15 + 19419360244925077412771311903867050734479474688 * y ^ 14 + 395383240726640459275676273069328971883438145536 * y ^ 13 + 7026032099417863684080893888659588108547944087552 * y ^ 12 + 108519467109833226218129045807698444374479569158144 * y ^ 11 + 1449067650370799186013877864615001869760646365577216 * y ^ 10 + 16614800565113917684421772951428915437674212225974272 * y ^ 9 + 162166710798154499227905633310209860855159917645922304 * y ^ 8 + 1332470657896021679721642546586894675946574947693887488 * y ^ 7 + 9084156581121802753598306218188199129554890379849891840 * y ^ 6 + 50398574079283064066706494081937914983717806202788249600 * y ^ 5 + 221491853430529744889463632594588433416359242671063040000 * y ^ 4 + 741183719643129268151207936608067693509789958767902720000 * y ^ 3 + 1772877299449602275300322857634036983596507473746329600000 * y ^ 2 + 2698342915378247993784834157434425444173586915917824000000 * y + 1963081813620080763023739134097175478280039641907200000000 := by
    have hx_eq : x = 39 + y := by omega
    rw [hx_eq]
    dsimp only [P38Z]
    ring
  have hpos : 0 < (x ^ 2 - 481) ^ 19 - P38Z x := by
    rw [heq]
    positivity
  omega

private lemma pow19_lt_P38Z {x : ℤ} (hx : 305 ≤ x) : (x ^ 2 - 482) ^ 19 < P38Z x := by
  set y := x - 305
  have hy0 : 0 ≤ y := by omega
  have heq : P38Z x - (x ^ 2 - 482) ^ 19 =
      19 * y ^ 36 + 208620 * y ^ 35 + 1111589889 * y ^ 34 + 3829126533930 * y ^ 33 + 9584971474621865 * y ^ 32 + 18579630109288738400 * y ^ 31 + 29022092281398149405820 * y ^ 30 + 37534455595917620841853000 * y ^ 29 + 40981816936620973688780557852 * y ^ 28 + 38327289292251889626354054756080 * y ^ 27 + 31044877879521125623608276901375572 * y ^ 26 + 21966873009785525870092909468213257960 * y ^ 25 + 13669751979469436869017066376579892478324 * y ^ 24 + 7520511518803305790016913482798878783531680 * y ^ 23 + 3672755849598462840837226168842852153053951778 * y ^ 22 + 1597075090229210454236720247268348640665843366380 * y ^ 21 + 619730401804615876247414938954320808950053733377106 * y ^ 20 + 214903629289341962181047805643762597802048307951216600 * y ^ 19 + 66643081844812170878771352865626418412544543857641399982 * y ^ 18 + 18481732046151659789219358896297130678994635501972277491180 * y ^ 17 + 4580485131543830377382441017357566497625485771860372950536670 * y ^ 16 + 1013104198906461414372095848468311778092779478099935413344381600 * y ^ 15 + 199538657058217858426719039011539447541295051889073147799884924044 * y ^ 14 + 34890874585257154130609336036085862706609489170307039074117496667880 * y ^ 13 + 5394578149364922461865130725074577649820931984323274505969152919004076 * y ^ 12 + 733662924103695036932004412746312353751378792807788103564775641726994160 * y ^ 11 + 87181577481329766813177797042843674137821280586436438477522979643355182052 * y ^ 10 + 8974790063910730393863266817888932874678959847583818262162652803467229078600 * y ^ 9 + 791590678234617472048385565880671001351832941335308452015622052842091500793732 * y ^ 8 + 58962126837447217718428323556057408040747155914565944506781039548812420155946080 * y ^ 7 + 3637545690976314339720844410236605291726604720186460111986917915365381316518793431 * y ^ 6 + 180909326422802261694605603306096519348625470965208233965701901109088226773163890730 * y ^ 5 + 6970479476246966927912921957392761165060913944495012497245398266857009150146773534847 * y ^ 4 + 195265305225225005082232941449938653335659381633026454800999896969183783197799233058340 * y ^ 3 + 3538641633046877617212936969002567828083718237517058302406666117392181748763981080057369 * y ^ 2 + 31155320309971628367724115090096793954069364315448052034981161865216433430904652107388090 * y + 479127789771324811373025427569282547706645220180036674634418093439527949963083788446593 := by
    have hx_eq : x = 305 + y := by omega
    rw [hx_eq]
    dsimp only [P38Z]
    ring
  have hpos : 0 < P38Z x - (x ^ 2 - 482) ^ 19 := by
    rw [heq]
    positivity
  omega

private lemma quad_and_lin_bounds {u v : ℤ} (hv : 305 ≤ v) (hvu : v < u)
    (hPeq : P38Z u = 25 * P38Z v) :
    M2_lo * (v * v - 482) < D2 * (u * u - 481) ∧
    D2 * (u * u - 482) < M2_hi * (v * v - 481) ∧
    A_lo * v ^ 2 - 43 * D1 < D1 * u * v ∧
    D1 * u < A_hi * v := by
  have hu_lo_bnd : 305 ≤ u := by omega
  have hM2_lo_pow : M2_lo ^ 19 < 25 * D2 ^ 19 := by dsimp [M2_lo, D2]; norm_num
  have hM2_hi_pow : 25 * D2 ^ 19 < M2_hi ^ 19 := by dsimp [M2_hi, D2]; norm_num
  have hv_lo_pos : 0 < v ^ 2 - 482 := by nlinarith
  have hv_hi_pos : 0 < v ^ 2 - 481 := by nlinarith
  have hu_lo_pos : 0 < u ^ 2 - 482 := by nlinarith
  have hu_hi_pos : 0 < u ^ 2 - 481 := by nlinarith
  have hD2_pos : 0 < D2 := by dsimp [D2]; norm_num
  have hM2_lo_pos : 0 < M2_lo := by dsimp [M2_lo]; norm_num
  have hM2_hi_pos : 0 < M2_hi := by dsimp [M2_hi]; norm_num
  have hquad_lo : M2_lo * (v ^ 2 - 482) < D2 * (u ^ 2 - 481) := by
    have hpow : (M2_lo * (v ^ 2 - 482)) ^ 19 < (D2 * (u ^ 2 - 481)) ^ 19 := by
      rw [mul_pow, mul_pow]
      have h1 : (v ^ 2 - 482) ^ 19 < P38Z v := pow19_lt_P38Z hv
      have h2 : P38Z u < (u ^ 2 - 481) ^ 19 := P38Z_lt_pow19 (by omega)
      have h3 : 25 * (v ^ 2 - 482) ^ 19 < (u ^ 2 - 481) ^ 19 := by linarith only [h1, h2, hPeq]
      have hD2_r_pos : 0 < D2 ^ 19 := pow_pos hD2_pos 19
      have hv_r_pos : 0 < (v ^ 2 - 482) ^ 19 := pow_pos hv_lo_pos 19
      calc M2_lo ^ 19 * (v ^ 2 - 482) ^ 19
          < (25 * D2 ^ 19) * (v ^ 2 - 482) ^ 19 := mul_lt_mul_of_pos_right hM2_lo_pow hv_r_pos
        _ = D2 ^ 19 * (25 * (v ^ 2 - 482) ^ 19) := by ring
        _ < D2 ^ 19 * (u ^ 2 - 481) ^ 19 := mul_lt_mul_of_pos_left h3 hD2_r_pos
    exact lt_of_pow_lt_pow_left₀ 19 (mul_nonneg (le_of_lt hD2_pos) (le_of_lt hu_hi_pos)) hpow
  have hquad_hi : D2 * (u ^ 2 - 482) < M2_hi * (v ^ 2 - 481) := by
    have hpow : (D2 * (u ^ 2 - 482)) ^ 19 < (M2_hi * (v ^ 2 - 481)) ^ 19 := by
      rw [mul_pow, mul_pow]
      have h1 : (u ^ 2 - 482) ^ 19 < P38Z u := pow19_lt_P38Z hu_lo_bnd
      have h2 : P38Z v < (v ^ 2 - 481) ^ 19 := P38Z_lt_pow19 (by omega)
      have h3 : (u ^ 2 - 482) ^ 19 < 25 * (v ^ 2 - 481) ^ 19 := by linarith only [h1, h2, hPeq]
      have hD2_r_pos : 0 < D2 ^ 19 := pow_pos hD2_pos 19
      have hv_r_pos : 0 < (v ^ 2 - 481) ^ 19 := pow_pos hv_hi_pos 19
      calc D2 ^ 19 * (u ^ 2 - 482) ^ 19
          < D2 ^ 19 * (25 * (v ^ 2 - 481) ^ 19) := mul_lt_mul_of_pos_left h3 hD2_r_pos
        _ = (25 * D2 ^ 19) * (v ^ 2 - 481) ^ 19 := by ring
        _ < M2_hi ^ 19 * (v ^ 2 - 481) ^ 19 := mul_lt_mul_of_pos_right hM2_hi_pow hv_r_pos
    exact lt_of_pow_lt_pow_left₀ 19 (mul_nonneg (le_of_lt hM2_hi_pos) (le_of_lt hv_hi_pos)) hpow
  have hlin_hi : D1 * u < A_hi * v := by
    have hc_cmp : 482 * D2 < 481 * M2_hi := by dsimp [D2, M2_hi]; norm_num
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
  have hlin_lo : A_lo * v ^ 2 - 43 * D1 < D1 * u * v := by
    have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
    have hA_lo_pos : 0 < A_lo := by dsimp [A_lo]; norm_num
    have hc4 : 0 < D1 ^ 2 * M2_lo - D2 * A_lo ^ 2 := by dsimp [D1, M2_lo, D2, A_lo]; norm_num
    have hc2 : 0 < (D1 ^ 2 * (481 * D2 - 482 * M2_lo) + 86 * D1 * D2 * A_lo) * 305 ^ 2 - 1849 * D1 ^ 2 * D2 := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hc2_pos : 0 < D1 ^ 2 * (481 * D2 - 482 * M2_lo) + 86 * D1 * D2 * A_lo := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hv_sq_ge : 305 ^ 2 ≤ v ^ 2 := by nlinarith only [hv]
    have hv_sq_pos : 0 < v ^ 2 := by positivity
    have hpoly_pos : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
        (D1 ^ 2 * (481 * D2 - 482 * M2_lo) + 86 * D1 * D2 * A_lo) * v ^ 2 - 1849 * D1 ^ 2 * D2 := by
      have hv4_pos : 0 < v ^ 4 := by positivity
      have h1 : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 := mul_pos hc4 hv4_pos
      have h2 : (D1 ^ 2 * (481 * D2 - 482 * M2_lo) + 86 * D1 * D2 * A_lo) * 305 ^ 2 ≤
          (D1 ^ 2 * (481 * D2 - 482 * M2_lo) + 86 * D1 * D2 * A_lo) * v ^ 2 :=
        mul_le_mul_of_nonneg_left hv_sq_ge (le_of_lt hc2_pos)
      linarith only [h1, h2, hc2]
    have hsq_le : D2 * (A_lo * v ^ 2 - 43 * D1) ^ 2 <
        D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 482) + 481 * D2) := by
      have hid : D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 482) + 481 * D2) -
          D2 * (A_lo * v ^ 2 - 43 * D1) ^ 2 =
          (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
          (D1 ^ 2 * (481 * D2 - 482 * M2_lo) + 86 * D1 * D2 * A_lo) * v ^ 2 - 1849 * D1 ^ 2 * D2 := by
        ring
      linarith only [hid, hpoly_pos]
    have hmul_u2 : M2_lo * (v ^ 2 - 482) + 481 * D2 < D2 * u ^ 2 := by linarith only [hquad_lo]
    have hD1v_sq_pos : 0 < D1 ^ 2 * v ^ 2 := mul_pos (pow_pos hD1_pos 2) hv_sq_pos
    have hsq_lt : D2 * (A_lo * v ^ 2 - 43 * D1) ^ 2 < D2 * (D1 * u * v) ^ 2 := by
      calc D2 * (A_lo * v ^ 2 - 43 * D1) ^ 2
          < D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 482) + 481 * D2) := hsq_le
        _ < D1 ^ 2 * v ^ 2 * (D2 * u ^ 2) := mul_lt_mul_of_pos_left hmul_u2 hD1v_sq_pos
        _ = D2 * (D1 * u * v) ^ 2 := by ring
    have hsq' : (A_lo * v ^ 2 - 43 * D1) ^ 2 < (D1 * u * v) ^ 2 :=
      lt_of_mul_lt_mul_left hsq_lt (le_of_lt hD2_pos)
    have hrhs_pos : 0 < D1 * u * v := mul_pos (mul_pos hD1_pos (by omega)) (by omega)
    nlinarith only [hsq', hrhs_pos]
  refine ⟨?_, ?_, hlin_lo, hlin_hi⟩
  · simpa [sq] using hquad_lo
  · simpa [sq] using hquad_hi

private lemma checkRangeA_sound {pk qk pk1 qk1 B A_lo_w : ℤ} {k : ℕ}
    (h : checkRangeA pk qk pk1 qk1 B A_lo_w k = true) :
    ∀ t < k, checkPair38 ((A_lo_w + (t : ℤ)) * qk + B * qk1) ((A_lo_w + (t : ℤ)) * pk + B * pk1) = true := by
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
    (hv_ge : (305 : ℤ) ≤ ((2 * n + 39 : ℕ) : ℤ))
    (hv_lo : qk ≤ ((2 * n + 39 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 39 : ℕ) : ℤ) ≤ qk1)
    (hmn : n < m)
    (hmid : P38 (2 * m + 39) = 25 * P38 (2 * n + 39)) : False := by
  simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hqk_pos, hqk_lt, hdet_pm, hdet_eq, herr_lo, herr_hi⟩, hRB⟩
  set u : ℤ := ((2 * m + 39 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 39 : ℕ) : ℤ)
  have hPeq : P38Z u = 25 * P38Z v := by
    have hzm : (P38 (2 * m + 39) : ℤ) = P38Z u := P38_cast (by omega)
    have hzn : (P38 (2 * n + 39) : ℤ) = P38Z v := P38_cast (by omega)
    have hmidz : (P38 (2 * m + 39) : ℤ) = 25 * (P38 (2 * n + 39) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  obtain ⟨hquad_lo, hquad_hi, hlin_lo, hlin_hi⟩ :=
    quad_and_lin_bounds (by omega) (by omega) hPeq
  set b : ℤ := qk * u - pk * v
  have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
  have hv_pos : 0 < v := by omega
  have hb_lo : -43 ≤ b := by
    have hmul : qk * (A_lo * v ^ 2 - 43 * D1) < qk * (D1 * u * v) :=
      mul_lt_mul_of_pos_left hlin_lo hqk_pos
    have h1 : (qk * A_lo - D1 * pk) * v ^ 2 - 43 * D1 * qk < (D1 * v) * b := by
      have hrhs : (D1 * v) * b = qk * (D1 * u * v) - D1 * pk * v ^ 2 := by dsimp [b]; ring
      have hlhs : (qk * A_lo - D1 * pk) * v ^ 2 - 43 * D1 * qk =
          qk * (A_lo * v ^ 2 - 43 * D1) - D1 * pk * v ^ 2 := by ring
      linarith only [hmul, hrhs, hlhs]
    have h2 : -(D1 * v) < (qk * A_lo - D1 * pk) * v ^ 2 := by
      by_cases hneg : qk * A_lo - D1 * pk < 0
      · have hle : (qk * A_lo - D1 * pk) * qk1 ≤ (qk * A_lo - D1 * pk) * v := by
          nlinarith only [hneg, hv_hi]
        have hlt : -D1 < (qk * A_lo - D1 * pk) * v := lt_of_lt_of_le herr_lo hle
        nlinarith only [hlt, hv_pos]
      · have hnn : 0 ≤ (qk * A_lo - D1 * pk) * v ^ 2 := by nlinarith only [hneg, hv_pos]
        nlinarith only [hnn, hD1_pos, hv_pos]
    have h3 : -43 * (D1 * v) ≤ -43 * D1 * qk := by nlinarith only [hv_lo, hD1_pos]
    have h4 : (D1 * v) * (-44) < (D1 * v) * b := by linarith only [h1, h2, h3]
    have h5 : -44 < b := lt_of_mul_lt_mul_left h4 (mul_nonneg (le_of_lt hD1_pos) (le_of_lt hv_pos))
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
  have hj_lt : j < 44 := by omega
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
  dsimp only [checkPair38] at hpair
  have hcond1 : ¬ (v < 305 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1) := by omega
  have hcond2 : ¬ ¬ (M2_lo * (v * v - 482) < D2 * (u * u - 481) ∧
      D2 * (u * u - 482) < M2_hi * (v * v - 481)) := not_not.mpr ⟨hquad_lo, hquad_hi⟩
  simp only [hcond1, hcond2, ↓reduceIte, decide_eq_true_eq] at hpair
  have hu_toNat : u.toNat = 2 * m + 39 := by dsimp [u]; omega
  have hv_toNat : v.toNat = 2 * n + 39 := by dsimp [v]; omega
  rw [hu_toNat, hv_toNat] at hpair
  exact hpair hmid

private lemma checkChain_sound {lo hi : ℤ} {ws : List (ℤ × ℤ × ℤ × ℤ × ℤ)} {m n : ℕ}
    (hc : checkChain lo ws hi = true)
    (hv_ge : (305 : ℤ) ≤ ((2 * n + 39 : ℕ) : ℤ))
    (hv_lo : lo ≤ ((2 * n + 39 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 39 : ℕ) : ℤ) < hi)
    (hmn : n < m)
    (hmid : P38 (2 * m + 39) = 25 * P38 (2 * n + 39)) : False := by
  induction ws generalizing lo with
  | nil =>
    simp only [checkChain, decide_eq_true_eq] at hc
    omega
  | cons w rest ih =>
    rcases w with ⟨pk, qk, pk1, qk1, det⟩
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hle : ((2 * n + 39 : ℕ) : ℤ) ≤ qk1
    · exact checkWindow_sound hc.1.2 hv_ge (le_trans hc.1.1 hv_lo) hle hmn hmid
    · exact ih hc.2 (by omega)

/-! ## 3. Exact Square Completion, Modular Divisibility, and Level-1 Asymptotic Bound -/

private lemma P38Z_eq (x : ℤ) : 4294967296 * P38Z x = Q38Z x ^ 2 + R38Z x := by
  dsimp only [P38Z, Q38Z, R38Z]
  ring

private lemma Q38Z_shift39 (y : ℤ) :
    Q38Z (39 + y) = 65536 * y ^ 19 + 48562176 * y ^ 18 + 16745857024 * y ^ 17 + 3568470097920 * y ^ 16 + 526262775341056 * y ^ 15 + 57000511800041472 * y ^ 14 + 4695944701760532480 * y ^ 13 + 300671319948164665344 * y ^ 12 + 15157112906408834090496 * y ^ 11 + 605691327448790875049472 * y ^ 10 + 19221638659158946484907264 * y ^ 9 + 483124721730768762913951488 * y ^ 8 + 9546877413221754292198590912 * y ^ 7 + 146442669689540104747706953152 * y ^ 6 + 1709830429974144748568776249824 * y ^ 5 + 14754639930630691981546732297248 * y ^ 4 + 89960382888660341808376219119942 * y ^ 3 + 360243358542589908569505733495422 * y ^ 2 + 828494442418007549846215109211409 * y + 791381431763102971078618868161923 := by
  dsimp only [Q38Z]
  ring

private lemma negR38Z_shift39 (y : ℤ) :
    -R38Z (39 + y) = 3726529077771961985593124338937724928 * y ^ 18 + 2616023412595917313886373285934282899456 * y ^ 17 + 855116978686444152827626387385337245696000 * y ^ 16 + 172832902009713770110252444104969092347723776 * y ^ 15 + 24188563554029062395003631056229740136754247680 * y ^ 14 + 2487462037279862420460050494895790697300028092416 * y ^ 13 + 194637802975632895877905826764572275720432112726016 * y ^ 12 + 11838518271652477591888302849740585430080388685627392 * y ^ 11 + 566854193057119569664662399462393636299722238221179648 * y ^ 10 + 21503633789878693408491341831317308217744712793766371840 * y ^ 9 + 647022954935962410528042093958104252962375339446140877056 * y ^ 8 + 15383999571522356644856652389823323015867365074923303553024 * y ^ 7 + 286452766227771585579383428595340342679629404559504674291940 * y ^ 6 + 4113212962390231594572656118619138668594592294769526123200616 * y ^ 5 + 44456294922811398344888338439890617701924552868631149709010448 * y ^ 4 + 348197273950664027921290880176136949011155082953867184937196128 * y ^ 3 + 1856407127921929957799658837041317802510740939186768452767798293 * y ^ 2 + 5995971431189206230205993207375040323332340809725978271605959014 * y + 8808450912661563943929738961337324766398320512502896883747057929 := by
  dsimp only [R38Z]
  ring

private lemma Q38Z_pos {v : ℤ} (hv : 39 ≤ v) : 0 < Q38Z v := by
  set y := v - 39
  have hy0 : 0 ≤ y := by omega
  have hsh := Q38Z_shift39 y
  rw [show 39 + y = v by omega] at hsh
  rw [hsh]
  positivity

private lemma R38Z_lt_of_lt {v u : ℤ} (hv : 39 ≤ v) (hvu : v < u) : R38Z u < R38Z v := by
  set xlo := v - 39
  set xhi := u - 39
  have hx0 : 0 ≤ xlo := by omega
  have hlt : xlo < xhi := by omega
  have h1 := negR38Z_shift39 xlo
  have h2 := negR38Z_shift39 xhi
  rw [show 39 + xlo = v by omega] at h1
  rw [show 39 + xhi = u by omega] at h2
  have hneg : -R38Z v < -R38Z u := by
    rw [h1, h2]
    have hpow18 : xlo ^ 18 ≤ xhi ^ 18 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 18
    have hm18 : (3726529077771961985593124338937724928 : ℤ) * xlo ^ 18 ≤ (3726529077771961985593124338937724928 : ℤ) * xhi ^ 18 := by linarith only [hpow18]
    have hpow17 : xlo ^ 17 ≤ xhi ^ 17 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 17
    have hm17 : (2616023412595917313886373285934282899456 : ℤ) * xlo ^ 17 ≤ (2616023412595917313886373285934282899456 : ℤ) * xhi ^ 17 := by linarith only [hpow17]
    have hpow16 : xlo ^ 16 ≤ xhi ^ 16 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 16
    have hm16 : (855116978686444152827626387385337245696000 : ℤ) * xlo ^ 16 ≤ (855116978686444152827626387385337245696000 : ℤ) * xhi ^ 16 := by linarith only [hpow16]
    have hpow15 : xlo ^ 15 ≤ xhi ^ 15 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 15
    have hm15 : (172832902009713770110252444104969092347723776 : ℤ) * xlo ^ 15 ≤ (172832902009713770110252444104969092347723776 : ℤ) * xhi ^ 15 := by linarith only [hpow15]
    have hpow14 : xlo ^ 14 ≤ xhi ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 14
    have hm14 : (24188563554029062395003631056229740136754247680 : ℤ) * xlo ^ 14 ≤ (24188563554029062395003631056229740136754247680 : ℤ) * xhi ^ 14 := by linarith only [hpow14]
    have hpow13 : xlo ^ 13 ≤ xhi ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 13
    have hm13 : (2487462037279862420460050494895790697300028092416 : ℤ) * xlo ^ 13 ≤ (2487462037279862420460050494895790697300028092416 : ℤ) * xhi ^ 13 := by linarith only [hpow13]
    have hpow12 : xlo ^ 12 ≤ xhi ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 12
    have hm12 : (194637802975632895877905826764572275720432112726016 : ℤ) * xlo ^ 12 ≤ (194637802975632895877905826764572275720432112726016 : ℤ) * xhi ^ 12 := by linarith only [hpow12]
    have hpow11 : xlo ^ 11 ≤ xhi ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 11
    have hm11 : (11838518271652477591888302849740585430080388685627392 : ℤ) * xlo ^ 11 ≤ (11838518271652477591888302849740585430080388685627392 : ℤ) * xhi ^ 11 := by linarith only [hpow11]
    have hpow10 : xlo ^ 10 ≤ xhi ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 10
    have hm10 : (566854193057119569664662399462393636299722238221179648 : ℤ) * xlo ^ 10 ≤ (566854193057119569664662399462393636299722238221179648 : ℤ) * xhi ^ 10 := by linarith only [hpow10]
    have hpow9 : xlo ^ 9 ≤ xhi ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 9
    have hm9 : (21503633789878693408491341831317308217744712793766371840 : ℤ) * xlo ^ 9 ≤ (21503633789878693408491341831317308217744712793766371840 : ℤ) * xhi ^ 9 := by linarith only [hpow9]
    have hpow8 : xlo ^ 8 ≤ xhi ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 8
    have hm8 : (647022954935962410528042093958104252962375339446140877056 : ℤ) * xlo ^ 8 ≤ (647022954935962410528042093958104252962375339446140877056 : ℤ) * xhi ^ 8 := by linarith only [hpow8]
    have hpow7 : xlo ^ 7 ≤ xhi ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 7
    have hm7 : (15383999571522356644856652389823323015867365074923303553024 : ℤ) * xlo ^ 7 ≤ (15383999571522356644856652389823323015867365074923303553024 : ℤ) * xhi ^ 7 := by linarith only [hpow7]
    have hpow6 : xlo ^ 6 ≤ xhi ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 6
    have hm6 : (286452766227771585579383428595340342679629404559504674291940 : ℤ) * xlo ^ 6 ≤ (286452766227771585579383428595340342679629404559504674291940 : ℤ) * xhi ^ 6 := by linarith only [hpow6]
    have hpow5 : xlo ^ 5 ≤ xhi ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 5
    have hm5 : (4113212962390231594572656118619138668594592294769526123200616 : ℤ) * xlo ^ 5 ≤ (4113212962390231594572656118619138668594592294769526123200616 : ℤ) * xhi ^ 5 := by linarith only [hpow5]
    have hpow4 : xlo ^ 4 ≤ xhi ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 4
    have hm4 : (44456294922811398344888338439890617701924552868631149709010448 : ℤ) * xlo ^ 4 ≤ (44456294922811398344888338439890617701924552868631149709010448 : ℤ) * xhi ^ 4 := by linarith only [hpow4]
    have hpow3 : xlo ^ 3 ≤ xhi ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 3
    have hm3 : (348197273950664027921290880176136949011155082953867184937196128 : ℤ) * xlo ^ 3 ≤ (348197273950664027921290880176136949011155082953867184937196128 : ℤ) * xhi ^ 3 := by linarith only [hpow3]
    have hpow2 : xlo ^ 2 ≤ xhi ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 2
    have hm2 : (1856407127921929957799658837041317802510740939186768452767798293 : ℤ) * xlo ^ 2 ≤ (1856407127921929957799658837041317802510740939186768452767798293 : ℤ) * xhi ^ 2 := by linarith only [hpow2]
    have hlt1 : (5995971431189206230205993207375040323332340809725978271605959014 : ℤ) * xlo < (5995971431189206230205993207375040323332340809725978271605959014 : ℤ) * xhi := by linarith only [hlt]
    linarith only [hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]
  omega

private lemma negR38_s5_strictMono {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    negR38_s5 a < negR38_s5 b := by
  have hx0 : 0 ≤ a := ha
  dsimp only [negR38_s5]
  have hpow18 : a ^ 18 ≤ b ^ 18 := pow_le_pow_left₀ hx0 (le_of_lt hab) 18
  have hm18 : (3726529077771961985593124338937724928 : ℤ) * a ^ 18 ≤ (3726529077771961985593124338937724928 : ℤ) * b ^ 18 := by linarith only [hpow18]
  have hpow17 : a ^ 17 ≤ b ^ 17 := pow_le_pow_left₀ hx0 (le_of_lt hab) 17
  have hm17 : (20928187300767338511090986287474263195648 : ℤ) * a ^ 17 ≤ (20928187300767338511090986287474263195648 : ℤ) * b ^ 17 := by linarith only [hpow17]
  have hpow16 : a ^ 16 ≤ b ^ 16 := pow_le_pow_left₀ hx0 (le_of_lt hab) 16
  have hm16 : (54727486635932425780968088792661583724544000 : ℤ) * a ^ 16 ≤ (54727486635932425780968088792661583724544000 : ℤ) * b ^ 16 := by linarith only [hpow16]
  have hpow15 : a ^ 15 ≤ b ^ 15 := pow_le_pow_left₀ hx0 (le_of_lt hab) 15
  have hm15 : (88490445828973450296449251381744175282034573312 : ℤ) * a ^ 15 ≤ (88490445828973450296449251381744175282034573312 : ℤ) * b ^ 15 := by linarith only [hpow15]
  have hpow14 : a ^ 14 ≤ b ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hab) 14
  have hm14 : (99076356317303039569934872806317015600145398497280 : ℤ) * a ^ 14 ≤ (99076356317303039569934872806317015600145398497280 : ℤ) * b ^ 14 := by linarith only [hpow14]
  have hpow13 : a ^ 13 ≤ b ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hab) 13
  have hm13 : (81509156037586531793634934616745269569127320532287488 : ℤ) * a ^ 13 ≤ (81509156037586531793634934616745269569127320532287488 : ℤ) * b ^ 13 := by linarith only [hpow13]
  have hpow12 : a ^ 12 ≤ b ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hab) 12
  have hm12 : (51023132223244309857017745051372034646456955758448738304 : ℤ) * a ^ 12 ≤ (51023132223244309857017745051372034646456955758448738304 : ℤ) * b ^ 12 := by linarith only [hpow12]
  have hpow11 : a ^ 11 ≤ b ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hab) 11
  have hm11 : (24827172270432536686783738097939168215863947292840856387584 : ℤ) * a ^ 11 ≤ (24827172270432536686783738097939168215863947292840856387584 : ℤ) * b ^ 11 := by linarith only [hpow11]
  have hpow10 : a ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hab) 10
  have hm10 : (9510235237424995358091088642858861913225880730640186729299968 : ℤ) * a ^ 10 ≤ (9510235237424995358091088642858861913225880730640186729299968 : ℤ) * b ^ 10 := by linarith only [hpow10]
  have hpow9 : a ^ 9 ≤ b ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hab) 9
  have hm9 : (2886168871021547624896283808270768356061424635191854991167979520 : ℤ) * a ^ 9 ≤ (2886168871021547624896283808270768356061424635191854991167979520 : ℤ) * b ^ 9 := by linarith only [hpow9]
  have hpow8 : a ^ 8 ≤ b ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hab) 8
  have hm8 : (694735607802810081875816721115354240157978300349518455091069190144 : ℤ) * a ^ 8 ≤ (694735607802810081875816721115354240157978300349518455091069190144 : ℤ) * b ^ 8 := by linarith only [hpow8]
  have hpow7 : a ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hab) 7
  have hm7 : (132147550082733069445015217244662831142388844140976356937037363806208 : ℤ) * a ^ 7 ≤ (132147550082733069445015217244662831142388844140976356937037363806208 : ℤ) * b ^ 7 := by linarith only [hpow7]
  have hpow6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hab) 6
  have hm6 : (19684884204752195952344272602581407836775060767728413792688228102307840 : ℤ) * a ^ 6 ≤ (19684884204752195952344272602581407836775060767728413792688228102307840 : ℤ) * b ^ 6 := by linarith only [hpow6]
  have hpow5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hab) 5
  have hm5 : (2261262739833513304135102608041407649446752792126554439240232008582955008 : ℤ) * a ^ 5 ≤ (2261262739833513304135102608041407649446752792126554439240232008582955008 : ℤ) * b ^ 5 := by linarith only [hpow5]
  have hpow4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hab) 4
  have hm4 : (195520852781881139473739716988016501603332741970118422821969705658684014592 : ℤ) * a ^ 4 ≤ (195520852781881139473739716988016501603332741970118422821969705658684014592 : ℤ) * b ^ 4 := by linarith only [hpow4]
  have hpow3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hab) 3
  have hm3 : (12251102446997133044986471976628739404760110042898650202381034976852622442496 : ℤ) * a ^ 3 ≤ (12251102446997133044986471976628739404760110042898650202381034976852622442496 : ℤ) * b ^ 3 := by linarith only [hpow3]
  have hpow2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hab) 2
  have hm2 : (522532153097321028645827040054467189966518289860886222639085279665168431710208 : ℤ) * a ^ 2 ≤ (522532153097321028645827040054467189966518289860886222639085279665168431710208 : ℤ) * b ^ 2 := by linarith only [hpow2]
  have hlt1 : (13501727351613924388075831646682582454314556203676066328427468876072304584425472 : ℤ) * a < (13501727351613924388075831646682582454314556203676066328427468876072304584425472 : ℤ) * b := by linarith only [hab]
  linarith only [hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]

private lemma negR38_s5_eval (u : ℤ) : -8 ^ 18 * R38Z u = negR38_s5 (8 * u - 312) := by
  dsimp only [R38Z, negR38_s5]
  ring

private lemma Q38Z_odd (a : ℤ) : ∃ m : ℤ, Q38Z (2 * a + 1) = 2 * m + 1 := by
  refine ⟨17179869184 * a ^ 19 + 163208757248 * a ^ 18 - 18891413651456 * a ^ 17 - 164738839347200 * a ^ 16 + 8424879401467904 * a ^ 15 + 66498019591192576 * a ^ 14 - 1972734861655408640 * a ^ 13 - 13841396192417677312 * a ^ 12 + 262529915497387393024 * a ^ 11 + 1598420358867580092416 * a ^ 10 - 20107838295144538505216 * a ^ 9 - 102706633879232046137344 * a ^ 8 + 856175107074605642313728 * a ^ 7 + 3487410709919384470521856 * a ^ 6 - 18817760453284033417847296 * a ^ 5 - 56010802324463765208803584 * a ^ 4 + 106903550824475356952737048 * a ^ 3 + 218180773397820164277353636 * a ^ 2 - 21926172270745719767627788751 * a - 11001403206167427506352686382, ?_⟩
  dsimp only [Q38Z]
  ring

private lemma Q38Z_modEq {m x y : ℤ} (h : x ≡ y [ZMOD m]) : Q38Z x ≡ Q38Z y [ZMOD m] := by
  dsimp only [Q38Z]
  have ht0 : (65536 : ℤ) * x ^ 19 ≡ (65536 : ℤ) * y ^ 19 [ZMOD m] := (h.pow 19).mul_left 65536
  have ht1 : (299466752 : ℤ) * x ^ 17 ≡ (299466752 : ℤ) * y ^ 17 [ZMOD m] := (h.pow 17).mul_left 299466752
  have ht2 : (554687291392 : ℤ) * x ^ 15 ≡ (554687291392 : ℤ) * y ^ 15 [ZMOD m] := (h.pow 15).mul_left 554687291392
  have ht3 : (539155934932992 : ℤ) * x ^ 13 ≡ (539155934932992 : ℤ) * y ^ 13 [ZMOD m] := (h.pow 13).mul_left 539155934932992
  have ht4 : (297677586622121472 : ℤ) * x ^ 11 ≡ (297677586622121472 : ℤ) * y ^ 11 [ZMOD m] := (h.pow 11).mul_left 297677586622121472
  have ht5 : (94535783047058705664 : ℤ) * x ^ 9 ≡ (94535783047058705664 : ℤ) * y ^ 9 [ZMOD m] := (h.pow 9).mul_left 94535783047058705664
  have ht6 : (16683712262141878550976 : ℤ) * x ^ 7 ≡ (16683712262141878550976 : ℤ) * y ^ 7 [ZMOD m] := (h.pow 7).mul_left 16683712262141878550976
  have ht7 : (1514693311986506900473056 : ℤ) * x ^ 5 ≡ (1514693311986506900473056 : ℤ) * y ^ 5 [ZMOD m] := (h.pow 5).mul_left 1514693311986506900473056
  have ht8 : (41296782939729521022002886 : ℤ) * x ^ 3 ≡ (41296782939729521022002886 : ℤ) * y ^ 3 [ZMOD m] := (h.pow 3).mul_left 41296782939729521022002886
  have ht9 : (22042605091436216106721826561 : ℤ) * x ≡ (22042605091436216106721826561 : ℤ) * y [ZMOD m] := h.mul_left 22042605091436216106721826561
  have ha1 := ht0.sub ht1
  have ha2 := ha1.add ht2
  have ha3 := ha2.sub ht3
  have ha4 := ha3.add ht4
  have ha5 := ha4.sub ht5
  have ha6 := ha5.add ht6
  have ha7 := ha6.sub ht7
  have ha8 := ha7.add ht8
  have ha9 := ha8.sub ht9
  exact ha9

private lemma Q38Z_19_dvd (x : ℤ) : (19 : ℤ) ∣ Q38Z x := by
  have hcheck : ∀ r : Fin 19, Q38Z (r : ℤ) % 19 = 0 := by decide +kernel
  have hmod : Q38Z x ≡ Q38Z (x % 19) [ZMOD 19] :=
    Q38Z_modEq (Int.mod_modEq x 19).symm
  have hr0 : 0 ≤ x % 19 := Int.emod_nonneg x (by norm_num)
  have hrlt : x % 19 < 19 := Int.emod_lt_of_pos x (by norm_num)
  have hval := hcheck ⟨(x % 19).toNat, by omega⟩
  have hcast : ((⟨(x % 19).toNat, by omega⟩ : Fin 19) : ℤ) = x % 19 := by
    simp only; omega
  rw [hcast] at hval
  rw [Int.ModEq] at hmod
  exact Int.dvd_of_emod_eq_zero (by omega)

private lemma Q38Z_diff_38_dvd (a b : ℤ) :
    (38 : ℤ) ∣ 5 * Q38Z (2 * b + 1) - Q38Z (2 * a + 1) := by
  obtain ⟨ka, hka⟩ := Q38Z_odd a
  obtain ⟨kb, hkb⟩ := Q38Z_odd b
  obtain ⟨qa, hqa⟩ := Q38Z_19_dvd (2 * a + 1)
  obtain ⟨qb, hqb⟩ := Q38Z_19_dvd (2 * b + 1)
  set Z := 5 * Q38Z (2 * b + 1) - Q38Z (2 * a + 1)
  have h2 : Z = 2 * (5 * kb - ka + 2) := by linarith only [hka, hkb]
  have hodd : Z = 19 * (5 * qb - qa) := by linarith only [hqa, hqb]
  refine ⟨10 * (5 * qb - qa) - (5 * kb - ka + 2), ?_⟩
  calc Z = (2 * 10 - 19) * Z := by ring
    _ = 2 * 10 * Z - 19 * Z := by ring
    _ = 2 * 10 * (19 * (5 * qb - qa)) - 19 * (2 * (5 * kb - ka + 2)) := by
        rw [← hodd, ← h2]
    _ = 38 * (10 * (5 * qb - qa) - (5 * kb - ka + 2)) := by ring

private lemma P38Z_prod_scaled5 (u : ℤ) :
    8 ^ 38 * P38Z u =
      ∏ j ∈ Finset.Icc (1 : ℕ) 19, ((8 * u) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2) := by
  have hIcc : Finset.Icc (1 : ℕ) 19 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  dsimp only [P38Z]
  ring

private lemma P38Z_hom65_gt {v : ℤ} (hv : 11855179813690195974495871755706 ≤ v) :
    25 * 8 ^ 38 * P38Z v <
      ∏ j ∈ Finset.Icc (1 : ℕ) 19, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2) := by
  set y := v - 11855179813690195974495871755706
  have hy0 : 0 ≤ y := by omega
  have hprod : (∏ j ∈ Finset.Icc (1 : ℕ) 19, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 8 ^ 38 * P38Z v = 1305570677286590364506002344934574321 * y ^ 38 + 588155455271125286569447121679080195115044337334809673453728487373788 * y ^ 37 + 128994740591877212134650538926018436053811592387975588384929416428081195396444024061899992221138039132 * y ^ 36 + 18351070136844312573132967011565420682618742612161204703703799194533055422690604950422398451637202966034995642505696699327835214386720 * y ^ 35 + 1903608317151884670923832141945551768878227874282963509700426277413551165852125453713460144409552635598311252470642438046091098471246368824772909508821614853030029168 * y ^ 34 + 153459808483768155701457090019144331879521965851735423594261232485312800907147605616756669435511430407867532737546390180082142917474421178865250503657886642052759819688602615219212748003983327116224 * y ^ 33 + 10006114930622424458386075370971129190067318928096724162284215851819835325098037251536784622002996034394601944714842292627304994148213691803764982763372885339376437588943854618317404045378610572595164606814924654799119417582026816 * y ^ 32 + 542282476521047050101187180580454302803018096612615891250301745945300389324364506486170267237010911893363593190049967080511897383049426972074174770516120463010769128959465738182045436844480169348259828354368736078200681877260812874874743502021853987165505433600 * y ^ 31 + 24911818042259697981229431458754508364694476589353410481925783790199486483317068076202048864000255055989614872160036356437671182376653955107784983031429660755028358828807399062134307503631950088383262429655282508823793518814043628582415747384101713864889915998384580968560696037713347008562176 * y ^ 30 + 984446941256401296468964270369459316641881505040726269789606290499904677505489351144063750849609731005854614194906632232901794284505569347893111419805693988681558256235933170134505573547753445578774654404302295760443945852382507491259565695634249162924240562710222918922032641681049516235721288547617486602965703443572830208 * y ^ 29 + 33845306966332645786368922975559906476970668757373404017407747977494054778901913887997412033218698951417345636784677209985706954810973620854165896668841809956400450448162461144293965316060546614241498571902211691660508651497038785646269996137824354072558868343675453713383985014886366822744528515697965122634528529458175128256217453000479646237438578552832 * y ^ 28 + 1021343781653783502964458802106594292497295968113419193596603416332169227402610459356988427271666216152690923246883650729724668734851190075916379442328289320882055376579105894154858763966059907158704640979652017649430507966411454551117880311134997869537816099853591985213393477633223627531472766743175112449394748719106956621501563109752154703239201692450976164611694601451814612924334080 * y ^ 27 + 27243481911974867938703646638263527447188399234361480430332833261981287708525527438540900665063127324342218396131886497701952025080314485573813317380111306644415085972384502866258843701745287021607264474732717484381836019594714875518170033393885035244570299091745659068840679049104882919145629997845392847245068674467317915499787251795733469633194205357842547601241046297983520177077821219281930858044924900327483555840 * y ^ 26 + 645952753634956877794313084926275302330879843308430339095758224808089542947638670133824492897663564410594652015844475045284883377153135464571526545872662377972954356959798966890229765912427568927470087804365429389811206676007148239438852282896750244262169118147570724510548573695787343437715850021141278127403180700245445023758806940320611752523004392777779155601112353814147025717715599813646848177590463798604370743146812253068104355315854782955520 * y ^ 25 + 13674796509804887748260748713187624623558249963513846053985571207018052849511070636264582365884028204714977584059345025590367355699327654867055257791928970216643669670956157736382027887063929261650164236191228943148544425099853232059715681846452086333521863446739220152385361820741273138186976091465577808774282771208432248033463475484073775577233008460193113452657769310053631398626567622659347382920048803455265636296157844839753644699667150562267853390393769886829388545445396480 * y ^ 24 + 259387474462976082088047015053533406902284119729847890595804342069534461351241987394746157110605903336962045280132842146561640437675885291252716975498118803214588826101349250905534050556604834808199789270343418296774560891882486729859405676553755638364965032950988037128927365431759771912236193556990983631021509610561512676002215319541069067264616512130776273050520229593713810805077249998905786308795861892387841901445645564847515640069070702017934236924607995799133096368222025690994626138229571827855287910400 * y ^ 23 + 4420434904817735679035248863630736599162148097619650872389037488966457254450949136481928668111385225036955006993545453749581929943154379056185195409323602096470808765594022526283435984334424983895651628873199009217343081996534246173996737455404540398352124190585790803773382062961261574988858564284836460170667059686942523530621466999717378359554328035619516490514481321666821238527795905730127262294385034075359048557061971511230044311575023154792595266569353741676396335047886018338661983216468401956051948293961781594867288557217542550978560 * y ^ 22 + 67818300842893457797205000133262944556612270512600519342220329911307258681805864933560854316190356150179458324636612131651281139473965574335806788700471645940426840631131481252932887886461152754136696165775016553818431253371145168038907788746589590766083162587480537838942005401331449509738328149914257597557784208665902368499600562538113542914719991529212765019053153506453882519941792748884557409937177152602805906570444993107318395391135678752604264025102373394814408222031382217435949744396125795152818796293432940576283165051087647601243783748376075959363524913363681280 * y ^ 21 + 937997843010012544230458419125229956308159636844638720766146733620696260370992005246020659488586978291872065220182649750632548705069193877964546251703617568642454945508532398044608145382191024030118134652977507840502330528316828522455727357058016829015045042024657919321593321787559686003950064866426494655118138776858798960154947323057426102625372567816837537433006755341425786029121828590446956933705081703310896125328327903900418651572124076164530716491731663252854174463093226007842295898135509717203393597236572393284311990684928976290502596538981054556790764878421366423712277459739914369846353592320 * y ^ 20 + 11705403256565522322704233270661573164322785103729385948968355857453520882864550999428278548091581739281315345938917131990289216984136261665101959853032518093944409180711337722611569523541263908942314756582196119465521147910334519273095122462235600813747252050210205730374037702023134205854608518869442639280624872399048208849969334162309389296900982768865589204185015837245217469956655144805941833547705964306652407598357251561576900531576807217892354780444506306591555765058823483831361120016458205910731186006767243541521893491472159234431454524416054194328029170699032080173279060142880975059132018281102791684096496718757094123110400 * y ^ 19 + 131831177378422109051483664814487137781732978792379622666432374443052372616675222046924997449600527501449969954874120212681520272334779514638723590288507942081768992601755720191085023976688206814773137792784408165398458243133663091638697592719705786648221020323589722993234006618614299824268062799389911183705341346028547226071149287632454435067801536765166016246334683816936598340972659442529030200044523723674075832868809232105204180928560325504504636476895003716590123028134085641539472321468511867544102864920768037951583853704670997229216153602525710879158773844327328921961813392929758496999905525857661452264366350314505530800564493600287435049306614697226665984 * y ^ 18 + 1339613411032869768822575907712557061315886990505643172030532626549974442048756582933876757140028382228515882904020269652873964385148260851805896766192029348106773472302937121568010021925170105287315144944890732296665197712358016020060478362806030156312581449456572701026492678143157685685319586485303340686623571139508979768818999098695611948876262005781729196583355985734068795171153874352754587847464257416593720634464545366526250037455328994693831033243784103762175563565892451406442580889276918113355899038958783186152191566676364874961393323162094075499451170940605693860051148809970494894641435864158100140830990141048566083843039955464792384785323778965373389822091604853745505268979101335552 * y ^ 17 + 12271958353028830185915551523164727506041326028681428999850790293637108013543331031629924281969230934650512040853577640257739392352813722141208561677941847143026416323912599530936485991870247348340696724748922693398052252754408774541444576268790157071134598223097702688130841205969391960751387633717539202875545931881788678999972807845727659973659303339734695495487320622465355589790492676102497951501354724488394323726725153389857867295497580501736610122263543698524909608787503058749778042245180290264935891275891993080782817807146477214743691121316035205554058389310495983918427870482747921995795675764009376231451032154132824599689681967845645056460151443658724136320348183260995875934012606379091946523440117469469576242659328 * y ^ 16 + 101207842046103771326269614034712892351770505369943176311313233931631565763499536874248423562354116351009675149075060839989417394916185268177510222433071828989891981032460666583763752864062283293172092023284509609575720570908675041185294731085908818506886972836534321020723976564198925045919520898448035124363183286586365355161390467133794099892849843173245162352640272251854057075034476128062046744672834313266202238451340771300705319086169151264064316064853809752871172346383424203663267376108089436017952379030478186129993067153065817500424630177389420161643478024346698341155421611688807399258977255348746596758952262509966891230187219344019270473001871825660158433130286482064378081568780790662616117535105005873514114660915736263056520324901551131307540480 * y ^ 15 + 749898228757572056436246637863659184493168611430348684813352894622556951921755737443546943004980189775665493434870979398721055425379155965860375751342224345854015639140822382813724499989599583246358465536671239074431974128261453469547889767691471223022915806962431103621723360478088630823821963344758574977806970874968533230168548447896256851511193238874654202045356721981194622441139784723606704269137599643502701152138377385209404748687538929658494437406670471481386434239726981754013539896983641565769394006896946413286070497463870403080773219709410779819383250675304852511745672359937390406047090883540823412715273785412452331363578117866794907979242906005996468761837670033538150485633026060637876160528776186243759079957702674173874720777588721155854663746894775422267802179903665733632 * y ^ 14 + 4978499872577728589750531142837348985179827726814190298169350869622208309216950170942290803183277726526249276334794966929081894162981692238429341043049711014446005868702975171202961031645311616266232563761153458559524073698026541741759441446110660221631559285420339261144574743697309953090131378727314535028290761159771315356562082438805759124609245925633068883516547125990157050728396706443477312864806766589687037830162995472167478815641485103246571256991868530772504378930825667339905334184315801500253333636811028681049518764444387351050005300631769849104572941461100325155650654504610222781968241355453709504831918304344317890487881235282605908968619263222477560436436989646926815826253235679691898291804022427781339073080835210378410864053641536985274707502669318976825164519800895082005917728327162194962154914840576 * y ^ 13 + 29510505595921350410842407128950444525220517161247078647765063689226933447770806500781215005720937567931375500630157136141233602239149726648414295796201654275784838191590612893995010346501153475362335567121117534220440189158959647389287118661566868429279469889596516730969862244114418718821136892380820431276440760345815576886429217315625265581789190826775155769482569952191924174024807365514945220572585768436745810630924583433280894215488719888083295239389911675963756780211627206660035198081354705701718830480907628928845639974150603760978516122846562749092290791105038547611958971046331159908004161842357794019371196621471119813660696385124776630403109490545535195424369670754241320174794342052876054728049218580441789947862402559453289167794000938073652666755682917668233396433912274218985315086830389332649264317322768777860796635797746655359401984 * y ^ 12 + 155489933436692604752871544184572680436691559520784836784394676445763408029253645349241278610099953236245081529069598838510999973459251047340705608524853738167528042231899996501378406852592096914076794062623724034293494053267066605180723911507492693865526735193794089309039006258499599317260012246194397128723292487213077964209978386402372662780811869708025910049285749964300485744987270629157643335122652651345555713678209330940843491447762376330622556345083309728622532786351433278048283780192762307092664409326998582930740507425281493101330092253359105734925912858081695161499783129877212276487806927522747896917147121774484296948234013862636524406137844395043553987906170833924364191407515063931924630609043377664822159680284809145742848241359058921491095241175378149877035667768269790293769463964001655055673178141124897944457719070224837292823249291936491157447507228782441267200 * y ^ 11 + 724177582900636231512069127642587746792996100650206757153758052843616283524511190817232907627961659924248059613502126882628443068202530255400674424100560334918082639270476108257839132086897472773155852077858563117919202855235828790820174524011504065893248876778997507149970082113825705142896060389155089950306070086757334624257695588730662852398650135102977971721588888618673783619708912374426385460336194719215334259537123747323335400091250783100139964154127259547240096731467508801397832429622759458560544568858402437849382706511810849341522375771691263391128485231189085878636190542094757018923845910613996580033331137729444788375657196584001351504544405505966190216454852999770370747942442707023903806914432881431361338981353505606155305126484635985708188076382501218264456797580211944345587992949728653177263352893871547690512201851061865515661054987904300822894441659223739870642732812784764117395680520044544 * y ^ 10 + 2960432918045027961798774471169984286701522150843887739521133491749127524069370103616511632311675072292076011420188884449928513557481359085483269632036084421056388607834018990638768882051218578460548200945199160996395313541774939194364345405885281473286803511080794590964835675800643679828914844560711036700665268550645696836129223613243746070357239592360950284352837639468919211493213662596790208982424193155384241197642103064979020507642099817340094067222820991398565398357511146183203956482388599036141678976959320926930562711093564159831062426463106281469651712427564936418187068172832763428171836328617932724238229247081614091840855858608827769636550697800543877769349005837939803304505148606431513865022879876824681600645426408571875895760475592798830455340131511153906371416171931837771466318044344080522735727792387513160334392533769568310858351597429596855304825050519158746761390790528665076488091023412744399898588509131580538567524352 * y ^ 9 + 10528939370937413340161133479227773890984283893483892888122539622531673252744391445253208835404555076549346399394433799395538125283477462422254215285634383628418617291199085916106528870410448717326204292777704423988176352897577095950785743212292154799554857561882664982548145468160291124755446397255185095384047347984951088903873896759684572405659670965217122076283915567870377218973273122326908166689300933991805289482175759885842458933601806415443907488942313381311798278875062179366914057553654771943430139923650853389236749704024483907038991462522290031594993362122721385319875905493023610126112634852151841850888554797963824319311478597641887827217641771580374197306161223562225003119156532210503532109994576801243123692866739695147386735261464727680555178843367238075320913307898806244107604118810372079425005359085519623337962579222551350720718270611930738152399761525908036630038753885393048800043057692541385606743174118565309319517758492184333451551184184708964548608 * y ^ 8 + 32212250190943270473870263415504884914578811443127393385517508656197374497906450802225686646005722161384760640743159709792707837332404786812356633407841964881499444866870296316342113314011667966422088983467270673322740726682458450678839607940971612065926081527768664324104638602862562007338638342159191803819848599541059948197973127645578345980977934476415533252385429148517525733313943047575463519744346887349505085377398949287999660241438732923169585060242912931673614769456250141235208859319794061647137226814390404940063350139720573790252414023365147437918002626375556164049462764677696898101847705073929476546780650648388916823578640818704378524463476755934685833320852798662291200255363709144827144188061514501203863336484579662217841549308914245295514842484379821777495566505148508510378166215623075570909236764846112012724310293833893710949273083752297415808246575140638260968494411870611522518777470866064043296943714700360757166107573655953707300062390205114025998957572161865245352036572195717120 * y ^ 7 + 83536691485014429585277508968049303401256036117540251898763004104459650264258982155560891765300183262364148125945012056343309353907091198337759904042147258608563996163946541523786257240636638903286995917172094393049856753288973229191965012626043856530595506525061189186659918298855588000560972453628289483087334338673403811308674568098759271491710560134245711976976594490972540143928263776482830530518103208397515099963263999418515688443259769728130600014255330560956213657794711846463864257453854714993980762751580775381078207965502237392023516535612909457477188206091939337784838113424996200212629654371621761637170556735335688593346854024636869083608585444631252002404080261670994888656871979208206936017261246872154453912491752878598357280346566796586855152988295412189062067827863499936465209509211257690498162948690576843270896533049974404917202844009696326914118962678334720707188214594289955595951233316094428943586370453247823375886054873707156927550155278748201911918997776698393857566390447117427927827911596584679627974246400 * y ^ 6 + 180062272471928862876136802331846210112904543615878960096767999123865408311356602156946450732862503112273077060328906604230119036412959165497139665220568950416111457483289822330523740867931235926066796768925542926728327302168205634588045578133282114534135297712624674155466784590332438858078483818201464114458329689370965448147771975366300942641026438275226170774581357251899586248513055914413010879015845325023566426750777996870178262529814699423493820165049188265100118102369124239894915289788665078953531789869988048623795913917953277797307736848250487724135649682769233452423529697671101193776148154763500100134233623462859707087415787422035395356215435897706667572138653162948172647554483158443800487001528735101778577728994559810873540455539847034343924977984870156622832488432337606728603511078798885278919910235496833466056039461789382715306880617287931652078853448607475910255932722372432838225127627439834342999780644636410834911298263073716686493747817883896781619920351906845922892748851032726435805036258282798915948286893381612946284302662701972193280000 * y ^ 5 + 313922149678881605876459744527860252445362138744259460365542222728254305399272819411304234742627710298737969141499808437495896035994731410523467535215631188381106995981547301577109994896026997771209293003728720062224105874228100427423676872675581616316944531736036678071462472772175798021626559777557605314361416084130061114450954185773566392150419253642439947442285510685016613677754779598266374833440717444813820103532200130644870875231147736967575508059254058289984118312003787401929906270335092105023532771197724473885034142519489200126112967291363395249681300689357789811708403185579583023261428204908064909006205828453587625027022722546884194522358103789711348754252083227720606346214064916013872611725312406089795590340075972433764674992429617058883423663556153373546926733471821483696035125767368163770320934563566676787274290656943838714752352987107593996473906362345589632627382267293658712013049580825904448133662514795096443174171420798354945486265895773255015492072522608476237454843735454964493394775329399529271106936516765230989677426134174579370174839442459757296954767017246720000 * y ^ 4 + 425326117936378222904809410279849381021486584027717121909103187165322497763799404510910930708642464485476078924734966990872915055227013303151687972360017484870192054727736435307252416259641983914495678053625781888362338074084111196608260070495656413680367167268307008582597847530014877128414290693475451968669474010299200034735589276877240839391753021409469940710858111182809965307078925956567417536431521476195773030091534428047467828443481628668047242425249670700853386418642388527387519461019315688775225737679093329103618059327191761138720821232870410916289334198263141552425923247733015396624031591891336120216502264694773019841106193326305027860114111894421375939984466297113394505832276993843936009392703369753379539242662342377171923281180412503627995454816277008613884735460607633993570669124169818383044497650144769788134924271623190391717113527656215203522804789089633239402899328481135832806185277730916298526801484213402220997154731411368466129740397364330519511235639103030857579063996479448011723151580360793540356897998252331680687563018344263055761293032628885651449568378136451312888949928257514638200012800000 * y ^ 3 + 420193133966213891746796282316750682481467615992493475106879463341720672263153802131073650492738043427912063867853582961431332068166460987814103867449851160287789577096095349729177763502231316417392684233179480788012449913114839942165757366981075186306658160090483870009158011709789857393566783942249480222317219871313821866872740837672143568705259694083593556719815970723058839445165227105800909034991154286511088421398087140398542595379094290567167626635650271344152184889712849818852572155067527217552749659887757401070350838936066750015973708049501502043670402712619308220773361198041961015362599131160811060425036378244198972939864579928575471843130178925705454876334543456663566881704089349392461551926447330246880727773387193198334080630627280343142872632660056477621591813818625065974337898622438455392704198678018852541928304538631872933447562670577918971509673465753878225083285716671880526150566739350641484133878115521617948653854048776180736772331592658978088440997300221394536943155924573797652684696981691246732297185614707114171009652387761304786106009988449009355787949181870851758287946759492731590669205321264397755408090151524499456000000 * y ^ 2 + 269268387007971846651409296255510007024187418229785226266261611012466394780689692075768603540490398454811409286707653752058875425717090299069015632742694039727164171964645735616294260374636328902353566709727554126959068477510118403373806004631262101346549856797843586937321532190607849613516038295751800773685522540056647719606734450968093445887194761173451701601898905826045066725548529003495550260152434487243523905199687537189290892702941048855814435826167712284048623158618383135741285035821585952247670451174204161635141316834045322926844496940951488621505219121431538972447675832009170527694312709660477670957621832741655398787530975565871187320964808065528346072147341422212314958614904725801326063422604201445697120982775807958832786501010846384645806367800816645661756230163175692077912154575294844631486988303191643381787095186215691993054057911277976661828248560381004158181079652998152151525260230820937898823216365676397564575301102366072104665257575103480217668144903827249145549185596280707599788259838608155903707837656715056130140344730325262586574357617957569396658332543502632004439530239702851254024104858963519904018935966099777965823682605545029468348324249600000000 * y + 84005924897942822717526784190915065337147749741699303294752696609773703729565194649337743002519663778740895265529144647828678535665477102093554008659681830777989515002077621195700115451775692685485944778319048848121092232348954409188143327058671025511060229136161836372896381921064332570288150829073515007383516678182220472740658061506625273733659347834444337373076404657762521616955582658776329502286709726067595134446025813659149907206696264937767594606836102559519346602550087948394004765265364844783933222490603233641251844179561181360311532659116151127582494404267699271038562255415103840304718257096724285279110978315514410337635413555383053934190976197477622073748380732481823350102362325372751463946761558673459382483661235038916502453723618379102732196415052662803650821579152215272869311647896529855416374879160708152053472783403266749299375779771046511557951647685599217883965755123131069571338408319054281798959896747685745498419678209332928155219491569776076069634221943638174200332979797583065416000166074343904590405361451121112918051594629913804317229488752762242401052110005133754064259175885632805199998789070378310037360390456453170226509005217573845213514693608542510541704128127985254400000000000 := by
    have hIcc : Finset.Icc (1 : ℕ) 19 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19} := by decide
    rw [hIcc]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have hv_eq : v = 11855179813690195974495871755706 + y := by omega
    rw [hv_eq]
    dsimp only [P38Z]
    ring
  have hpos : 0 < (∏ j ∈ Finset.Icc (1 : ℕ) 19, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 8 ^ 38 * P38Z v := by
    rw [hprod]
    positivity
  omega

private lemma negR38_s5_upper65 {v : ℤ} (hv : 11855179813690195974495871755706 ≤ v) :
    negR38_s5 (9 * v - 312) < 25 * 8 ^ 18 * (-R38Z v) := by
  set y := v - 11855179813690195974495871755706
  have hy0 : 0 ≤ y := by omega
  have hdiff : 25 * 8 ^ 18 * (-R38Z v) - negR38_s5 (9 * v - 312) =
      1118947473752067502716668893112840272598075661736640512 * y ^ 18 + 238775823061292719210967600996518357093833309483938961955031114510341338906160921706496 * y ^ 17 + 24061207699204745056039456929423187550580941245642402799239857002240472152053502935771598453081669238099041640091615232 * y ^ 16 + 1521333033645969165000910479289423776066660192714349966036316660310157421627093360123156434863056021250030049484422227953767784027725887744249983664128 * y ^ 15 + 67633787513924105135359877182917987576924800311772693747113917465328320543976401748249119177207178937351663712817292315024642418702160732889354330542637863254847879513920957222748160 * y ^ 14 + 2245069994883758211391117335256999935100415107470643722441332853516903765108622119554540512229298976273568514349230169395575148533943393885832522911054355052510019072464016761430325847114506235213761975848016019456 * y ^ 13 + 57667368381279544121405596091312963510628171884805037280010995394723460305655259462080546320964127196518110753974635657816942452128066449539794352301390583323375403554427942414542846677186506729548228682637426056613104733992845545834082511880192 * y ^ 12 + 1171983465501225469876217316847344716718794986658077988844520509320323158784807144980352201624087961739808150156037477242254573516742646450153172025647434633064048073545087290982148009993563333996221832748941735843874309125426595913627211598042875846165584499690103672106123264 * y ^ 11 + 19104352743009611532541127736146353431442091183101661594408845145422409232246427483370269560429677074758635456884919715686903075660082179332253795652765701226737616818939117958474597193763204872282424463595596530187146937608155578735342601579222566945529097746828701467519169291864167339348456932885697396736 * y ^ 10 + 251650596658382745404586632876870454506641889608611807782365870661629812581708906927046030461437471701811975141912320982056025856715905692484396112717405165535595001453385502760165483567368521901845118371859699636369543755671573721146594790317860962106870521134356564306262017478502607653447441386270742874877328439122349620138894824570880 * y ^ 9 + 2685026766246797348406966613599255717625874945830250559333730837896754024922569842605126700820476277967501848457350962782298629011129357597623647880946556888058868108652675215195679586123557757476048736740546489131006224005096866000345065053574857440233109421552609551654121376161109391771573589805246164415711048893969869017782810264529707902389273634853639141990596608 * y ^ 8 + 23150163722492288266337022445867370463226086404987856661948116420013442029053324481896412746278543248531556217810639946809330911886354637880166105823757545137615135518407149281508095759240426207268609712400842123190400018794208706281473222345458306966136490498987574683206251366605081710313011066480438060950268544578903159066877367057646565507366039223041141079399983086441850004996856053591841964032 * y ^ 7 + 160095456293799634832839987687117592857077297404151722352571999011202104782882936175046185819645173306004854590273296884409141443818276657845324240273133491247594526225334173116120854286473266710339815195775118447127102652449905291817350003412800977055047286891555087911617845764900160389564433472135334269714379130281430452369962555490446586777890061588403759231830374750990135430335878277128310354178360627916357744230292541931520 * y ^ 6 + 875981733100511292648976862586803530232573512219106368738640403192196458598606740759166125689530783436429387551652684601262672191363803761116528926730097485978516495709419336218546642600109078802982896398302526328652179509119871783206722445833237522626036023586799113047914517790945415059274857279918149076894898857818215047776067729991351406227291839926296993335478721743498147989983844783586698518001984466813043377405628077506084372075441162074860080701898752 * y ^ 5 + 3708900342648048015181634224260693938299654088431949267402004845074512896626966677857364994803498133828645150280372381737979940935859575440676744269397680982062781880036881236647482488870064795459212672336293922322580302451006466159598030603937288865375291412971888615451837707943594435187428762080100076821062623941768702650351669343696089767853982080551707182450226257695252485672056715045797888346240736766627970182542552463590715422272796871515017327575458421415371906991993779686094143488 * y ^ 4 + 11725248126173277301263485265997285601479673675197982687894191094157910551722968731470149293874315452702624231490619797687498462009511346689481742148053325621195872491634650704570113504217761834773887401846108660381333735805661777816741629170794276411228474068808634770874726386319458674744106243360271555892053746777774199154374022124729617989791630466179807377132574422796242282381541482502830495744761156391930928619272463141835891846262372883269789887361029678090355752020934828832064006662965513610724839885486702985216 * y ^ 3 + 26063423417984668698495009246301055221090229593511778522663340750533964796373875697378450497422096789308576275506172472254320873024856374224433927849369890977764508491339940438765436840821190894757783253547206180241688842141060374183927951605426118929059184692226831806399166028870601595605790016159154259636136302716899675575569512884305949443652625131627207596361413915294495919858782418805712274169574963189072426802938704062347934579353594016054462590579295336138573320787637467299845539991711928741712042959503297195221499984336149666089279021907968 * y ^ 2 + 36351361315359079461478290606753720374384749015167787872294650823567318674834721351722235731308808309362129379185570022583420033482413592181545382237350553840015350372987436445078036364073182674788119816512429248288036605353618868353953285437571883478884798286163014069927262132555525849948590385448624353790557290142207874611237620883116443217630248860748416935797050109089732687799841390587954791762543665967291171945378364271032926080171048275863478705109549951537321155307917424576402435852359784768078775245153799818500983745362285399616476337228526973409246193382225157195563008 * y + 23941773603666869384738118683630161543701528821610309523997520328018669096892253548607521147090864018545316831570867946234205231737229435089571730184547786682901053987551784501230246724100170538187797411004763744066179198902796512357948415021041763074724401103975845199483594551595430058162479173247579682056014067143768742265171242869271322296135955027008892460489460243773890262760648778735832365500544123762775707635514000078998015536402234593068563957648180996001449052529419325040361099918918659966573301299615264011613904359522904244204979765422710590323481536741936015459667045147774736669733762607838396416 := by
    have hv_eq : v = 11855179813690195974495871755706 + y := by omega
    rw [hv_eq]
    dsimp only [R38Z, negR38_s5]
    ring
  have hpos : 0 < 25 * 8 ^ 18 * (-R38Z v) - negR38_s5 (9 * v - 312) := by
    rw [hdiff]
    positivity
  omega

private lemma thresh_38_pos {v : ℤ} (hv : 11855179813690195974495871755706 ≤ v) :
    0 < 38 * (10 * Q38Z v - 38) + 24 * R38Z v := by
  set y := v - 11855179813690195974495871755706
  have hy0 : 0 ≤ y := by omega
  have heq : 38 * (10 * Q38Z v - 38) + 24 * R38Z v =
      24903680 * y ^ 19 + 5520077786162877846382298694843162165248 * y ^ 18 + 579431039448307092250627762230597737231786633987810564332055827765919744 * y ^ 17 + 38284736688337869066293015713589968200348170338378356601008624245423639942824244861791956107228902850560 * y ^ 16 + 1785089975881553040008730126057144840802022426616768055045960176045789442898159342998283646970546010270587874286939296504703155524501504 * y ^ 15 + 62406503569126208315625378230256248969411397962019222250995842145373806399702538611536867324372965045655606634386610936535981541249723058257138406654900663682312683520 * y ^ 14 + 1696386267778472181573299749367557284560598769991096039286927968511162714473046304779083874364782562053667654425755618638376253239710119579756219305720481094642728980890345546943096855918975232425984 * y ^ 13 + 36690460316281724087702801411220636519386411503994038803434621776197379980554388189558935539929169634956450159701796110611894837927081357124016131594501823878636354722096054482914387877856646434698489096704782947046091367571111936 * y ^ 12 + 640748528243048247240277879471694455919239232605779542447028290226310768541805312905209696457623235607408609199635856199006392147330578757237502660646637102452286270408233169790898834950409395416921543631548014000033282310731973356089794158108636726217728124928 * y ^ 11 + 9114564609962747209349611038201022079724675294181101277311770769268042934581785693340578745568438815198625677254011132341285975911493471229577799984243664380811730710036563503780709807251991867626864587518252782268828911439307113079419251093203057030714666403492302017134645273063167514011648 * y ^ 10 + 106043376556215835727506945523856174914365744724925952049656372526299537065283604399702022679590950722036986318480126855593095541511795476194688813050233913500713453799613856207166941529808570309322437628015269319844948668718542276552311606652090437570354322884257429829894594239590918434061681561130439639988988559616046080 * y ^ 9 + 1009077940117546954574414215282241986758407384822522863875322935718277509985505920305194550389061425418511551407300463128976104021242726999076366530099751757888965047176974655137676387199984678720434868350473887741913795825414069209520299236121758495727596923653359448981853636597002753413040013477919793563630031552997938716651772874978119208543277807616 * y ^ 8 + 7821002235842469208732701857508716752303273035669175650793873831875267669744123597353047071888674699962192928620901961168567889449335699375180286671945048169460120542464118117310664747141679464991713363761248944743310100812948415727291371517112243480233554211254717726919206098166009487888818473264143485346224124937774813260028095399642624848866956346785908048147102079452945141258496 * y ^ 7 + 48941491975598206350706310412637405056439413838824757961436422150509801577413262207308530958966200551147769432364372405072447365806347212061393688490794877550106914849536236058873452205672712074771679894573618540361528538795313727113051480474082800801890173502628625808225040558483761326924526247722266726042006538910034154658176199380491070293650286778932061631913158128213331682051400515813683362376581571420201120 * y ^ 6 + 243660322293425193118028754760689225027083469949278910421756459224747051095313836979357547841695174118798836542757194934979153253879709396179994768153832667178133718817485321035441224630014103082511002964601710611766771583914944512494473821585818299937873020629608646825748113942411255723870067884311010737679815188432676450574451213950159179764682169857587425902699919621286236969622353401048214638053070913247466321065569277137414529071601051904 * y ^ 5 + 943115655428653875384447294499157815284221588960274620477508896986252412807174683324052395888776035937712714205961078294913299555011306856805184446810615079757252199750465103806337463525640577335233805346855690990066920593297498067757350134132174380602737303458760505048787243663929247652776251008625993465625815726540361835555152988803717784281889966872065633764934371815902569990985516684544779587608223525922001226998365307864765028020818547354519045066269912272664218197408 * y ^ 4 + 2736626984106185038357967220898554321073937287569624941007771497701806725859889672052043476609824187373557907604017115784920662412780557121674472889143264055542201002856245643979411443907652299845772814470513804510143595740626537089428119108369123964691539770138299270077434823464255148187670403899381152207035159189991518464413251903202269810091408722196526538317143279380061985269867639219446884893062625351846590135508984513466611277765420422567566463449055380604796133060386184511205524086077155527344872 * y ^ 3 + 5602728442753705256342366606255093132158862187382448173279669997960068752131004916334240816538920180765326231288693921741382329823991428187307679514678011165482018411756250218396467387757736791917431402198027373994006913164750060752345686012451687582910741681914592696217032620579803622106757627921431045049965372933564640877514177162043709766946451905528909869078818625635099339642880596230263299858180004285849267957885702019863000540893885889699302583676728109521838317505396154976654728314316001801462618297221907306099862503050418328 * y ^ 2 + 7218731505439898543377451092289083895157477561139972110072130317926862865894070147822784609401413032002773956885625531479530015480300859045430761883862904452751578165881627602618402986279587656200043292384064847643801609669473120274039714678781717096692236667307141466206324246327082570276058044505938210580502077703952925707219199902119175075054132105913803260634372950047363903048153601055987836915165701049986129323647676705169744070347510209049819189789439851281805343438439717191828671755719518303600450770410396765277357646510674551531538488851855271349259891076 * y + 4403458453391767596461988702310096928528977727578085459385710457375182006762607404895044363280625705548921848270913660695485853705977363207544961138460484515869142653214455420199427915918105538357468433729556677673968320157856369527891766640503794011956245990506726803533395364092861675013947013160411266624627382058760187770629684879529634647837531799226378310595629415636206837797069585622615443345514921117543659658616045761362856156011861717975291323235015349917941504994962517121535690215437611734527739619768924229743578847231053289097252236360381744475540854538696538029778935475977260571940 := by
    have hv_eq : v = 11855179813690195974495871755706 + y := by omega
    rw [hv_eq]
    dsimp only [Q38Z, R38Z]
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

private lemma asymp38_excl {m n : ℕ} (hmn : n < m) (hv_ge : (11855179813690195974495871755706 : ℤ) ≤ ((2 * n + 39 : ℕ) : ℤ))
    (hmid : P38 (2 * m + 39) = 25 * P38 (2 * n + 39)) : False := by
  set u : ℤ := ((2 * m + 39 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 39 : ℕ) : ℤ)
  have hv39 : 39 ≤ v := by omega
  have hvu : v < u := by omega
  have hPeq : P38Z u = 25 * P38Z v := by
    have hzm : (P38 (2 * m + 39) : ℤ) = P38Z u := P38_cast (by omega)
    have hzn : (P38 (2 * n + 39) : ℤ) = P38Z v := P38_cast (by omega)
    have hmidz : (P38 (2 * m + 39) : ℤ) = 25 * (P38 (2 * n + 39) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  have hu65 : 8 * u < 9 * v := by
    by_contra hge
    have h65 : 9 * v ≤ 8 * u := by omega
    have hprod_le : (∏ j ∈ Finset.Icc (1 : ℕ) 19, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2)) ≤
        ∏ j ∈ Finset.Icc (1 : ℕ) 19, ((8 * u) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2) := by
      refine finset_prod_le_prod_int ?_ ?_
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have h2j : 2 * (j : ℤ) - 1 ≤ 37 := by omega
        have h1 : 0 ≤ 2 * (j : ℤ) - 1 := by omega
        have hsq : (2 * (j : ℤ) - 1) ^ 2 ≤ 1369 := by nlinarith
        nlinarith
      · intro j _
        have hsq : (9 * v) ^ 2 ≤ (8 * u) ^ 2 := by nlinarith
        omega
    have hgt := P38Z_hom65_gt hv_ge
    rw [← P38Z_prod_scaled5 u] at hprod_le
    linarith only [hPeq, hgt, hprod_le]
  have hR_bound : 25 * R38Z v < R38Z u := by
    have hs5_lt : negR38_s5 (8 * u - 312) < negR38_s5 (9 * v - 312) :=
      negR38_s5_strictMono (by omega) (by omega)
    have hup65 := negR38_s5_upper65 hv_ge
    rw [← negR38_s5_eval u] at hs5_lt
    linarith only [hs5_lt, hup65]
  have hQu_lt_5Qv : Q38Z u < 5 * Q38Z v := by
    have hsq_eq : Q38Z u ^ 2 + R38Z u = 25 * Q38Z v ^ 2 + 25 * R38Z v := by
      linarith only [P38Z_eq u, P38Z_eq v, hPeq]
    have hsq_lt : Q38Z u ^ 2 < (5 * Q38Z v) ^ 2 := by linarith only [hsq_eq, hR_bound]
    have hQv_pos := Q38Z_pos hv39
    nlinarith only [hsq_lt, hQv_pos]
  obtain ⟨d, hd⟩ := Q38Z_diff_38_dvd ((m : ℤ) + 19) ((n : ℤ) + 19)
  have hu_eq : 2 * ((m : ℤ) + 19) + 1 = u := by dsimp [u]; ring
  have hv_eq : 2 * ((n : ℤ) + 19) + 1 = v := by dsimp [v]; ring
  rw [hu_eq, hv_eq] at hd
  have hd_pos : 1 ≤ d := by nlinarith only [hd, hQu_lt_5Qv]
  have hQu_le : Q38Z u ≤ 5 * Q38Z v - 38 := by nlinarith only [hd, hd_pos]
  have hQu_nonneg : 0 ≤ Q38Z u := le_of_lt (Q38Z_pos (by omega))
  have hsq_le : Q38Z u ^ 2 ≤ (5 * Q38Z v - 38) ^ 2 := by nlinarith only [hQu_le, hQu_nonneg]
  have hRu_lt : R38Z u < R38Z v := R38Z_lt_of_lt hv39 hvu
  have hsq_eq : Q38Z u ^ 2 + R38Z u = 25 * Q38Z v ^ 2 + 25 * R38Z v := by
    linarith only [P38Z_eq u, P38Z_eq v, hPeq]
  have hneg_t : 38 * (10 * Q38Z v - 38) + 24 * R38Z v < 0 := by
    linarith only [hsq_le, hRu_lt, hsq_eq]
  exact absurd (thresh_38_pos hv_ge) (not_lt.mpr (le_of_lt hneg_t))

/-! ## 4. Main Theorems -/

/-- No integers `m ≥ n + 38` satisfy `∏_{i=1}^{38} (m + i) = 25 * ∏_{i=1}^{38} (n + i)`. -/
theorem no_sol_twenty_five_thirty_eight_Icc :
    ¬ ∃ (m n : ℕ), m ≥ n + 38 ∧
      (∏ i ∈ Finset.Icc 1 38, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 38, (n + i)) := by
  rintro ⟨m, n, hmn, heq⟩
  have hmid : P38 (2 * m + 39) = 25 * P38 (2 * n + 39) := by
    have hm := prod38_midpoint m
    have hn := prod38_midpoint n
    have hmul : 2 ^ 38 * (∏ i ∈ Finset.Icc 1 38, (m + i)) =
        25 * (2 ^ 38 * (∏ i ∈ Finset.Icc 1 38, (n + i))) := by
      calc 2 ^ 38 * (∏ i ∈ Finset.Icc 1 38, (m + i))
          = 2 ^ 38 * (25 * (∏ i ∈ Finset.Icc 1 38, (n + i))) := by rw [heq]
        _ = 25 * (2 ^ 38 * (∏ i ∈ Finset.Icc 1 38, (n + i))) := by ring
    linarith only [hm, hn, hmul]
  by_cases hn_base : n < 418
  · exact base38_excl n hn_base m hmid
  · by_cases hv_cut : ((2 * n + 39 : ℕ) : ℤ) < 11855179813690195974495871755706
    · exact checkChain_sound cf_chain38_ok (by omega) (by omega) hv_cut (by omega) hmid
    · exact asymp38_excl (by omega) (by omega) hmid

/-- Official `Finset.range 38` formulation matching Erdős #686 (`N = 25`, `k = 38`). -/
theorem no_sol_twenty_five_thirty_eight :
    ¬ ∃ (m n : ℕ), m ≥ n + 38 ∧
      (∏ i ∈ Finset.range 38, (m + i + 1)) = 25 * (∏ i ∈ Finset.range 38, (n + i + 1)) := by
  rintro ⟨m, n, hmn, heq⟩
  rw [prod38_range_eq_Icc m, prod38_range_eq_Icc n] at heq
  exact no_sol_twenty_five_thirty_eight_Icc ⟨m, n, hmn, heq⟩

private lemma prod38_pos (n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 38, (n + i) := by
  apply Nat.pos_of_ne_zero
  intro h0
  obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.mp h0
  rw [Finset.mem_Icc] at hi
  omega

/-- Full unrestricted length-38 exclusion (`m, n : ℕ`, no disjointness assumption needed). -/
theorem length_thirty_eight (m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 38, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 38, (n + i)) := by
  intro heq
  by_cases hmn : m ≥ n + 38
  · exact no_sol_twenty_five_thirty_eight_Icc ⟨m, n, hmn, heq⟩
  · by_cases hn_base : n < 418
    · have hmid : P38 (2 * m + 39) = 25 * P38 (2 * n + 39) := by
        have hm := prod38_midpoint m
        have hn := prod38_midpoint n
        have hmul : 2 ^ 38 * (∏ i ∈ Finset.Icc 1 38, (m + i)) =
            25 * (2 ^ 38 * (∏ i ∈ Finset.Icc 1 38, (n + i))) := by
          calc 2 ^ 38 * (∏ i ∈ Finset.Icc 1 38, (m + i))
              = 2 ^ 38 * (25 * (∏ i ∈ Finset.Icc 1 38, (n + i))) := by rw [heq]
            _ = 25 * (2 ^ 38 * (∏ i ∈ Finset.Icc 1 38, (n + i))) := by ring
        linarith only [hm, hn, hmul]
      exact base38_excl n hn_base m hmid
    · have h_pt : ∀ i ∈ Finset.Icc 1 38, 419 * (m + i) ≤ 456 * (n + i) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        omega
      have hprod : ∏ i ∈ Finset.Icc 1 38, (419 * (m + i)) ≤
          ∏ i ∈ Finset.Icc 1 38, (456 * (n + i)) := finset_prod_le_prod_nat h_pt
      have hcard : (Finset.Icc 1 38).card = 38 := by simp [Nat.card_Icc]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard,
          Finset.prod_mul_distrib, Finset.prod_const, hcard, heq] at hprod
      have hP : 0 < ∏ i ∈ Finset.Icc 1 38, (n + i) := prod38_pos n
      have hpow : 456 ^ 38 < 419 ^ 38 * 25 := by norm_num
      nlinarith

/-- Direct interface to the `k = 38` case of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem no_ratio_twenty_five_thirty_eight (m n : ℕ) :
    (25 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 38, (m + i)) / (∏ i ∈ Finset.Icc 1 38, (n + i)) := by
  intro h
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 38, (n + i) := prod38_pos n
  have hd : ((∏ i ∈ Finset.Icc 1 38, (n + i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hz := (eq_div_iff hd).mp h
  have hn : 25 * (∏ i ∈ Finset.Icc 1 38, (n + i)) = ∏ i ∈ Finset.Icc 1 38, (m + i) := by
    exact_mod_cast hz
  exact length_thirty_eight m n hn.symm

/-- Bridge theorem discharging the `k = 38` branch of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem erdos_686_variants_twenty_five_k38_bridge :
    ¬ ∃ (n : ℕ), ∃ m ≥ n + 38,
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 38, (m + i)) / (∏ i ∈ Finset.Icc 1 38, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  exact no_ratio_twenty_five_thirty_eight m n h

end Contribution.Erdos686ThirtyEightTwentyFive
