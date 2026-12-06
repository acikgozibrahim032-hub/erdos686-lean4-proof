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
# Unconditional Exclusion of k = 56 for Erdős Problem #686 (N = 25)

Proves via exact unscaled polynomial square-completion (`P_56(x) = Q_56(x)^2 + R_56(x)`, `S = 1`),
modular congruence (`644513529856 ∣ 5 * Q_56(2*b + 1) - Q_56(2*a + 1)` from `Q_56(2*a + 1) ≡ 0 [MOD 268435456]`
and `2401 ∣ Q_56(x)`), Level-1 Taylor-shift positivity above `v_0 = 1142598578938344598`,
an exact 28th-power sandwich (`(x^2 - 1046)^28 < P_56(x) < (x^2 - 1045)^28`)
feeding a 25-window continued-fraction lattice elimination across `662 ≤ v < 1142598578938344598`
(`decide +kernel`), and finite bracket verification over `0 ≤ n < 929` (`decide +kernel`),
that no integers `m, n : ℕ` satisfy `∏ i ∈ Finset.Icc 1 56, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 56, (n + i)`
(nor `Finset.range 56`, nor rational quotient `25`).
-/

namespace Contribution.Erdos686FiftySixTwentyFive

set_option maxRecDepth 30000
set_option maxHeartbeats 1600000

def P56 (x : ℕ) : ℕ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) * (x2 - 529) *
    (x2 - 625) * (x2 - 729) * (x2 - 841) * (x2 - 961) * (x2 - 1089) * (x2 - 1225) *
    (x2 - 1369) * (x2 - 1521) * (x2 - 1681) * (x2 - 1849) * (x2 - 2025) * (x2 - 2209) *
    (x2 - 2401) * (x2 - 2601) * (x2 - 2809) * (x2 - 3025)

def P56Z (x : ℤ) : ℤ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) * (x2 - 529) *
    (x2 - 625) * (x2 - 729) * (x2 - 841) * (x2 - 961) * (x2 - 1089) * (x2 - 1225) *
    (x2 - 1369) * (x2 - 1521) * (x2 - 1681) * (x2 - 1849) * (x2 - 2025) * (x2 - 2209) *
    (x2 - 2401) * (x2 - 2601) * (x2 - 2809) * (x2 - 3025)

def Q56Z (x : ℤ) : ℤ :=
  x ^ 28 - 14630 * x ^ 26 + 93264787 * x ^ 24 - 341192010940 * x ^ 22 + 794173530897593 * x ^ 20 - 1232902984526880730 * x ^ 18 + 1301829477518060451939 * x ^ 16 - 936627116498786409635400 * x ^ 14 + 453177768449060252472494235 * x ^ 12 - 143282234178463570529920758650 * x ^ 10 + 28117241172927629180461716474097 * x ^ 8 - 3316653328951984674644260988979260 * x ^ 6 - 244046080548859854421116087426126421 * x ^ 4 - 1252033579489258696744385714303482921030 * x ^ 2 - 3690400942105750923032152828364016212455399

def R56Z (x : ℤ) : ℤ :=
  -21811715746270161990605768406059416902822789120 * x ^ 26 + 254668115971278162314221808596037210600730217414656 * x ^ 24 - 1281864755779434967614449104779770389435419513606635520 * x ^ 22 + 3654589446307058453946435878892942790014583644873379807232 * x ^ 20 - 6523951791316124103168516417011141352406825183898089658777600 * x ^ 18 + 7614457113809812075027640069912389572244635494534394591464914944 * x ^ 16 - 5894901546760598407823116197243440216785911739535220813211600158720 * x ^ 14 + 3009932880526254115092267029728196755432488227159212136014510804697088 * x ^ 12 - 990092960808513274768165209237194412772866707251803864632242806875750400 * x ^ 10 + 199219185703857205888959686884177779018228857838102423788049643259497021440 * x ^ 8 - 25092076318669424112255678598983024285522795391323252681871282755544012554240 * x ^ 6 - 3368825538991865267156017623393034428038538937522182709411587163464490033348608 * x ^ 4 - 9241011895024371615628301197009074158830532892737139266969538686829135419345469440 * x ^ 2 - 13619059113419543676289479531748780318708548321175497957029458683927147883181507608576

def negR56_s5 (t : ℤ) : ℤ :=
  21811715746270161990605768406059416902822789120 * t ^ 26 + 258599701887779040560621990222240446799866987806720 * t ^ 25 + 1457719541338178728807435148516624165280795096583766016 * t ^ 24 + 5198845138057583492465871433595576955677593141697109295104 * t ^ 23 + 13168926830216140640163240412857444276185659287128588257591296 * t ^ 22 + 25213093974103768740705591790745211419837676591930124254402576384 * t ^ 21 + 37911169944350716297081701827448577564931583149868718670390071656448 * t ^ 20 + 45920977144594127251869814972239915767692526216468843136430895743893504 * t ^ 19 + 45603679549430164591187863346442823277569473283815799619113340227599466496 * t ^ 18 + 37594637292596438873336903813188291228566623172457185469327028277754686603264 * t ^ 17 + 25952608923896647998619310255281248261186367091338226515985705093155384952094720 * t ^ 16 + 15091884442741597782930667326723241565683132147740692938331543741007910518197846016 * t ^ 15 + 7420160185696189774990260465753645224066826679366680403577831836514921082638687010816 * t ^ 14 + 3089954591651781306318377258006025865424076487306037578667695400041534498399489867382784 * t ^ 13 + 1089823409244381657988778090810420537680248695187273553075140201498918943604883676477784064 * t ^ 12 + 324994633725106148161470052452910806888350694852888385208125920196193767497218655900351332352 * t ^ 11 + 81656138081692769988773843204125475155038556542257133452748926688237699641119460049243045101568 * t ^ 10 + 17191523766235565249035822734440527998635049449363658028135947005987286253139767936242275208658944 * t ^ 9 + 3009313625144904423602754160240232858907992625252722965063817092056559821265893178230956379913322496 * t ^ 8 + 433322533925214081239974662859265351765083661600423629462494102276287309810482131051658701611949096960 * t ^ 7 + 50589389871302452682312116129380011884453121196702980750421267114888825960428515169999651868854861168640 * t ^ 6 + 4694777642604880039030969282340798244334482790537821848862803014853272119826612194729794162155617244938240 * t ^ 5 + 336831478070984296925418377563757699595295198303192705758106990801779953702617911264013335777395401795043328 * t ^ 4 + 17935374540295364173882854895383426829549609387812526222129347861411327481958473242907359728895843968527368192 * t ^ 3 + 664204910633902928590011246410848843098683468599493358886439189021990381627793721497724624804282846916636573696 * t ^ 2 + 15197039454139471891777681216122097079850675156484800845529320749407453254454060055421415437819256302814093115392 * t + 161082714773581486159628998983643329592909611512119085809341703250095867191961796647832390080455726612494990442496

def D2 : ℤ := 10000000000000000000000000000000000000000000000
def M2_lo : ℤ := 11218283962540022702938739027351522478110559662
def M2_hi : ℤ := 11218283962540022702938739027351522478110559663
def D1 : ℤ := 10000000000000000000000000000000000000000000000
def A_lo : ℤ := 10591640081941994833420361388473646453586432602
def A_hi : ℤ := 10591640081941994833420361388473646453586432603

private lemma mul_lt_mul_nat {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hd : 0 < d) :
    a * c < b * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt hcd))
    (Nat.mul_lt_mul_of_pos_right hab hd)

private lemma P56_strictMono {a b : ℕ} (ha : 55 ≤ a) (hab : a < b) : P56 a < P56 b := by
  have hb : 55 ≤ b := by omega
  have hab2 : a * a < b * b := mul_lt_mul_nat hab hab (by omega)
  have ha2 : 3025 ≤ a * a := Nat.mul_le_mul ha ha
  dsimp only [P56]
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
  have p20 := mul_lt_mul_nat p19 (by omega : a * a - 1681 < b * b - 1681) (by omega)
  have p21 := mul_lt_mul_nat p20 (by omega : a * a - 1849 < b * b - 1849) (by omega)
  have p22 := mul_lt_mul_nat p21 (by omega : a * a - 2025 < b * b - 2025) (by omega)
  have p23 := mul_lt_mul_nat p22 (by omega : a * a - 2209 < b * b - 2209) (by omega)
  have p24 := mul_lt_mul_nat p23 (by omega : a * a - 2401 < b * b - 2401) (by omega)
  have p25 := mul_lt_mul_nat p24 (by omega : a * a - 2601 < b * b - 2601) (by omega)
  have p26 := mul_lt_mul_nat p25 (by omega : a * a - 2809 < b * b - 2809) (by omega)
  exact mul_lt_mul_nat p26 (by omega : a * a - 3025 < b * b - 3025) (by omega)

private lemma P56_mono {a b : ℕ} (ha : 55 ≤ a) (hab : a ≤ b) : P56 a ≤ P56 b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P56_strictMono ha hlt)

private lemma P56_cast {x : ℕ} (hx : 55 ≤ x) : (P56 x : ℤ) = P56Z (x : ℤ) := by
  have h3025 : 3025 ≤ x * x := Nat.mul_le_mul hx hx
  dsimp only [P56, P56Z]
  zify [show 1 ≤ x * x by omega, show 9 ≤ x * x by omega, show 25 ≤ x * x by omega, show 49 ≤ x * x by omega, show 81 ≤ x * x by omega, show 121 ≤ x * x by omega, show 169 ≤ x * x by omega, show 225 ≤ x * x by omega, show 289 ≤ x * x by omega, show 361 ≤ x * x by omega, show 441 ≤ x * x by omega, show 529 ≤ x * x by omega, show 625 ≤ x * x by omega, show 729 ≤ x * x by omega, show 841 ≤ x * x by omega, show 961 ≤ x * x by omega, show 1089 ≤ x * x by omega, show 1225 ≤ x * x by omega, show 1369 ≤ x * x by omega, show 1521 ≤ x * x by omega, show 1681 ≤ x * x by omega, show 1849 ≤ x * x by omega, show 2025 ≤ x * x by omega, show 2209 ≤ x * x by omega, show 2401 ≤ x * x by omega, show 2601 ≤ x * x by omega, show 2809 ≤ x * x by omega, h3025]

private lemma prod56_midpoint (m : ℕ) :
    2 ^ 56 * (∏ i ∈ Finset.Icc 1 56, (m + i)) = P56 (2 * m + 57) := by
  have hIcc : Finset.Icc 1 56 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  zify
  rw [P56_cast (by omega)]
  dsimp only [P56Z]
  push_cast
  ring

private lemma prod56_range_eq_Icc (m : ℕ) :
    (∏ i ∈ Finset.range 56, (m + i + 1)) = ∏ i ∈ Finset.Icc 1 56, (m + i) := by
  have hIcc : Finset.Icc 1 56 = (Finset.range 56).image (· + 1) := by decide
  rw [hIcc, Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-! ## 1. Finite Bracket Verification for 0 ≤ n < 929 -/

def advanceBracket56 (rhs u : ℕ) : ℕ → ℕ
  | 0 => u
  | fuel + 1 => if P56 u < rhs then advanceBracket56 rhs (u + 2) fuel else u

def findBracket56 (v : ℕ) : ℕ :=
  let rhs := 25 * P56 v
  let u0 := if v < 250 then v + 2 else 2 * ((v * 10591640081) / 20000000000) - 1
  advanceBracket56 rhs u0 40

def check56_v (v : ℕ) : Bool :=
  let rhs := 25 * P56 v
  let u := findBracket56 v
  decide (u ≥ 57 ∧ u % 2 = 1 ∧ P56 (u - 2) < rhs ∧ rhs < P56 u)

def stepBase56 (n : ℕ) : Bool := check56_v (2 * n + 57)

def checkBlock (stepFn : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepFn (start + k) && checkBlock stepFn start k

theorem base56_ok : checkBlock stepBase56 0 929 = true := by
  decide +kernel

private lemma check56_v_sound {v : ℕ} (hc : check56_v v = true) :
    ∀ m : ℕ, P56 (2 * m + 57) ≠ 25 * P56 v := by
  simp only [check56_v, decide_eq_true_eq] at hc
  rcases hc with ⟨hu57, hu_odd, hlo, hhi⟩
  intro m heq
  set u := findBracket56 v
  set x := 2 * m + 57
  by_cases hxu : x < u
  · have hle : x ≤ u - 2 := by omega
    have hpm : P56 x ≤ P56 (u - 2) := P56_mono (by omega) hle
    omega
  · have hge : u ≤ x := by omega
    have hpm : P56 u ≤ P56 x := P56_mono (by omega) hge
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

private lemma base56_excl : ∀ n < 929, ∀ m : ℕ, P56 (2 * m + 57) ≠ 25 * P56 (2 * n + 57) := by
  intro n hn m
  have hcell := checkBlock_sound base56_ok n hn
  simp only [Nat.zero_add, stepBase56] at hcell
  exact check56_v_sound hcell m

/-! ## 2. Exact 28th-Power Sandwich & Continued-Fraction Lattice Exclusion (662 ≤ v < 1142598578938344598) -/

def checkPair56 (v u : ℤ) : Bool :=
  if v < 662 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1 then true
  else if ¬ (M2_lo * (v * v - 1046) < D2 * (u * u - 1045) ∧
             D2 * (u * u - 1046) < M2_hi * (v * v - 1045)) then true
  else decide (P56 u.toNat ≠ 25 * P56 v.toNat)

def checkRangeA (pk qk pk1 qk1 B A_lo_w : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let A := A_lo_w + (k : ℤ)
    checkPair56 (A * qk + B * qk1) (A * pk + B * pk1) && checkRangeA pk qk pk1 qk1 B A_lo_w k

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
  checkRangeB pk qk pk1 qk1 det 63

def checkChain (lo : ℤ) : List (ℤ × ℤ × ℤ × ℤ × ℤ) → ℤ → Bool
  | [], hi => decide (hi ≤ lo)
  | (pk, qk, pk1, qk1, det) :: rest, hi =>
    decide (qk ≤ lo) && checkWindow pk qk pk1 qk1 det && checkChain qk1 rest hi

def cfWindows56 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (179, 169, 734, 693, -1),
  (734, 693, 913, 862, 1),
  (913, 862, 1647, 1555, -1),
  (1647, 1555, 32206, 30407, 1),
  (32206, 30407, 355913, 336032, -1),
  (355913, 336032, 388119, 366439, 1),
  (388119, 366439, 744032, 702471, -1),
  (744032, 702471, 5596343, 5283736, 1),
  (5596343, 5283736, 79092834, 74674775, -1),
  (79092834, 74674775, 321967679, 303982836, 1),
  (321967679, 303982836, 401060513, 378657611, -1),
  (401060513, 378657611, 2327270244, 2197270891, 1),
  (2327270244, 2197270891, 5055601001, 4773199393, -1),
  (5055601001, 4773199393, 113550492266, 107207657537, 1),
  (113550492266, 107207657537, 118606093267, 111980856930, -1),
  (118606093267, 111980856930, 232156585533, 219188514467, 1),
  (232156585533, 219188514467, 5458207560526, 5153316689671, -1),
  (5458207560526, 5153316689671, 5690364146059, 5372505204138, 1),
  (5690364146059, 5372505204138, 312737871447712, 295268597713123, -1),
  (312737871447712, 295268597713123, 12827943093502251, 12111385011442181, 1),
  (12827943093502251, 12111385011442181, 13140680964949963, 12406653609155304, -1),
  (13140680964949963, 12406653609155304, 25968624058452214, 24518038620597485, 1),
  (25968624058452214, 24518038620597485, 65077929081854391, 61442730850350274, -1),
  (65077929081854391, 61442730850350274, 286280340385869778, 270288962021998581, 1),
  (286280340385869778, 270288962021998581, 1210199290625333503, 1142598578938344598, -1)
]

theorem cf_chain56_ok : checkChain 662 cfWindows56 1142598578938344598 = true := by
  decide +kernel

private lemma P56Z_lt_pow28 {x : ℤ} (hx : 57 ≤ x) : P56Z x < (x ^ 2 - 1045) ^ 28 := by
  set y := x - 57
  have hy0 : 0 ≤ y := by omega
  have heq : (x ^ 2 - 1045) ^ 28 - P56Z x =
      12218976 * y ^ 52 + 36217044864 * y ^ 51 + 52314326173824 * y ^ 50 + 49077027646732800 * y ^ 49 + 33621151750886219520 * y ^ 48 + 17931579661118999715840 * y ^ 47 + 7751444535417770911825920 * y ^ 46 + 2791824710014872022806282240 * y ^ 45 + 854730700242229153890547875840 * y ^ 44 + 225826533568021637128716675809280 * y ^ 43 + 52100156761300280073944070854246400 * y ^ 42 + 10594828135188166865591667489608171520 * y ^ 41 + 1913548226851509426254018825355631656960 * y ^ 40 + 308876504125915802171970469827812264509440 * y ^ 39 + 44789578839054048643355841683739730863718400 * y ^ 38 + 5859921819630949672198636105534646061839155200 * y ^ 37 + 694229120178960284566016329166214842849497710592 * y ^ 36 + 74701923417052091071737335674355274840179541540864 * y ^ 35 + 7319607431752201678421514647737127675259038308761600 * y ^ 34 + 654481382602392931062346686096520879709584508489564160 * y ^ 33 + 53496763949187017290556297516669010611732058858961502208 * y ^ 32 + 4003175888528662904077317067452298067772509873561885736960 * y ^ 31 + 274554351783873791618582072981554866683516728666830969765888 * y ^ 30 + 17273583521182249006709812606812675290390589890804481785856000 * y ^ 29 + 997571012954260749157279423715997522915727874126650288373760000 * y ^ 28 + 52903984624392911052899816779111003965490314329289377561349980160 * y ^ 27 + 2576887732553602727543754600686539699979891213548313238285475381248 * y ^ 26 + 115279104593914457308741849298631753212976335495380306458538961534976 * y ^ 25 + 4735285640785422189303534304177213217049987874119358065343220322140160 * y ^ 24 + 178517709314087153937228163252552293403932855318444678702882447761080320 * y ^ 23 + 6172476294403822396908715316318862467098782270581351662876000440129945600 * y ^ 22 + 195562079819473708251645149610331335801732561142815810091159652415244861440 * y ^ 21 + 5670952820300995027320632491631448130462047136516637123852942162372864245760 * y ^ 20 + 150300320481854701576876020580056622281822754730979787420079443081395185909760 * y ^ 19 + 3634624589445478565868525034268315824287999327597750814019564903302132085555200 * y ^ 18 + 80035369873447771859242734832316534752244323186271763425293791894004076170444800 * y ^ 17 + 1601034063974266505758924685490075483488696062371074967580414225480129885350395904 * y ^ 16 + 29014382639916166940736253258167301483513661990569214798991977033787524687402631168 * y ^ 15 + 474803694280918476255090352234356034519754604616799123787374799288432788292344217600 * y ^ 14 + 6989649728845109539886342937033092660861170260528930620296338182702919785306306641920 * y ^ 13 + 92150889142234672334127866964918572036147212208054987789438989302691002506359829692416 * y ^ 12 + 1082312222276482567462926023537363921393924607750559228848093815910133305498055225638912 * y ^ 11 + 11253166818226223205537065492808216745433701344554440199059931376430002433796326073303040 * y ^ 10 + 102791010782048400071916220283647842437131297191291858795999276389340803183566355693568000 * y ^ 9 + 817206246623237962069326563200147910579076271308043048073125139614077585303971212925337600 * y ^ 8 + 5588878724727883830692901909071661034050988277591376289148587489503248502500891107000320000 * y ^ 7 + 32391054455030219835551257990575892797775100355534789083484846058670362511810142332113649664 * y ^ 6 + 155964271106515178906811706303613526160647248290439085110558683044642573108546770398020108288 * y ^ 5 + 607092443886846605017669838235836211514845896448474176673772472381793990593413527196454092800 * y ^ 4 + 1835551884271730112350762577818657779459450706472492010605886031497522206821442491911577272320 * y ^ 3 + 4045083674544057819518865236148707476995713419334249296606460415141612213529904663781126963200 * y ^ 2 + 5780835621267701925226871209023749956643856685009266581052687007584573151310859359513349193728 * y + 4021862015815596927944176373450108136643130531523483477024804988555265203740198348921122062336 := by
    have hx_eq : x = 57 + y := by omega
    rw [hx_eq]
    dsimp only [P56Z]
    ring
  have hpos : 0 < (x ^ 2 - 1045) ^ 28 - P56Z x := by
    rw [heq]
    positivity
  omega

private lemma pow28_lt_P56Z {x : ℤ} (hx : 662 ≤ x) : (x ^ 2 - 1046) ^ 28 < P56Z x := by
  set y := x - 662
  have hy0 : 0 ≤ y := by omega
  have heq : P56Z x - (x ^ 2 - 1046) ^ 28 =
      28 * y ^ 54 + 1000944 * y ^ 53 + 17546551218 * y ^ 52 + 201042269915760 * y ^ 51 + 1693117668409396788 * y ^ 50 + 11175083564986755813360 * y ^ 49 + 60190874228649161060043435 * y ^ 48 + 272005047113352836401005145440 * y ^ 47 + 1052330081227003728430805341348440 * y ^ 46 + 3539107309512197013580968513939636960 * y ^ 45 + 10470957800546191050678366758103125250660 * y ^ 44 + 27515281847945310799362510979839675883199520 * y ^ 43 + 64718574655660322445062855272423889039474069400 * y ^ 42 + 137130715653092849047319719681079555469010851081120 * y ^ 41 + 263156089320397841656521241820985577293610584476329545 * y ^ 40 + 459428431269232287708852520580300598569119175114901558000 * y ^ 39 + 732486729903670835471251198785703778024906432058778156695820 * y ^ 38 + 1069943203763557409215414327381061866749021437207961239225644720 * y ^ 37 + 1435791403738069499258710155012603950824017677176631513303864860038 * y ^ 36 + 1774195091152709543504643522902406432244615692729188722978554930400656 * y ^ 35 + 2022754685451145427379648344887080968709917394047211041287182133689820380 * y ^ 34 + 2131230484111218020367969629595475443845714555805720178154722101031234700880 * y ^ 33 + 2078031495255563331268509231291666159494174043570293466203481084558853675399707 * y ^ 32 + 1877086887719876614137515371376222870327282114225312859360911888833851796142752320 * y ^ 31 + 1572167543257363042044439059129964662654077359419398481530789057005947463313778995472 * y ^ 30 + 1221713267407884776961689970770771354997397042682017111535894475150604441641030293632832 * y ^ 29 + 881203912203883314354804076406929572530373989760495703616072772039783502526144292114770936 * y ^ 28 + 590079737717338785541187437392016505186147658094080350254628493299447252580736741739896490176 * y ^ 27 + 366837706864218155654856241595351735172505292213528935401746403705407384381785933607797495788048 * y ^ 26 + 211679780814689343702156275962478696852304167008939221366732533408028413191132536482510599983955392 * y ^ 25 + 113331320025374534817703958593842295752844851139800724480203463110680233010948383115462208472564549755 * y ^ 24 + 56262052408728348218712495526270127204178414113268807715806221568300486391656349392752335416472753134000 * y ^ 23 + 25876667417729536588298663652263383306153262657698712710065577332791357936210038862264374505918195202862620 * y ^ 22 + 11014278118960055203875509726425827574916312635528222586246125774334156648445889871942690212003159080198230640 * y ^ 21 + 4332847539424352624484604482729235383753388386946220412743678629931761893632052184671394443086139178629581265670 * y ^ 20 + 1572718173106467967461119911099509170823424940123506653213179473405760647065725080748376511683730382619528473381200 * y ^ 19 + 525702736545956310598282522909573224459028399472779518118809505990687858513714736054215998093939278027075572180863180 * y ^ 18 + 161449220121891917259648515496762220805361640379511347577928017730287465296054755425548863749142295288647471765362040080 * y ^ 17 + 45430962944383897483843652028324883772404292021924826939581631319236297119573276748984400764378780809520338144791661081001 * y ^ 16 + 11675926009350586878117460091546924042789781820433559953077071722427246746986731040522976050080247349922944716209841729913952 * y ^ 15 + 2730282070304108278292998282520806546204956629750830090431739973940086814901766585783470894617164672032982507411936099784715800 * y ^ 14 + 578299913570193298809225358898491622706228336019227226722402961142539370087043006957056797605915254447879739532796375880844762080 * y ^ 13 + 110360132579776289927293076591681792414033949946141195363906983467099165268625458177116602864237296882299437334501674819134465277284 * y ^ 12 + 18854209036279901253700588661474377540367014727619311166621786299640485093954412003112233520057974275800326472099459232962876014305568 * y ^ 11 + 2861389894563478654411700810156774903657483657013070553228445094851268331901704957789343635892117786878800406674989052509917025797067480 * y ^ 10 + 382106465710202114026864880003205872377295595193317343288549000351875577362423787203006574112347873444062751717285583560830013854192204960 * y ^ 9 + 44366889499419215293504978849011226685739658586000684146918304931173740983912028261518348543609244031793783839854045324720305263215265207355 * y ^ 8 + 4411441040632100892072554830603126227742991803919777479303674315592294690407144111852704075637415096092809567258477721139481502447029269825680 * y ^ 7 + 368140005710100727329356363524860423746273061644092859489063440687807962694155557427170822935659062042147365003326650248967270387736172386372372 * y ^ 6 + 25081303252588445364102024828758593237301172538295544594836156428391482101959556658775817306984667966935376644994814996186124264960848539125587664 * y ^ 5 + 1340052307815131464454086740017460855536266171852218210725164892796295320317423032979277472694288484449042368840261359640143419324718630549094582554 * y ^ 4 + 52680894562896355052483098662490888494643864088930511105497477431937766934334082658299338850263277543221984617957272369064814520478998354808313747952 * y ^ 3 + 1356735947827107085510309581146847805575233859647177607635386752032903438210882913976193383913586377765353262334524804320347603517674163423514255503492 * y ^ 2 + 17279203378719000694441567865498548923130852026568242453091032746238299468631945532025479763131277307260797489155512376328689333797837168307984492007216 * y + 5217662339088899148206263868572551305136552716633997977000405711266065314435868897611093150455634923276599603839068437596658831543203938584212453759969 := by
    have hx_eq : x = 662 + y := by omega
    rw [hx_eq]
    dsimp only [P56Z]
    ring
  have hpos : 0 < P56Z x - (x ^ 2 - 1046) ^ 28 := by
    rw [heq]
    positivity
  omega

private lemma quad_and_lin_bounds {u v : ℤ} (hv : 662 ≤ v) (hvu : v < u)
    (hPeq : P56Z u = 25 * P56Z v) :
    M2_lo * (v * v - 1046) < D2 * (u * u - 1045) ∧
    D2 * (u * u - 1046) < M2_hi * (v * v - 1045) ∧
    A_lo * v ^ 2 - 62 * D1 < D1 * u * v ∧
    D1 * u < A_hi * v := by
  have hu_lo_bnd : 662 ≤ u := by omega
  have hM2_lo_pow : M2_lo ^ 28 < 25 * D2 ^ 28 := by dsimp [M2_lo, D2]; norm_num
  have hM2_hi_pow : 25 * D2 ^ 28 < M2_hi ^ 28 := by dsimp [M2_hi, D2]; norm_num
  have hv_lo_pos : 0 < v ^ 2 - 1046 := by nlinarith
  have hv_hi_pos : 0 < v ^ 2 - 1045 := by nlinarith
  have hu_lo_pos : 0 < u ^ 2 - 1046 := by nlinarith
  have hu_hi_pos : 0 < u ^ 2 - 1045 := by nlinarith
  have hD2_pos : 0 < D2 := by dsimp [D2]; norm_num
  have hM2_lo_pos : 0 < M2_lo := by dsimp [M2_lo]; norm_num
  have hM2_hi_pos : 0 < M2_hi := by dsimp [M2_hi]; norm_num
  have hquad_lo : M2_lo * (v ^ 2 - 1046) < D2 * (u ^ 2 - 1045) := by
    have hpow : (M2_lo * (v ^ 2 - 1046)) ^ 28 < (D2 * (u ^ 2 - 1045)) ^ 28 := by
      rw [mul_pow, mul_pow]
      have h1 : (v ^ 2 - 1046) ^ 28 < P56Z v := pow28_lt_P56Z hv
      have h2 : P56Z u < (u ^ 2 - 1045) ^ 28 := P56Z_lt_pow28 (by omega)
      have h3 : 25 * (v ^ 2 - 1046) ^ 28 < (u ^ 2 - 1045) ^ 28 := by linarith only [h1, h2, hPeq]
      have hD2_r_pos : 0 < D2 ^ 28 := pow_pos hD2_pos 28
      have hv_r_pos : 0 < (v ^ 2 - 1046) ^ 28 := pow_pos hv_lo_pos 28
      calc M2_lo ^ 28 * (v ^ 2 - 1046) ^ 28
          < (25 * D2 ^ 28) * (v ^ 2 - 1046) ^ 28 := mul_lt_mul_of_pos_right hM2_lo_pow hv_r_pos
        _ = D2 ^ 28 * (25 * (v ^ 2 - 1046) ^ 28) := by ring
        _ < D2 ^ 28 * (u ^ 2 - 1045) ^ 28 := mul_lt_mul_of_pos_left h3 hD2_r_pos
    exact lt_of_pow_lt_pow_left₀ 28 (mul_nonneg (le_of_lt hD2_pos) (le_of_lt hu_hi_pos)) hpow
  have hquad_hi : D2 * (u ^ 2 - 1046) < M2_hi * (v ^ 2 - 1045) := by
    have hpow : (D2 * (u ^ 2 - 1046)) ^ 28 < (M2_hi * (v ^ 2 - 1045)) ^ 28 := by
      rw [mul_pow, mul_pow]
      have h1 : (u ^ 2 - 1046) ^ 28 < P56Z u := pow28_lt_P56Z hu_lo_bnd
      have h2 : P56Z v < (v ^ 2 - 1045) ^ 28 := P56Z_lt_pow28 (by omega)
      have h3 : (u ^ 2 - 1046) ^ 28 < 25 * (v ^ 2 - 1045) ^ 28 := by linarith only [h1, h2, hPeq]
      have hD2_r_pos : 0 < D2 ^ 28 := pow_pos hD2_pos 28
      have hv_r_pos : 0 < (v ^ 2 - 1045) ^ 28 := pow_pos hv_hi_pos 28
      calc D2 ^ 28 * (u ^ 2 - 1046) ^ 28
          < D2 ^ 28 * (25 * (v ^ 2 - 1045) ^ 28) := mul_lt_mul_of_pos_left h3 hD2_r_pos
        _ = (25 * D2 ^ 28) * (v ^ 2 - 1045) ^ 28 := by ring
        _ < M2_hi ^ 28 * (v ^ 2 - 1045) ^ 28 := mul_lt_mul_of_pos_right hM2_hi_pow hv_r_pos
    exact lt_of_pow_lt_pow_left₀ 28 (mul_nonneg (le_of_lt hM2_hi_pos) (le_of_lt hv_hi_pos)) hpow
  have hlin_hi : D1 * u < A_hi * v := by
    have hc_cmp : 1046 * D2 < 1045 * M2_hi := by dsimp [D2, M2_hi]; norm_num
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
  have hlin_lo : A_lo * v ^ 2 - 62 * D1 < D1 * u * v := by
    have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
    have hA_lo_pos : 0 < A_lo := by dsimp [A_lo]; norm_num
    have hc4 : 0 < D1 ^ 2 * M2_lo - D2 * A_lo ^ 2 := by dsimp [D1, M2_lo, D2, A_lo]; norm_num
    have hc2 : 0 < (D1 ^ 2 * (1045 * D2 - 1046 * M2_lo) + 124 * D1 * D2 * A_lo) * 662 ^ 2 - 3844 * D1 ^ 2 * D2 := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hc2_pos : 0 < D1 ^ 2 * (1045 * D2 - 1046 * M2_lo) + 124 * D1 * D2 * A_lo := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hv_sq_ge : 662 ^ 2 ≤ v ^ 2 := by nlinarith only [hv]
    have hv_sq_pos : 0 < v ^ 2 := by positivity
    have hpoly_pos : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
        (D1 ^ 2 * (1045 * D2 - 1046 * M2_lo) + 124 * D1 * D2 * A_lo) * v ^ 2 - 3844 * D1 ^ 2 * D2 := by
      have hv4_pos : 0 < v ^ 4 := by positivity
      have h1 : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 := mul_pos hc4 hv4_pos
      have h2 : (D1 ^ 2 * (1045 * D2 - 1046 * M2_lo) + 124 * D1 * D2 * A_lo) * 662 ^ 2 ≤
          (D1 ^ 2 * (1045 * D2 - 1046 * M2_lo) + 124 * D1 * D2 * A_lo) * v ^ 2 :=
        mul_le_mul_of_nonneg_left hv_sq_ge (le_of_lt hc2_pos)
      linarith only [h1, h2, hc2]
    have hsq_le : D2 * (A_lo * v ^ 2 - 62 * D1) ^ 2 <
        D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 1046) + 1045 * D2) := by
      have hid : D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 1046) + 1045 * D2) -
          D2 * (A_lo * v ^ 2 - 62 * D1) ^ 2 =
          (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
          (D1 ^ 2 * (1045 * D2 - 1046 * M2_lo) + 124 * D1 * D2 * A_lo) * v ^ 2 - 3844 * D1 ^ 2 * D2 := by
        ring
      linarith only [hid, hpoly_pos]
    have hmul_u2 : M2_lo * (v ^ 2 - 1046) + 1045 * D2 < D2 * u ^ 2 := by linarith only [hquad_lo]
    have hD1v_sq_pos : 0 < D1 ^ 2 * v ^ 2 := mul_pos (pow_pos hD1_pos 2) hv_sq_pos
    have hsq_lt : D2 * (A_lo * v ^ 2 - 62 * D1) ^ 2 < D2 * (D1 * u * v) ^ 2 := by
      calc D2 * (A_lo * v ^ 2 - 62 * D1) ^ 2
          < D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 1046) + 1045 * D2) := hsq_le
        _ < D1 ^ 2 * v ^ 2 * (D2 * u ^ 2) := mul_lt_mul_of_pos_left hmul_u2 hD1v_sq_pos
        _ = D2 * (D1 * u * v) ^ 2 := by ring
    have hsq' : (A_lo * v ^ 2 - 62 * D1) ^ 2 < (D1 * u * v) ^ 2 :=
      lt_of_mul_lt_mul_left hsq_lt (le_of_lt hD2_pos)
    have hrhs_pos : 0 < D1 * u * v := mul_pos (mul_pos hD1_pos (by omega)) (by omega)
    nlinarith only [hsq', hrhs_pos]
  refine ⟨?_, ?_, hlin_lo, hlin_hi⟩
  · simpa [sq] using hquad_lo
  · simpa [sq] using hquad_hi

private lemma checkRangeA_sound {pk qk pk1 qk1 B A_lo_w : ℤ} {k : ℕ}
    (h : checkRangeA pk qk pk1 qk1 B A_lo_w k = true) :
    ∀ t < k, checkPair56 ((A_lo_w + (t : ℤ)) * qk + B * qk1) ((A_lo_w + (t : ℤ)) * pk + B * pk1) = true := by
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
    (hv_ge : (662 : ℤ) ≤ ((2 * n + 57 : ℕ) : ℤ))
    (hv_lo : qk ≤ ((2 * n + 57 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 57 : ℕ) : ℤ) ≤ qk1)
    (hmn : n < m)
    (hmid : P56 (2 * m + 57) = 25 * P56 (2 * n + 57)) : False := by
  simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hqk_pos, hqk_lt, hdet_pm, hdet_eq, herr_lo, herr_hi⟩, hRB⟩
  set u : ℤ := ((2 * m + 57 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 57 : ℕ) : ℤ)
  have hPeq : P56Z u = 25 * P56Z v := by
    have hzm : (P56 (2 * m + 57) : ℤ) = P56Z u := P56_cast (by omega)
    have hzn : (P56 (2 * n + 57) : ℤ) = P56Z v := P56_cast (by omega)
    have hmidz : (P56 (2 * m + 57) : ℤ) = 25 * (P56 (2 * n + 57) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  obtain ⟨hquad_lo, hquad_hi, hlin_lo, hlin_hi⟩ :=
    quad_and_lin_bounds (by omega) (by omega) hPeq
  set b : ℤ := qk * u - pk * v
  have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
  have hv_pos : 0 < v := by omega
  have hb_lo : -62 ≤ b := by
    have hmul : qk * (A_lo * v ^ 2 - 62 * D1) < qk * (D1 * u * v) :=
      mul_lt_mul_of_pos_left hlin_lo hqk_pos
    have h1 : (qk * A_lo - D1 * pk) * v ^ 2 - 62 * D1 * qk < (D1 * v) * b := by
      have hrhs : (D1 * v) * b = qk * (D1 * u * v) - D1 * pk * v ^ 2 := by dsimp [b]; ring
      have hlhs : (qk * A_lo - D1 * pk) * v ^ 2 - 62 * D1 * qk =
          qk * (A_lo * v ^ 2 - 62 * D1) - D1 * pk * v ^ 2 := by ring
      linarith only [hmul, hrhs, hlhs]
    have h2 : -(D1 * v) < (qk * A_lo - D1 * pk) * v ^ 2 := by
      by_cases hneg : qk * A_lo - D1 * pk < 0
      · have hle : (qk * A_lo - D1 * pk) * qk1 ≤ (qk * A_lo - D1 * pk) * v := by
          nlinarith only [hneg, hv_hi]
        have hlt : -D1 < (qk * A_lo - D1 * pk) * v := lt_of_lt_of_le herr_lo hle
        nlinarith only [hlt, hv_pos]
      · have hnn : 0 ≤ (qk * A_lo - D1 * pk) * v ^ 2 := by nlinarith only [hneg, hv_pos]
        nlinarith only [hnn, hD1_pos, hv_pos]
    have h3 : -62 * (D1 * v) ≤ -62 * D1 * qk := by nlinarith only [hv_lo, hD1_pos]
    have h4 : (D1 * v) * (-63) < (D1 * v) * b := by linarith only [h1, h2, h3]
    have h5 : -63 < b := lt_of_mul_lt_mul_left h4 (mul_nonneg (le_of_lt hD1_pos) (le_of_lt hv_pos))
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
  have hj_lt : j < 63 := by omega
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
  dsimp only [checkPair56] at hpair
  have hcond1 : ¬ (v < 662 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1) := by omega
  have hcond2 : ¬ ¬ (M2_lo * (v * v - 1046) < D2 * (u * u - 1045) ∧
      D2 * (u * u - 1046) < M2_hi * (v * v - 1045)) := not_not.mpr ⟨hquad_lo, hquad_hi⟩
  simp only [hcond1, hcond2, ↓reduceIte, decide_eq_true_eq] at hpair
  have hu_toNat : u.toNat = 2 * m + 57 := by dsimp [u]; omega
  have hv_toNat : v.toNat = 2 * n + 57 := by dsimp [v]; omega
  rw [hu_toNat, hv_toNat] at hpair
  exact hpair hmid

private lemma checkChain_sound {lo hi : ℤ} {ws : List (ℤ × ℤ × ℤ × ℤ × ℤ)} {m n : ℕ}
    (hc : checkChain lo ws hi = true)
    (hv_ge : (662 : ℤ) ≤ ((2 * n + 57 : ℕ) : ℤ))
    (hv_lo : lo ≤ ((2 * n + 57 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 57 : ℕ) : ℤ) < hi)
    (hmn : n < m)
    (hmid : P56 (2 * m + 57) = 25 * P56 (2 * n + 57)) : False := by
  induction ws generalizing lo with
  | nil =>
    simp only [checkChain, decide_eq_true_eq] at hc
    omega
  | cons w rest ih =>
    rcases w with ⟨pk, qk, pk1, qk1, det⟩
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hle : ((2 * n + 57 : ℕ) : ℤ) ≤ qk1
    · exact checkWindow_sound hc.1.2 hv_ge (le_trans hc.1.1 hv_lo) hle hmn hmid
    · exact ih hc.2 (by omega)

/-! ## 3. Exact Square Completion, Modular Divisibility, and Level-1 Asymptotic Bound -/

private lemma P56Z_eq (x : ℤ) : P56Z x = Q56Z x ^ 2 + R56Z x := by
  dsimp only [P56Z, Q56Z, R56Z]
  ring

private lemma Q56Z_shift57 (y : ℤ) :
    Q56Z (57 + y) = y ^ 28 + 1596 * y ^ 27 + 1213492 * y ^ 26 + 585010608 * y ^ 25 + 200779202512 * y ^ 24 + 52217510256576 * y ^ 23 + 10695342412716608 * y ^ 22 + 1770162261769676544 * y ^ 21 + 241020054830835526400 * y ^ 20 + 27344515472397268755456 * y ^ 19 + 2608837895008721785945088 * y ^ 18 + 210662923634916093326168064 * y ^ 17 + 14459848644106378982148796416 * y ^ 16 + 845790524589514475218259755008 * y ^ 15 + 42197083383750399185445942509568 * y ^ 14 + 1794617880210450267117192700821504 * y ^ 13 + 64928998950303633378062445156237312 * y ^ 12 + 1991207406018275623407357051792261120 * y ^ 11 + 51486616846600879015368473963457937408 * y ^ 10 + 1114279375938799026996842188289693712384 * y ^ 9 + 19988395518740023618336044133032273117184 * y ^ 8 + 293393522892108673774163615619768372953088 * y ^ 7 + 3464097585920940654015035910059063624335360 * y ^ 6 + 32150122037882923934986615879076274977636352 * y ^ 5 + 227139898674269847835071984818065817622020096 * y ^ 4 + 1165619785440964557235828428085771602927550464 * y ^ 3 + 4034465619352160602310834701400260822119219200 * y ^ 2 + 8237257376953024598007093305946242104978046976 * y + 7194847155867550037983007372162666360547049472 := by
  dsimp only [Q56Z]
  ring

private lemma negR56Z_shift57 (y : ℤ) :
    -R56Z (57 + y) = 21811715746270161990605768406059416902822789120 * y ^ 26 + 32324962735972380070077748777780055849983373475840 * y ^ 25 + 22776867833409042637616174195572252582512423384121344 * y ^ 24 + 10153994410268717758722405143741361241557799104877166592 * y ^ 23 + 3215070026908237460977353616420274481490639474396627992576 * y ^ 22 + 769442565127678489401415765098425641474538470212711311474688 * y ^ 21 + 144619636323359360874487693128389654407240231132006525689659392 * y ^ 20 + 21896828243538917184767634855384786495062125309214040344443748352 * y ^ 19 + 2718191119994530951451531848099400000427333908308494068331321491456 * y ^ 18 + 280101875160607985208458481827291035864998572859594117621533783359488 * y ^ 17 + 24170250560992069541122121974156469349922954189906107742326059465441280 * y ^ 16 + 1756926584376673887359288908392568301139764039281370693157839558670286848 * y ^ 15 + 107977542003153790937944147528522374691482788757518288964315897268751302656 * y ^ 14 + 5620594659652454186140634661580453876784443286498640334080292450456062394368 * y ^ 13 + 247797154143968704827052099701727578958582101947120816720403172780361033711616 * y ^ 12 + 9236903046175545687261491492930383824624149578223989044776258202665353778036736 * y ^ 11 + 290100878720852399754810744540113898733006282321359256047617686704987603864649728 * y ^ 10 + 7634570205466124747777733154681335747076009501094721278196407523880434033154326528 * y ^ 9 + 167050463747703516115425634871462671144248392243887466893860043851502962323534905344 * y ^ 8 + 3006779089079301145736968384614594072581109523992379455471044712696388685819208007680 * y ^ 7 + 43879301122545834210671268056456344780179580283756783599965051105303731928214158704640 * y ^ 6 + 509008811944858603828054748306579189774156252183367105033093954390715891124916222689280 * y ^ 5 + 4564917753575809012764731347472456753231330005184962865751060442987874721766827834212352 * y ^ 4 + 30383706313952248787113369847151657660078231285350047299189861616848343749998486451388416 * y ^ 3 + 140650860758753492425143535225565870455873977979070913702200138998001334544351856087269376 * y ^ 2 + 402262284949363765985576774472264663361547930317212778769063368431770004235165859623993344 * y + 532977994712463097466398115233943243074877151226628137723499829365142524490146964815478784 := by
  dsimp only [R56Z]
  ring

private lemma Q56Z_pos {v : ℤ} (hv : 57 ≤ v) : 0 < Q56Z v := by
  set y := v - 57
  have hy0 : 0 ≤ y := by omega
  have hsh := Q56Z_shift57 y
  rw [show 57 + y = v by omega] at hsh
  rw [hsh]
  positivity

private lemma R56Z_lt_of_lt {v u : ℤ} (hv : 57 ≤ v) (hvu : v < u) : R56Z u < R56Z v := by
  set xlo := v - 57
  set xhi := u - 57
  have hx0 : 0 ≤ xlo := by omega
  have hlt : xlo < xhi := by omega
  have h1 := negR56Z_shift57 xlo
  have h2 := negR56Z_shift57 xhi
  rw [show 57 + xlo = v by omega] at h1
  rw [show 57 + xhi = u by omega] at h2
  have hneg : -R56Z v < -R56Z u := by
    rw [h1, h2]
    have hpow26 : xlo ^ 26 ≤ xhi ^ 26 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 26
    have hm26 : (21811715746270161990605768406059416902822789120 : ℤ) * xlo ^ 26 ≤ (21811715746270161990605768406059416902822789120 : ℤ) * xhi ^ 26 := by linarith only [hpow26]
    have hpow25 : xlo ^ 25 ≤ xhi ^ 25 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 25
    have hm25 : (32324962735972380070077748777780055849983373475840 : ℤ) * xlo ^ 25 ≤ (32324962735972380070077748777780055849983373475840 : ℤ) * xhi ^ 25 := by linarith only [hpow25]
    have hpow24 : xlo ^ 24 ≤ xhi ^ 24 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 24
    have hm24 : (22776867833409042637616174195572252582512423384121344 : ℤ) * xlo ^ 24 ≤ (22776867833409042637616174195572252582512423384121344 : ℤ) * xhi ^ 24 := by linarith only [hpow24]
    have hpow23 : xlo ^ 23 ≤ xhi ^ 23 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 23
    have hm23 : (10153994410268717758722405143741361241557799104877166592 : ℤ) * xlo ^ 23 ≤ (10153994410268717758722405143741361241557799104877166592 : ℤ) * xhi ^ 23 := by linarith only [hpow23]
    have hpow22 : xlo ^ 22 ≤ xhi ^ 22 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 22
    have hm22 : (3215070026908237460977353616420274481490639474396627992576 : ℤ) * xlo ^ 22 ≤ (3215070026908237460977353616420274481490639474396627992576 : ℤ) * xhi ^ 22 := by linarith only [hpow22]
    have hpow21 : xlo ^ 21 ≤ xhi ^ 21 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 21
    have hm21 : (769442565127678489401415765098425641474538470212711311474688 : ℤ) * xlo ^ 21 ≤ (769442565127678489401415765098425641474538470212711311474688 : ℤ) * xhi ^ 21 := by linarith only [hpow21]
    have hpow20 : xlo ^ 20 ≤ xhi ^ 20 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 20
    have hm20 : (144619636323359360874487693128389654407240231132006525689659392 : ℤ) * xlo ^ 20 ≤ (144619636323359360874487693128389654407240231132006525689659392 : ℤ) * xhi ^ 20 := by linarith only [hpow20]
    have hpow19 : xlo ^ 19 ≤ xhi ^ 19 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 19
    have hm19 : (21896828243538917184767634855384786495062125309214040344443748352 : ℤ) * xlo ^ 19 ≤ (21896828243538917184767634855384786495062125309214040344443748352 : ℤ) * xhi ^ 19 := by linarith only [hpow19]
    have hpow18 : xlo ^ 18 ≤ xhi ^ 18 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 18
    have hm18 : (2718191119994530951451531848099400000427333908308494068331321491456 : ℤ) * xlo ^ 18 ≤ (2718191119994530951451531848099400000427333908308494068331321491456 : ℤ) * xhi ^ 18 := by linarith only [hpow18]
    have hpow17 : xlo ^ 17 ≤ xhi ^ 17 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 17
    have hm17 : (280101875160607985208458481827291035864998572859594117621533783359488 : ℤ) * xlo ^ 17 ≤ (280101875160607985208458481827291035864998572859594117621533783359488 : ℤ) * xhi ^ 17 := by linarith only [hpow17]
    have hpow16 : xlo ^ 16 ≤ xhi ^ 16 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 16
    have hm16 : (24170250560992069541122121974156469349922954189906107742326059465441280 : ℤ) * xlo ^ 16 ≤ (24170250560992069541122121974156469349922954189906107742326059465441280 : ℤ) * xhi ^ 16 := by linarith only [hpow16]
    have hpow15 : xlo ^ 15 ≤ xhi ^ 15 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 15
    have hm15 : (1756926584376673887359288908392568301139764039281370693157839558670286848 : ℤ) * xlo ^ 15 ≤ (1756926584376673887359288908392568301139764039281370693157839558670286848 : ℤ) * xhi ^ 15 := by linarith only [hpow15]
    have hpow14 : xlo ^ 14 ≤ xhi ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 14
    have hm14 : (107977542003153790937944147528522374691482788757518288964315897268751302656 : ℤ) * xlo ^ 14 ≤ (107977542003153790937944147528522374691482788757518288964315897268751302656 : ℤ) * xhi ^ 14 := by linarith only [hpow14]
    have hpow13 : xlo ^ 13 ≤ xhi ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 13
    have hm13 : (5620594659652454186140634661580453876784443286498640334080292450456062394368 : ℤ) * xlo ^ 13 ≤ (5620594659652454186140634661580453876784443286498640334080292450456062394368 : ℤ) * xhi ^ 13 := by linarith only [hpow13]
    have hpow12 : xlo ^ 12 ≤ xhi ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 12
    have hm12 : (247797154143968704827052099701727578958582101947120816720403172780361033711616 : ℤ) * xlo ^ 12 ≤ (247797154143968704827052099701727578958582101947120816720403172780361033711616 : ℤ) * xhi ^ 12 := by linarith only [hpow12]
    have hpow11 : xlo ^ 11 ≤ xhi ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 11
    have hm11 : (9236903046175545687261491492930383824624149578223989044776258202665353778036736 : ℤ) * xlo ^ 11 ≤ (9236903046175545687261491492930383824624149578223989044776258202665353778036736 : ℤ) * xhi ^ 11 := by linarith only [hpow11]
    have hpow10 : xlo ^ 10 ≤ xhi ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 10
    have hm10 : (290100878720852399754810744540113898733006282321359256047617686704987603864649728 : ℤ) * xlo ^ 10 ≤ (290100878720852399754810744540113898733006282321359256047617686704987603864649728 : ℤ) * xhi ^ 10 := by linarith only [hpow10]
    have hpow9 : xlo ^ 9 ≤ xhi ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 9
    have hm9 : (7634570205466124747777733154681335747076009501094721278196407523880434033154326528 : ℤ) * xlo ^ 9 ≤ (7634570205466124747777733154681335747076009501094721278196407523880434033154326528 : ℤ) * xhi ^ 9 := by linarith only [hpow9]
    have hpow8 : xlo ^ 8 ≤ xhi ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 8
    have hm8 : (167050463747703516115425634871462671144248392243887466893860043851502962323534905344 : ℤ) * xlo ^ 8 ≤ (167050463747703516115425634871462671144248392243887466893860043851502962323534905344 : ℤ) * xhi ^ 8 := by linarith only [hpow8]
    have hpow7 : xlo ^ 7 ≤ xhi ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 7
    have hm7 : (3006779089079301145736968384614594072581109523992379455471044712696388685819208007680 : ℤ) * xlo ^ 7 ≤ (3006779089079301145736968384614594072581109523992379455471044712696388685819208007680 : ℤ) * xhi ^ 7 := by linarith only [hpow7]
    have hpow6 : xlo ^ 6 ≤ xhi ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 6
    have hm6 : (43879301122545834210671268056456344780179580283756783599965051105303731928214158704640 : ℤ) * xlo ^ 6 ≤ (43879301122545834210671268056456344780179580283756783599965051105303731928214158704640 : ℤ) * xhi ^ 6 := by linarith only [hpow6]
    have hpow5 : xlo ^ 5 ≤ xhi ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 5
    have hm5 : (509008811944858603828054748306579189774156252183367105033093954390715891124916222689280 : ℤ) * xlo ^ 5 ≤ (509008811944858603828054748306579189774156252183367105033093954390715891124916222689280 : ℤ) * xhi ^ 5 := by linarith only [hpow5]
    have hpow4 : xlo ^ 4 ≤ xhi ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 4
    have hm4 : (4564917753575809012764731347472456753231330005184962865751060442987874721766827834212352 : ℤ) * xlo ^ 4 ≤ (4564917753575809012764731347472456753231330005184962865751060442987874721766827834212352 : ℤ) * xhi ^ 4 := by linarith only [hpow4]
    have hpow3 : xlo ^ 3 ≤ xhi ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 3
    have hm3 : (30383706313952248787113369847151657660078231285350047299189861616848343749998486451388416 : ℤ) * xlo ^ 3 ≤ (30383706313952248787113369847151657660078231285350047299189861616848343749998486451388416 : ℤ) * xhi ^ 3 := by linarith only [hpow3]
    have hpow2 : xlo ^ 2 ≤ xhi ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 2
    have hm2 : (140650860758753492425143535225565870455873977979070913702200138998001334544351856087269376 : ℤ) * xlo ^ 2 ≤ (140650860758753492425143535225565870455873977979070913702200138998001334544351856087269376 : ℤ) * xhi ^ 2 := by linarith only [hpow2]
    have hlt1 : (402262284949363765985576774472264663361547930317212778769063368431770004235165859623993344 : ℤ) * xlo < (402262284949363765985576774472264663361547930317212778769063368431770004235165859623993344 : ℤ) * xhi := by linarith only [hlt]
    linarith only [hm26, hm25, hm24, hm23, hm22, hm21, hm20, hm19, hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]
  omega

private lemma negR56_s5_strictMono {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    negR56_s5 a < negR56_s5 b := by
  have hx0 : 0 ≤ a := ha
  dsimp only [negR56_s5]
  have hpow26 : a ^ 26 ≤ b ^ 26 := pow_le_pow_left₀ hx0 (le_of_lt hab) 26
  have hm26 : (21811715746270161990605768406059416902822789120 : ℤ) * a ^ 26 ≤ (21811715746270161990605768406059416902822789120 : ℤ) * b ^ 26 := by linarith only [hpow26]
  have hpow25 : a ^ 25 ≤ b ^ 25 := pow_le_pow_left₀ hx0 (le_of_lt hab) 25
  have hm25 : (258599701887779040560621990222240446799866987806720 : ℤ) * a ^ 25 ≤ (258599701887779040560621990222240446799866987806720 : ℤ) * b ^ 25 := by linarith only [hpow25]
  have hpow24 : a ^ 24 ≤ b ^ 24 := pow_le_pow_left₀ hx0 (le_of_lt hab) 24
  have hm24 : (1457719541338178728807435148516624165280795096583766016 : ℤ) * a ^ 24 ≤ (1457719541338178728807435148516624165280795096583766016 : ℤ) * b ^ 24 := by linarith only [hpow24]
  have hpow23 : a ^ 23 ≤ b ^ 23 := pow_le_pow_left₀ hx0 (le_of_lt hab) 23
  have hm23 : (5198845138057583492465871433595576955677593141697109295104 : ℤ) * a ^ 23 ≤ (5198845138057583492465871433595576955677593141697109295104 : ℤ) * b ^ 23 := by linarith only [hpow23]
  have hpow22 : a ^ 22 ≤ b ^ 22 := pow_le_pow_left₀ hx0 (le_of_lt hab) 22
  have hm22 : (13168926830216140640163240412857444276185659287128588257591296 : ℤ) * a ^ 22 ≤ (13168926830216140640163240412857444276185659287128588257591296 : ℤ) * b ^ 22 := by linarith only [hpow22]
  have hpow21 : a ^ 21 ≤ b ^ 21 := pow_le_pow_left₀ hx0 (le_of_lt hab) 21
  have hm21 : (25213093974103768740705591790745211419837676591930124254402576384 : ℤ) * a ^ 21 ≤ (25213093974103768740705591790745211419837676591930124254402576384 : ℤ) * b ^ 21 := by linarith only [hpow21]
  have hpow20 : a ^ 20 ≤ b ^ 20 := pow_le_pow_left₀ hx0 (le_of_lt hab) 20
  have hm20 : (37911169944350716297081701827448577564931583149868718670390071656448 : ℤ) * a ^ 20 ≤ (37911169944350716297081701827448577564931583149868718670390071656448 : ℤ) * b ^ 20 := by linarith only [hpow20]
  have hpow19 : a ^ 19 ≤ b ^ 19 := pow_le_pow_left₀ hx0 (le_of_lt hab) 19
  have hm19 : (45920977144594127251869814972239915767692526216468843136430895743893504 : ℤ) * a ^ 19 ≤ (45920977144594127251869814972239915767692526216468843136430895743893504 : ℤ) * b ^ 19 := by linarith only [hpow19]
  have hpow18 : a ^ 18 ≤ b ^ 18 := pow_le_pow_left₀ hx0 (le_of_lt hab) 18
  have hm18 : (45603679549430164591187863346442823277569473283815799619113340227599466496 : ℤ) * a ^ 18 ≤ (45603679549430164591187863346442823277569473283815799619113340227599466496 : ℤ) * b ^ 18 := by linarith only [hpow18]
  have hpow17 : a ^ 17 ≤ b ^ 17 := pow_le_pow_left₀ hx0 (le_of_lt hab) 17
  have hm17 : (37594637292596438873336903813188291228566623172457185469327028277754686603264 : ℤ) * a ^ 17 ≤ (37594637292596438873336903813188291228566623172457185469327028277754686603264 : ℤ) * b ^ 17 := by linarith only [hpow17]
  have hpow16 : a ^ 16 ≤ b ^ 16 := pow_le_pow_left₀ hx0 (le_of_lt hab) 16
  have hm16 : (25952608923896647998619310255281248261186367091338226515985705093155384952094720 : ℤ) * a ^ 16 ≤ (25952608923896647998619310255281248261186367091338226515985705093155384952094720 : ℤ) * b ^ 16 := by linarith only [hpow16]
  have hpow15 : a ^ 15 ≤ b ^ 15 := pow_le_pow_left₀ hx0 (le_of_lt hab) 15
  have hm15 : (15091884442741597782930667326723241565683132147740692938331543741007910518197846016 : ℤ) * a ^ 15 ≤ (15091884442741597782930667326723241565683132147740692938331543741007910518197846016 : ℤ) * b ^ 15 := by linarith only [hpow15]
  have hpow14 : a ^ 14 ≤ b ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hab) 14
  have hm14 : (7420160185696189774990260465753645224066826679366680403577831836514921082638687010816 : ℤ) * a ^ 14 ≤ (7420160185696189774990260465753645224066826679366680403577831836514921082638687010816 : ℤ) * b ^ 14 := by linarith only [hpow14]
  have hpow13 : a ^ 13 ≤ b ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hab) 13
  have hm13 : (3089954591651781306318377258006025865424076487306037578667695400041534498399489867382784 : ℤ) * a ^ 13 ≤ (3089954591651781306318377258006025865424076487306037578667695400041534498399489867382784 : ℤ) * b ^ 13 := by linarith only [hpow13]
  have hpow12 : a ^ 12 ≤ b ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hab) 12
  have hm12 : (1089823409244381657988778090810420537680248695187273553075140201498918943604883676477784064 : ℤ) * a ^ 12 ≤ (1089823409244381657988778090810420537680248695187273553075140201498918943604883676477784064 : ℤ) * b ^ 12 := by linarith only [hpow12]
  have hpow11 : a ^ 11 ≤ b ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hab) 11
  have hm11 : (324994633725106148161470052452910806888350694852888385208125920196193767497218655900351332352 : ℤ) * a ^ 11 ≤ (324994633725106148161470052452910806888350694852888385208125920196193767497218655900351332352 : ℤ) * b ^ 11 := by linarith only [hpow11]
  have hpow10 : a ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hab) 10
  have hm10 : (81656138081692769988773843204125475155038556542257133452748926688237699641119460049243045101568 : ℤ) * a ^ 10 ≤ (81656138081692769988773843204125475155038556542257133452748926688237699641119460049243045101568 : ℤ) * b ^ 10 := by linarith only [hpow10]
  have hpow9 : a ^ 9 ≤ b ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hab) 9
  have hm9 : (17191523766235565249035822734440527998635049449363658028135947005987286253139767936242275208658944 : ℤ) * a ^ 9 ≤ (17191523766235565249035822734440527998635049449363658028135947005987286253139767936242275208658944 : ℤ) * b ^ 9 := by linarith only [hpow9]
  have hpow8 : a ^ 8 ≤ b ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hab) 8
  have hm8 : (3009313625144904423602754160240232858907992625252722965063817092056559821265893178230956379913322496 : ℤ) * a ^ 8 ≤ (3009313625144904423602754160240232858907992625252722965063817092056559821265893178230956379913322496 : ℤ) * b ^ 8 := by linarith only [hpow8]
  have hpow7 : a ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hab) 7
  have hm7 : (433322533925214081239974662859265351765083661600423629462494102276287309810482131051658701611949096960 : ℤ) * a ^ 7 ≤ (433322533925214081239974662859265351765083661600423629462494102276287309810482131051658701611949096960 : ℤ) * b ^ 7 := by linarith only [hpow7]
  have hpow6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hab) 6
  have hm6 : (50589389871302452682312116129380011884453121196702980750421267114888825960428515169999651868854861168640 : ℤ) * a ^ 6 ≤ (50589389871302452682312116129380011884453121196702980750421267114888825960428515169999651868854861168640 : ℤ) * b ^ 6 := by linarith only [hpow6]
  have hpow5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hab) 5
  have hm5 : (4694777642604880039030969282340798244334482790537821848862803014853272119826612194729794162155617244938240 : ℤ) * a ^ 5 ≤ (4694777642604880039030969282340798244334482790537821848862803014853272119826612194729794162155617244938240 : ℤ) * b ^ 5 := by linarith only [hpow5]
  have hpow4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hab) 4
  have hm4 : (336831478070984296925418377563757699595295198303192705758106990801779953702617911264013335777395401795043328 : ℤ) * a ^ 4 ≤ (336831478070984296925418377563757699595295198303192705758106990801779953702617911264013335777395401795043328 : ℤ) * b ^ 4 := by linarith only [hpow4]
  have hpow3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hab) 3
  have hm3 : (17935374540295364173882854895383426829549609387812526222129347861411327481958473242907359728895843968527368192 : ℤ) * a ^ 3 ≤ (17935374540295364173882854895383426829549609387812526222129347861411327481958473242907359728895843968527368192 : ℤ) * b ^ 3 := by linarith only [hpow3]
  have hpow2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hab) 2
  have hm2 : (664204910633902928590011246410848843098683468599493358886439189021990381627793721497724624804282846916636573696 : ℤ) * a ^ 2 ≤ (664204910633902928590011246410848843098683468599493358886439189021990381627793721497724624804282846916636573696 : ℤ) * b ^ 2 := by linarith only [hpow2]
  have hlt1 : (15197039454139471891777681216122097079850675156484800845529320749407453254454060055421415437819256302814093115392 : ℤ) * a < (15197039454139471891777681216122097079850675156484800845529320749407453254454060055421415437819256302814093115392 : ℤ) * b := by linarith only [hab]
  linarith only [hm26, hm25, hm24, hm23, hm22, hm21, hm20, hm19, hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]

private lemma negR56_s5_eval (u : ℤ) : -8 ^ 26 * R56Z u = negR56_s5 (8 * u - 456) := by
  dsimp only [R56Z, negR56_s5]
  ring

private lemma Q56Z_2adic (a : ℤ) : ∃ m : ℤ, Q56Z (2 * a + 1) = 268435456 * m + 0 := by
  refine ⟨a ^ 28 + 14 * a ^ 27 - 3563 * a ^ 26 - 47138 * a ^ 25 + 5533157 * a ^ 24 + 68762974 * a ^ 23 - 4932332367 * a ^ 22 - 57175136634 * a ^ 21 + 2798225948595 * a ^ 20 + 30003885607234 * a ^ 19 - 1059075491203177 * a ^ 18 - 10398363580591574 * a ^ 17 + 272709400097412151 * a ^ 16 + 2421322949819194442 * a ^ 15 - 47860692693079119077 * a ^ 14 - 378242713668679409214 * a ^ 13 + 5650195964163362145072 * a ^ 12 + 38931642451365015086280 * a ^ 11 - 436018729998954140083672 * a ^ 10 - 2546279005230662400846224 * a ^ 9 + 20876948966735980359840704 * a ^ 8 + 99229706966451674112446912 * a ^ 7 - 610123613195056610084486240 * a ^ 6 - 2188814228022094876703117632 * a ^ 5 - 17396064965868888400029721344 * a ^ 4 - 31023023062288515920060953344 * a ^ 3 - 18679303301984208464878576231680 * a ^ 2 - 18664173928723890050718583297536 * a - 13752479937002061487583611958842368, ?_⟩
  dsimp only [Q56Z]
  ring

private lemma Q56Z_2401_dvd (x : ℤ) : (2401 : ℤ) ∣ Q56Z x := by
  set q := x / 7
  set r := x % 7
  have hx_eq : x = 7 * q + r := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hr with h | h | h | h | h | h | h
  · refine ⟨191581231380566414401 * q ^ 28 - 57200681940769115156870 * q ^ 26 + 7441808720494061881908787 * q ^ 24 - 555601710113106676348312060 * q ^ 22 + 26392713812534582710289870393 * q ^ 20 - 836183250690524149141524299770 * q ^ 18 + 18018995685055247379767556332739 * q ^ 16 - 264573977953146699259575614214600 * q ^ 14 + 2612479652732910992513687238422235 * q ^ 12 - 16857011568862060609274647334413850 * q ^ 10 + 67509496056199237662288581254306897 * q ^ 8 - 162516013118647249057568788459983740 * q ^ 6 - 244046080548859854421116087426126421 * q ^ 4 - 25551705703862422382538483965377202470 * q ^ 2 - 1537026631447626373607727125516041737799, ?_⟩
    rw [hx_eq, h]; dsimp only [Q56Z]; ring
  · refine ⟨191581231380566414401 * q ^ 28 + 766324925522265657604 * q ^ 27 - 55722769584404745674348 * q ^ 26 - 210629879529262732175728 * q ^ 25 + 7064050188967934825874512 * q ^ 24 + 25082301864337235597033024 * q ^ 23 - 514040134133544394892978112 * q ^ 22 - 1702487222074394669189278464 * q ^ 21 + 23806271658934664165289112320 * q ^ 20 + 72931989738310089975668562944 * q ^ 19 - 735528380439431959686391063552 * q ^ 18 - 2063333697895847519237141745664 * q ^ 17 + 15460962833042222935483102621696 * q ^ 16 + 39221220328383612394566143229952 * q ^ 15 - 221502850429583437627002473234432 * q ^ 14 - 500152985780204899153147818737664 * q ^ 13 + 2134655326250920460764657134600192 * q ^ 12 + 4202414947608100683015820416122880 * q ^ 11 - 13447244694328955535806674273042432 * q ^ 10 - 22437068139875135898791437542621184 * q ^ 9 + 52560453403025697767662582816047104 * q ^ 8 + 71378223999469065015015329373356032 * q ^ 7 - 125393151654605457275286247744471040 * q ^ 6 - 128527731805899784816295503349153792 * q ^ 5 - 291857539482414968367193041408098304 * q ^ 4 - 148708559682570253117228956405202944 * q ^ 3 - 25582588263420595428922145894805012480 * q ^ 2 - 7303390728017943037694615211586093056 * q - 1537548197842565451211805586963308740608, ?_⟩
    rw [hx_eq, h]; dsimp only [Q56Z]; ring
  · refine ⟨191581231380566414401 * q ^ 28 + 1532649851044531315208 * q ^ 27 - 51289032515311637226782 * q ^ 26 - 410280981554104433909864 * q ^ 25 + 5950379554218876926417387 * q ^ 24 + 47596665180871683688283248 * q ^ 23 - 393592567036699862048878668 * q ^ 22 - 3148176895110340441805824752 * q ^ 21 + 16435473611657141253316624905 * q ^ 20 + 131455607714752510765693202008 * q ^ 19 - 453369509135386592189833606018 * q ^ 18 - 3626076530076555405577852263992 * q ^ 17 + 8405057880331748235001581206251 * q ^ 16 + 67222739167990102196820725926304 * q ^ 15 - 104563744965463464868562769228968 * q ^ 14 - 836272082491396114025991012530592 * q ^ 13 + 857314405265909823314622268509627 * q ^ 12 + 6856669466821736517734439819795000 * q ^ 11 - 4469577472210568364265718387022658 * q ^ 10 - 35734707514644770634281038390157912 * q ^ 9 + 13781329514471446377979993685466329 * q ^ 8 + 110928374654431228820578996886526704 * q ^ 7 - 30520187571999789474469129262312780 * q ^ 6 - 198196256962140161333487297458586736 * q ^ 5 - 413423207134900021265887138988429829 * q ^ 4 - 347828220329203144608216259440806808 * q ^ 3 - 25686488090929322921449616370497165790 * q ^ 2 - 14625517552458537666031601518564687368 * q - 1539114196740389881131975608998469182383, ?_⟩
    rw [hx_eq, h]; dsimp only [Q56Z]; ring
  · refine ⟨191581231380566414401 * q ^ 28 + 2298974776566796972812 * q ^ 27 - 43899470733489789814172 * q ^ 26 - 587974528570104074760816 * q ^ 25 + 4159611695734857989474512 * q ^ 24 + 65109585412058773467252672 * q ^ 23 - 206749635474104370661467328 * q ^ 22 - 4106673679683449421421932288 * q ^ 21 + 5406128067232338353321173760 * q ^ 20 + 163344695715317602357828948992 * q ^ 19 - 46136551044150909777664488448 * q ^ 18 - 4286926343060517458553312595968 * q ^ 17 - 1416260524246025682377660043264 * q ^ 16 + 75517361936347786538628756750336 * q ^ 15 + 52398166090578331038692412997632 * q ^ 14 - 891422038533483458442558959321088 * q ^ 13 - 795806137208988133213375753617408 * q ^ 12 + 6924181316370389119855091656949760 * q ^ 11 + 6731539868750819952879846704545792 * q ^ 10 - 34132205793230063678034101862924288 * q ^ 9 - 32859028088644869952534381724696576 * q ^ 8 + 99830936676483617761950611722469376 * q ^ 7 + 79334375106739722338371224626790400 * q ^ 6 - 176480420253952495967235253274148864 * q ^ 5 - 552886937487090685066805278098325504 * q ^ 4 - 624660886494448599838084815894085632 * q ^ 3 - 25892009271171227348902589368662753280 * q ^ 2 - 21991047972128348341176840151401234432 * q - 1541728968613492658391246250172521381888, ?_⟩
    rw [hx_eq, h]; dsimp only [Q56Z]; ring
  · refine ⟨191581231380566414401 * q ^ 28 + 3065299702089062630416 * q ^ 27 - 33554084238939203436518 * q ^ 26 - 732731743072840624286992 * q ^ 25 + 1789771412662494358274387 * q ^ 24 + 75456426040870367526012896 * q ^ 23 + 26407135715008730261011908 * q ^ 22 - 4398998418675197392515494496 * q ^ 21 - 7535924771527062391174604295 * q ^ 20 + 160512209565678527599231707056 * q ^ 19 + 401771189253282683260850185958 * q ^ 18 - 3828058843446498720465164412976 * q ^ 17 - 11504140012647427036794601318109 * q ^ 16 + 60538775477322683170048592826688 * q ^ 15 + 202309230968199442402910991197368 * q ^ 14 - 631349969302279635281248192942656 * q ^ 13 - 2256466345003846647567597916313253 * q ^ 12 + 4238664046678001599811619169837680 * q ^ 11 + 15832350026639201401781770467989318 * q ^ 10 - 17510152074879203219571942955797616 * q ^ 9 - 67460797584191570406954745713697231 * q ^ 8 + 40457574117843395344054088574593248 * q ^ 7 + 152800845860574115937618663395922500 * q ^ 6 - 72723612995745566549348851961415008 * q ^ 5 - 645670684855067239448058317955835029 * q ^ 4 - 970664199736253965613243425708904496 * q ^ 3 - 26231955603319747231554658871334015750 * q ^ 2 - 29433790735113977138603533226464728144 * q - 1545401016401451310372815895306943531943, ?_⟩
    rw [hx_eq, h]; dsimp only [Q56Z]; ring
  · refine ⟨191581231380566414401 * q ^ 28 + 3831624627611328288020 * q ^ 27 - 20252873031659878093820 * q ^ 26 - 833573847557893052046800 * q ^ 25 - 1021906576192951086663088 * q ^ 24 + 76875852581052978554489920 * q ^ 23 + 279309602873682244148792640 * q ^ 22 - 3919825636120209862461676800 * q ^ 21 - 20213285338790952627393791232 * q ^ 20 + 120528392684569051930961382400 * q ^ 19 + 791402047426378865236476308480 * q ^ 18 - 2270683289205759617692011622400 * q ^ 17 - 19113379094915557607512282075136 * q ^ 16 + 24824749621216647412971767644160 * q ^ 15 + 296892614913871267057222319718400 * q ^ 14 - 119341435601884989425638465536000 * q ^ 13 - 2983006482229860998627673455984640 * q ^ 12 - 388832375686412747652680201011200 * q ^ 11 + 19021645470408280676035801540198400 * q ^ 10 + 8256365906824338291341220904960000 * q ^ 9 - 73902868522719588789310315433033728 * q ^ 8 - 43498127164422310031899326844764160 * q ^ 7 + 151903535659889245763491050406543360 * q ^ 6 + 63906324019474190835345604896358400 * q ^ 5 - 648780333663562831548878180944183296 * q ^ 4 - 1345195861933145981821902352086466560 * q ^ 3 - 26728148018114177913728870750953144320 * q ^ 2 - 36995688467706933460941300286724505600 * q - 1550144291515378883493363233675934695424, ?_⟩
    rw [hx_eq, h]; dsimp only [Q56Z]; ring
  · refine ⟨191581231380566414401 * q ^ 28 + 4597949553133593945624 * q ^ 27 - 3995837111651813786078 * q ^ 26 - 879522064520840327598648 * q ^ 25 - 4098977632367568927526613 * q ^ 24 + 68144266587385986039748944 * q ^ 23 + 520448994645204618912361268 * q ^ 22 - 2655556325286773145371235024 * q ^ 21 - 30266279638598989617215876215 * q ^ 20 + 47510607163539164753475079944 * q ^ 19 + 1025976381695097102265555109438 * q ^ 18 + 108520874686254016827012689496 * q ^ 17 - 21861616280582973688942265156949 * q ^ 16 - 23108343823620310099332314258208 * q ^ 15 + 299863395150877001728107963207768 * q ^ 14 + 494612551991670646049692033034016 * q ^ 13 - 2635530301839445312666991314547013 * q ^ 12 - 5368521143685052813455269113071960 * q ^ 11 + 14420051504159275465327455805134718 * q ^ 10 + 33081009999159375532106025878465016 * q ^ 9 - 46622129656481993125309244174430311 * q ^ 8 - 115432336110819974089589584212253488 * q ^ 7 + 69826657770704294495238672012384820 * q ^ 6 + 164115602791688604221421533982533808 * q ^ 5 - 563129626968218049630589390436637829 * q ^ 4 - 1694899709819616368697497707442589384 * q ^ 3 - 27381362290829663354324224734806020510 * q ^ 2 - 44722043045939529530916049880071717656 * q - 1555979049314660870532104759130006599023, ?_⟩
    rw [hx_eq, h]; dsimp only [Q56Z]; ring

private lemma Q56Z_diff_644513529856_dvd (a b : ℤ) :
    (644513529856 : ℤ) ∣ 5 * Q56Z (2 * b + 1) - Q56Z (2 * a + 1) := by
  obtain ⟨ka, hka⟩ := Q56Z_2adic a
  obtain ⟨kb, hkb⟩ := Q56Z_2adic b
  obtain ⟨q2401a, hq2401a⟩ := Q56Z_2401_dvd (2 * a + 1)
  obtain ⟨q2401b, hq2401b⟩ := Q56Z_2401_dvd (2 * b + 1)
  set Z := 5 * Q56Z (2 * b + 1) - Q56Z (2 * a + 1)
  have h_268435456 : Z = 268435456 * (5 * kb - ka + 0) := by linarith only [hka, hkb]
  have h_2401 : Z = 2401 * (5 * q2401b - q2401a) := by linarith only [hq2401a, hq2401b]
  refine ⟨(-815) * (5 * q2401b - q2401a) + (91118241) * (5 * kb - ka + 0), ?_⟩
  calc Z = ((-815) * 268435456 + (91118241) * 2401) * Z := by ring
    _ = (-815) * 268435456 * Z + (91118241) * 2401 * Z := by ring
    _ = (-815) * 268435456 * (2401 * (5 * q2401b - q2401a)) + (91118241) * 2401 * (268435456 * (5 * kb - ka + 0)) := by
        rw [← h_2401, ← h_268435456]
    _ = 644513529856 * ((-815) * (5 * q2401b - q2401a) + (91118241) * (5 * kb - ka + 0)) := by ring

private lemma P56Z_prod_scaled5 (u : ℤ) :
    8 ^ 56 * P56Z u =
      ∏ j ∈ Finset.Icc (1 : ℕ) 28, ((8 * u) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2) := by
  have hIcc : Finset.Icc (1 : ℕ) 28 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  dsimp only [P56Z]
  ring

private lemma P56Z_hom65_gt {v : ℤ} (hv : 1142598578938344598 ≤ v) :
    25 * 8 ^ 56 * P56Z v <
      ∏ j ∈ Finset.Icc (1 : ℕ) 28, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2) := by
  set y := v - 1142598578938344598
  have hy0 : 0 ≤ y := by omega
  have hprod : (∏ j ∈ Finset.Icc (1 : ℕ) 28, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 8 ^ 56 * P56Z v = 264539134516423055100844356334387323460282755324687041 * y ^ 56 + 16926674193634495821312394154277674136357854369950482611773797061925453008 * y ^ 55 + 531860831694475933894239016857969132729292046726471868902000273792031059480975784949058789520 * y ^ 54 + 10938661748767336874959407277164560939444729584960595288202171225144655840606718038635953709445113545530058516160 * y ^ 53 + 165605116647581421489118563184499580822835244476401864164639920362337453410948138417279622894020898751280829913238043213873017945504 * y ^ 52 + 1967889777843031389777075457629873989583658374025770939981211401163496545682626725504226421539456386652980205162168642057069120312639998790630674024192 * y ^ 51 + 19112318541201309683170169387140926742599137654574642374546879615661862290201626882839624730888330110189426199751313009973471266268216087919834262375359177175200705342720 * y ^ 50 + 155983628609954226529423967467815520345289858742625172544718634493665897866099934522150185127889995555689702580898175569976585366301388899166424869041951263550457536061384380142355298534400 * y ^ 49 + 1091638368372703793356215799508859859163611633663755069328090789415014688678315254068596212486043780941554550259082170101751315631559545417274675987068833038251034609044655277701756434605554916916283319950080 * y ^ 48 + 6652290391558530635925752934025971440044509883679580560351898091117135112664725490848343913676123883102434523718141011850429038943444921037833294752155956940368909378340465024232042199859367231426749068680390705582329346416640 * y ^ 47 + 35724218475975910989634929283468433890369078950077070992163526685939020824996248657368278168144509266700194524398798499648055869717478996933260379717404072536797635356405910343353730667192075039772737384520256807335881905453143604137209065267200 * y ^ 46 + 170695299832665400204627332955365491682296503267828119464219985062765479143570631269596012251844470298764697076888993016384496766158896947822949711351342580861211487548080636584873286498782129200449558561442595650125539693962644631906846978719660117712793158451200 * y ^ 45 + 731385776325968012720924932043449786162423357393465393975015052691149832110171784891587157525510816241108924054623734467631251550643903892637194207056098506831530661541069550572069053228039413516583532382353434201741023260978502003875396178708369518619759176030368112245872837672960 * y ^ 44 + 2828456564782602796571432064801766710519523801830801777894518109877181347260627974947613740417373989752166761689698544328931286573036237333677947721719437612075738769739194350025647860605403510990349128169330127180987854903359717820269353896309234772350988742560908798596955343655385534427645524705280 * y ^ 43 + 9926213529636118016281254217283551663070904221975763267098317520580403602269457950447212119478435487432299772219630463777954935087406506828230428643942975863876741690527505618716350062582372621211853591093989224717311719903473428681139454695892651570799406104930900363006677544592104221603173257054787830697692086272000 * y ^ 42 + 31756696924962234811520777256379499205726674930037225761096604380809280845343249171474352932960302317347570908017484830387173027757308713921970257632419897375346327558094008644127427027770045153660433494534446494066254708814256012271517788779698021169709306587538998458940299140848109051389872922565003062155322306541497365621087390924800 * y ^ 41 + 92980714244233714723593610156229552593314571602111957419403531734512862695488827231150746663757591944474803289557394547194171769971154401487604134335840420123524855691018453781820837492080006171699828292660114500721591596534193725156739277300983463993243234087755288383523861830855280740260212930463816120394419503791823195012610784734494201740473827655680 * y ^ 40 + 249975604621491148404927249117062005904119237176443714131594256188719096688165986118088723495123040922498407949260007105810026473127084910522426210091174689664803781390531535676230735452210673620796226750300181608970862478191396840416331556163284071784457325614058800433878583309464679989891083368187242142009036557190121923022075932876941140125122283951705039108366050263040 * y ^ 39 + 618847169654500090710069943164570856092829108023136087726559692267359371371103661383205851301232424355699237827756150966628449674502505649432965029742734051918820332265160547954576722672389927924716228275181299113393377495823811029659482001382734563424270270953370924202837819236574523749556398680423566082883029718755654157820142846004622365761207120881645870575097832263688580806290885836800 * y ^ 38 + 1414187793254496907158173227697366901082081976883987216074293393032497017213815079240599549425247743171878997009811476237694198149333737651727766243428193904190940028864387941354059178287596791816292411223255722506812076105370726245416211563737552926847376919011721746612073229671751909412505659039950150615218257314090886879937144377237493501263596135559700228921458881629702894683270273128144716776802982297600 * y ^ 37 + 2989320581410402023977115811705882231288185266441550524284835217945119398707754243897750938012976418734388123168020892271870528404401838853348410791621652634028055995171691932791081099382609852762801133012091869459541086747049117275838471981487015758574721073188957802169473175528624932756977950843137092888300400664089355197829305800373439828604431184605086535977147014073895625052196105338917260744403317995169196626779316420608 * y ^ 36 + 5855303054246865267876418956349112761881162119108879614655034975788478789843443386338689433234745656641254904004956163151711135180050841818467670725158199587686561731559063967130926836079532301897048279664195393273345216362938261061290218320472666500408905183808110985861207284049068383352845287049446377703221883542154649309992196203414311072763711975787496619093845148409214163564806894700820866723168009437415257722905860544965402475748449583104 * y ^ 35 + 10643596964375163578743278757412908092094551899712655852257910094805937087081292980003218936233137185978877355207016338440432577296001792648735225672380471834087264064295615240628312199880431858573219164723126109141140130706342373365128277347652538105734384638243981426825464607268801758458722002698430540837419020644102391807074220798025909315050204492957688148907122399329115538328939505266357028304064749088077336609519436479849894606949784942067772837257711452160 * y ^ 34 + 17977660784946798672417531036598333140565222387217703836677303847168909423791254532343083909353235728665626562609109698634115060234322451292438549204162061979036787329360101407841591310712983467028082074130398981141141030995748945231995427255975053030982391010307692862600756962206330817396213051977301597171748831326796329783641099794310835057895167911067030243197219746134934467105141482854991324275461159028746272835766392799581797544701437278288307673355087830554355599750652231680 * y ^ 33 + 28244218290084248170108262174973932072063054902513311244432683082032272666711839387661553859333796131348336373921228222297836211157026847792082465551151873352256000654266673633577938647834266819442274446253646190082961540197847862287529047630216332761699675337198444172422075657649929362731141651825988151535432499017624250693469714428608136641264051610367680592963433484561106710051122717588196376629055112463638313705111135256810991247160586656348740573301723692806988033415791601607593798680583340032 * y ^ 32 + 41307908712287568789245636739185748527415979588083970603805825203861583643586045270369317552651379900669213705761316090358475157413841196930941796304240558753578566453522534958422131755629516452327300733127619726504184602393229963600665135933775693963249514470567520555130793694302975877924533718274916325530940043790102549656242342476202232696028818998910799141664840612316832879320738733486089582880746297887709191777526305203539875501395607169157475445898229375387823255995613529858148517592257692734467439819946459136 * y ^ 31 + 56274965061569763339852465439694112555479182715435359805096707063767417066218455764244161048805974622974649630970016739617255650420588310978472481655207655110122776347668669820976428270624433545873604842522923193790547872491849882251119133079218922949170969186698098481671605828093786815295501242577097027253243151747725096892208122479632012704304500022748348799281111778354456284663873371765813930936509932445241803220605749238612873240225826988250287888204058067985034535430087687335288757486497375919222925120702591882641982493147791360 * y ^ 30 + 71444105676838448342305202856975130866384608692119790119822094114019765335381263376547732226394604036502504145052619551983266895474884173173587916681281217237135039757539025011386031860455289382849507614792354871849178251861166662308800241928390291518507682607843177645770696466474684783094044309631577471006405769815858039239244863520451803655136346516014861960182835107279581058637534377468403180425256513238828001900893963558317173698179000312209343508667133745146873377698635731350557385424102428638457887182277800894788517556371599420978694786226585600 * y ^ 29 + 84547359820586405276462833523767061584137385841895734310734375263058047608193333672491043126194972757595495487721958334811664374750294484019585332972486571344930329581756030897635723843217141506974775667824571004402388079238935957248652978208582331137564283477627258627504543365185541136630134160734391439999524664763337877285660460553473417088629051406845805430071345910381141382014135021489453073951545985837097372449319924403978834274049210459020608023017951150154071554009483513923457211835505447644187107835684979405978978394760334085113137152879508722011998076293611520 * y ^ 28 + 93272531350060198773074956036220934537524327963141400707518993990565596231317430161307399675029706850259654363525369964316854062490350993420070104805222452739515370840945496455035429367519997294107089685048653295834998942606059595489019806797760017192628248570055591136373452132825024129339779822938749648469786848670217854210287503389800736947444315284665754901323203655369908938764161031692760268668913492612404242491852847777542861882527442608039509007445954813279248909536617646978565479155834168957625369875087537241924998947145268864054888056802006941156014642984894050396118639087452160 * y ^ 27 + 95915755597104881339964681553127670543073176985472062268996098668740934484104409589500923007217552681786065205087757090806036502172264107483578500598293383026396469738588795165833605788267714493632058049073290645289066665024804590085661352161566761977240014814879770445594193327405052584035186660937262331364558782198645717130001353296830078316823167735317346198365121525582593266222266094115095743431117971343265920453350503289785919344341436074834539701786932577502029125898864845395858543782363089212834954703361743826614322739376871164093004065442021735885046169189586467893715614568480449709086755048652800 * y ^ 26 + 91916882487719027291996266080578922614627324653378413275183807897439748562722252741940089440566234610403996605881214017522128855631197827573295545727523507119076480534701594826417531173099136001589154582539759778716044293580536395229672682959793489429838713331073190329845609017464840205743830671284921861776059571658974845563159485334751039101287072712135176161512328819251788868519326592137541368721656674617831677258811757224389138085453293728682858057483270664731557651843804277347038141753972667318164622874624726985629127502115533251133280490365631046511206289088788532282109341632836392957930955884701078349089841401036800 * y ^ 25 + 82050077586648885308382871098623701736571771578183903504924637817996811881805344041834593521177153939173180653947678027036260349099741846667871448365847105337938341994312941472312514733020774599947461258842433582394375748030441619493707391506621011914725002120335344195870353694754931582453767658551434033345707601909859649614569283252869654554711656148075945703909803604060048518725889742091120583830908539952509586091954600311185629691302583641020130319382554527081029323420841049205818516434583661059680104047917633633492423802276057083593869503796148464353696305443626591018211172115155351806962189687402689536307150358051995274862660723671040 * y ^ 24 + 68182037856207952878222704326318062835799591100184051487770684578942832374430506738657415105464462471471468545954962305073028703730393519842215091270790280335285021699090224993301102075499791335200675627875527753988587956684002023584029070414437568852660566907738290628758279393823196761521616753328269379615566495241989418307210762297409574323467015752898749910808710738555891538992410768219705595498232087120085232721669593934061997677346596847008151747375134750653620989433509331516600614762494958403639677206365530084424692184480131468976398713438540750054214778480304818606671419863326229652732418965337776676175247136753589313544160693934579247885765543198720 * y ^ 23 + 52700237940098332755320810500151119583926967864715630412540638643377778856935497893208258462709097470913256532036161031004237837158954848803962393359120678758122686364404968223827139624421221304289694773602605377061314358113950048845729801479587499129220987469818474560286481951705105614657250007073189424963229656880537713749584346216023607581548140187593693804838235706155153208505183737593676876836666978189215290971205826579092019342267184009035882892918587747607132260905765842750747708348361756997845369673516951249824303918413050319244473175940745445059759683113993455150161441229241372174540033169644986814669143976334150249551730758350884042027089777663487307121866833920000 * y ^ 22 + 37849564958900506598792530260083450451137550130608659011248440325992714515586425723268183371949890113357431150770559384197659448847223345433823512468150633355837540497831932137450550706011853679392552209812190544919465849728694781412055546556612162777184501498653093535536861270520257415444816514361151237366195459408096426544361458747580604086504417419509055327174549717024318607634962360201237624296008097172412773223449787216915906320249509285191395928170737320562208446563091027849083981835482327840291432939482774459453549249123615445679161112548740871522442484290532565554384981553195702049915802196041643412002578962853542070885510779601937177455867591589812478435815177560988068431290118963200 * y ^ 21 + 25227334495693331224471700654202949373356996864585157732291325617470975467960556054909178740876300049620221555772618412285577383313491641430017840756938716920532728383808390211160331950434723420144712755092507731978415255969386380898180263297939497659894242908035443245991979393182805720457560614973479753370257534735503184683452055066816499102897709019551271199215239435747575746491488574821752132750194136091020256836884412945483197083588577140534921607290552995938900162316088850772562478628666105238966532439862919053733823707221954922715951101132262419193236497745100855483559097941587683275428273490062617059033345293170460337650211380373149526721690672356840618213961735412190594837336607208002367072898876702720 * y ^ 20 + 15580927862260259690344462479914428956644154496870259120898653318607426165924812981201867085171469400305308835513400922488756074958682891093250705839018901740664681046525344696275036779111818640761666709336874998718442395168333264582202271232388194669188887261209053402172198298084437684540917572044782534342659881420594083634066143606837027657520281547169108993450410313893788989498682932013195297678571418120224745127302429983222652487570494811914514807080019003122361499666378488648179131282124558241438351265614289001902808319699007562372657671286053530449482189398976108643952902927666698655603485124713017210213933334809074671418999007678848538904532166166096634559270420920965710954551796814477618130104698725527997609144389468160 * y ^ 19 + 8901373016979716039738952955118225855747388879181052302531913076937351740375433412672237728416717054520949177730550469429245580075281646629172994362754370893958045231705023396307883458937291301920298892075606043454619244472216084182704170255372299597776610412951657446616286297022026876510678605690010188972765380287230784974501196415202141860079020088198574277917683098095330886204271466095709246813738861554169697644683235317501673236382157655905806491647494501501795267415550472362786015836913275982749231002371469435879971860069923893495078601579998603108008220947493248557124999933019328969017648094078691637926419263567536443317117299347689141552778902646372114008697229485128026334133760804161458726237814877261271037759075958334034368196195123200 * y ^ 18 + 4694167458369760932514799058087682208211703718636158256668732528304312129384948000126027857623102919751995184365609504333022331518150020128393549234620058083634483774683672325609289925382197526492337679198078143342331611568006553815667770802365159045495530515256852670043378711910024097281513282591058223125567655695170806878265056080432837646119978703399051233518186663642314655534842980526154648950293762259204201317063667146051427909296094251032810585605540439511253352877769204827201767100760492168200090019795631732120072978052199228050927270371925765161535881209084446306479693788696559273830683768491224738583963505167586527854336671487058615307488366275749520177064489246026208487274466637607201626545488744017702557931952832080979936263694378185764088582661734400 * y ^ 17 + 2279508353573561629453007830753956457520985489389744722581141091627332910410784797064595110570764644818293409053451098243332150535355499647884356839270686365256124237187115172031629771283495221454297014639752370204499133554228504081789092633625346521804262447012923482434525194941204612571370647022701451137696074370727908332774684484790789073187609627042972129817600630660681043179409982688002831370070446737637300568017157072819847622356548420787507087521650439843450737230437635167207430814196229683785972924732062847883205105817879317214206689736984341728516980556014489950428097988315861711118948943965001182980791537938726779249824092975375616864979918745041634701109023718184022417842113188109526537584903061439891955435332026648907273431897124320689376149836323528878490420590411776 * y ^ 16 + 1016414831403409594489754230579372379446155334191117031006782983740649818213369491028386717487587571403854714531558723304708039274148165999930715479043930849694275270458732373959668734886259428755017330120855246505508601053179890641041148152806856893493594859608942072267113795464739989262909967407564385111331601455243042924446700963856750889927624510245768696353850375132783489482704754921449876814176245830369841493671103285008988592429429303008040559519356076682046513568880952422534896600980309382537647673148548436420424577762014317623815194387376148011681570528149950992524726830793369051096656515191019374790603857446283563205441037114284634089609350616155723033478262768119479290756430689703164733142031341183661673708744040481056188625148103403733203933264341802320194367017951819299209500885516288 * y ^ 15 + 414769336419068897639292846857252108253429138702816813853121166701794477382818614582159864209556659910356795718590234552414837600383686179390947246575198266560849965687105953767164825942261574872087538219918938540687851705278967369940495630626089384463775197869763941630400218630104065614861133452262710721188231467206305850582408355917124235106770462939971043598222199866854442818542891974420822689783473426073638208948671965400449589401465022672612572937314452271571982547702001926021772991324836915810701472313936442891337369866053286914575454342137691070818879684419629969884111089847143575106979313512813970387373300545069353973860080000229787172179076732752310712073013363761636192026322177249232673157291827079809875957906076802026733102273753471023084174147652425703469202179602710863228703953289089123744081059512320 * y ^ 14 + 154297859565460376995392125406520575615886538023990517176509626779045209554344973614407733546545876521090237737800790825966927276530089579647023666407081634274325857195483590661006395142669814461364408381553523075587325231633372493619530248439548115980852866473235170415405816818774217166131019450412642848888533795856443859260419910815208045875753802245435501764516030369344089632181140475953779499003390923704498527376332932637070684114551986320738948293154925239793096877312950744742673945663884222687217656039698668803847722942623212849707805260110091328306479092802439686978357038441732033130488151372272935760898291931311019215386552127198113885452884225694108095197587855672644764733724949885601665755000387296339024891389567252056143521646268435168688254923425515599030266362120265210140626779219295267841096077697974247879962955612160 * y ^ 13 + 52088788544213698631690619393664765261488145983150719302381366670244011571711321517652598236533306031121229074613060797599681079711462062835448353330714703424508515663245662199570420018977940931880510864126271313904971216936374588906289977952484568177749632803912084910167041282017052985513790567263383413322487466949260740195199092252211271187567391873105382973615644046255459183330416889108128495440161607731569678451042899684825718171280132179689929071876898235739403744380111519505026976498533955177338690861193866666072626026450433134057150583099269369627691908105406056063899307180042271531758067102238843077792485160602054882843286569657085288053183008637432312217663316592373066336225682260272520401269618478748460863451648979337022476531557601438297211956013186403384266932561708219480143863845325657108470584318038449196187065108952475706288100081664 * y ^ 12 + 15871086871796932141737988193009983328472812450758690051522556603944107596955492010424402703383594030183090968716925896997392063819275225891627019570121578621607196636826653814220878247876874016428432934474322088043447391569681896507236245386883894915380583523443647616315931920942427955716378718175039258010682867124762590814689668728553657642739226904060358977487630244012926162976337901223069186469363423412453414633166769815426894193999096116282882983677826050239706823652655772685548590352783992503121146870546124728472345367316107820724595754753195017154218556353111997475459711946683248282963727891129958073801689065744015733673079357597593192037735241868790099879865540416001535277271381925701094417492081745892738024640568086307021747204667996761544107944480815327222184875251367551413205652557439528728774744808870362363884898149334921036063297672438705322687591350272 * y ^ 11 + 4336458573155306687064534466238051874437658216541278206008181736242958967362200481313839819029573573067477348251003267650944952233601860470074785465967281550332900836257266342916060682315525780174634502037398523581080142117461699409574469043875290518252939652440009360312938931500028169765654614619436188454924870449418006918887445749622784920131562451381356576741459508723772676559383998499783217229114776422603435929654955527522802661303120629524962655185714514502180247328898101923599235155717708799625584710017671334830236820301996701768000806523463448216616422539802883789927285969810899959800004275774776773611170936685609829731887401023226993099661131956478067656013709019035309851431784371519682014683525003196723628172683689666572369329700966612241900903382420538443215558885189718764090503349166037208553873535619476399028780891540352586563199490811960179029522056314669677282244689920 * y ^ 10 + 1054219447513245717098914451105503591219720542648296228211638623932836620847153700776485106695352260128427281340642934673816764419383717615909931229325489120988183686885642673907683367314333577733808556713750306213106425915477856536484322337441779630438618766559450528533178361999943751023324584326629178830923499497288778273681067381020152640224384003637608333459200494107565354593346094236237183222406401442142000479453758945852173933453344686865050764952688245773875241797203029348297734498842395003806894157178984067699226026706341179609242790497838003731359641622058366021800670621495062933725647120578654097261529672069972809562567166008774376961211806578716160474395115695063383757507710335143577866159134176343304139736257976952091455336073422633126904628765959470281699307336239856978142963275856833440398376940854694896841449399563857614250617376842510443739243900947077799503210745431268775388250112000 * y ^ 9 + 225853057990837746787951610486850167488239973428217580517670708719967711840997500026861713383147782679230124086505376236255090153988827255069765512396781143242853161204905934012739005070563277874737281074342304318480835907553380527043716794606747483966667421184781976216505671597067017915147608395851226608388191338691968497863299524061760531853704568283567575187638159653297410989303365149487984540294610372206297819982956018069279448467121946495992568578105959086623985813069478186866371418209051461290604688624674018866621921172943274916407616839627474991851739810407153952067273148867496060763786258373690392780608545037929121100007647613987726031087612800211465209924938710500442229244590896545745392597884745712082586013759768387377645453064858776797083653010337780989943910185320028829958263965128205535936069087001444125395955663845526529768427914680567495179684647371174682483196811026663497683027823601377849104138240000 * y ^ 8 + 42132144181095631578142189529477713168631288726747175456369415604735783336548760636992911581848016631677448437060915536810087468784210019179915880345024217611969413519971453788673527261246029540052246084085751769152422232233404030834815937224060391989300126445872701413590834569961208939345091046755316723142103787909077527447563607291193967861553459756999563516598381067519847797176066507995192179254020436645832251674296882925387129083983582782403223725441442303473543359553005734647035864369288360959317729403021646876718230443933049633691804917544836349270892663563546960101314385391615946150496030200127759486580998869303805830346644619371891992721272766833691011663538746695788840482363279592636227441068925515157968733435138679712197647686920564629291467491048236861919641871725099527707313739292351860434486854180241590279361362396582182724758476267242647231657127273591969011768291738572255987971240415055291250794400959360459457167360000 * y ^ 7 + 6739617929652343822475953375130988998018085770812408535661999818966025035912628113494531707733223885175776959654506280391025276139439240889261932273202028188431063757634445981560832830630226121202311208334687747182795976315265269725025417914632239004218349344731009120638876066264907061402473654509328957994014905868450934138291735295350681759283768381920561229400292083585549496257379534688913721931715891507643315710620850369445131241256696167031994214091741876491418040647528042102202019300659209415898901345820832963470845540373908213994219144288564182607188396689413322760709266527791712831985013729429574773749002322707152156978097070489648575913653547710854147112920206090359971766403837066263878606037435642719869776371939947462572319944457908271930634339397070383451551497716203182788575914190856411843121560338889074722784092241081484193121935764125995404034294730719255536040747878064803757260566463541882521464999357415663937156598927668012489113600000 * y ^ 6 + 905962102236253666211921130526817181340024098832624450437819801390347651852963628287381365083257463716469246557474670822353383989642879601865419411768179453657219501990682653772834006195450047200017782819092245934639096023715850889766619213979215461125186990282883394111936375990117517613880887820495945491319841308639840336038082925026052387071778987835668120138775876488588432566776921437764984972301419408803458996660968116684218706100646301703043339394545198390161528588431427512474413150978388240026683916971345178432828968388003936436601626674402482616330427360949964791358179074728067447712072042035493891461046788475705761962754303833657454314476960295145607219732733322136605338540885671986735414200675694600532660599382518162422484630740362878058588332004295286303452107211453629023211895391024857999561866773440198591973111412110511027079590690528174680626794268513281722220989500196011591062805577183809500349023387790019565147108531596064178141957281521829150720000000 * y ^ 5 + 99533751017994106123763469022667732397469489203243090253815846587020675557199874772554990980791887025081077978347997963152392475506280016531919214465958529840216684731982347733828203892962055616199432433213368699241208458029384580970043927789097650076164564931514947408055652843644938662435098598145108035816136955498204703840050732521927985682234904549329131705388766607226456958604905167663384268781168856668025356186018487698022500442968543317880933378554125627591928941538161481196782140312841995176358041676020163410268595317010865828422109349401429323133056663894126099612088111933244546168611345028211900105723394167452095380831057868744607323049985689381358616371378593336617702720048483971965103692440288117233453207959065502487190645054588835261975491793834288628012127032788288856863837167738933591818063894283208713852118308110948078577518048956319716361294372720932182796999175445971841809226091789016275354045797276607407955174496975294641428153496185277029832352551243297587200000000 * y ^ 4 + 8583179054306647219306037886092022945403605810721323653658859670645569594714281659463155965597747079673132214959443489534614943148629661397674670510413094091820302682729880813293154953898706987999621336011067358664987681206940028098363651907777064384082998780512369517888231927373834652240562018295145967656937018929233518546277761492127616655357431563295540824563458747557297099262009858379758732167330693244378751132171022304133366257412765919267537437732037929394639899556470309101993424987671685242134493988733646507871368252751566226823646880623830830604577395530281811888836777635006049381782624784854834448481064313060193452663248481309836098164303419352314480724079180545747952923862242504172659181871118607213254501265757540920721000545407411801746143046648706051540311434490632820655493216815712134631474625150666752860873382063118613154802363237354717410478471515149074038658586271233514805746465323187697394277334527682718352178690282122429711716951063850309614782844449287457310672752989123379200000000 * y ^ 3 + 544840455012452199333451338288355968497470214678238378217653961383173080908844806010590709924270785242303895756335627331632247518635849427314521705909716250362860050492405684721230857566702306633328670752742046261868367284335379001645923565341132661624520883141745905079346537474872069177245610104192058823020056255691585958555709895124496706224785163770850256994402661711625975285557904918788497780660612653783013358036329768968256992589566888863601566142452690533519410927046081610871601638420011547566701796716954519393570461017300490310351496168757359393894538440398245169959159366509530469955025089071880073535380246486328888088693063274274234865788503162522671299084075399950728060725554922043546797096499830105994095892792462026303423097330749438825727559058351960621644393098426750416322690361408570608025629817879956846042866793613215338612055963255285229330423407042014577058930463712297009589607691525702549165424661355074946003154815057005720824947290242221307518599562672719663221466784443548277757917918134272000000000 * y ^ 2 + 22637597441649052835788021488663104167687307619605511807057863160337037241447941235798002828943508631424848160599580918262448219358092265745255994673868079010678660968410589239368841471014496772652373902358868735911534809256135762862216163842745102832066530686694989456000161722563742234055980365169443389558261104937922201460545580268805312002652922540619593376452209275980266897893356465731048403436225268003690575467482987027420614899866244133919986544892164504311479594098543664798780729989612319806851587053090111654665887553811317597819021308726265939786138443919284564540282901856271016568832361793442439304620259507335215769993251879777458386491456657507621621510804074961347243158612285822003752205405095515974367348818168388666926679804055178497143562746729011980512725477699526380056942301755930320940938752130613709754292996949924162474414939938311076335466513474267137838062570705079953438067667118183978588596621968835196240050284138512538782630030767343357078840203557887376189903149608044412320469994970267148228438366617600000000000 * y + 461887261917973446719433389333181442411330430828533265239748234548511968118504009506491011618185291021422701867730020927408206327548689821176843310313563115206431735981110203105485062598397937482053719232592619826087786639936324235723447422561133621135478789145989501239936035152391943958148461294922853492033337936247340040150743109972075367414936989729222822330639211514441641665028773722541501688897594908305049300753808020120336356629771452085643212732029723452621482678978659958819948369081486108123052897708985222998275886950768320490839063973101065515232820106912765849623046331685677430369628706850617380617967506748442432164695796859022435217107429040390961668873772046068501097982786051945962908418990378637999267728276726290172859928600566065936875862917092330362861651351552331108637390570045908692600631541505282872613560302351848716559354425825446812110343496455124167663810483411186921090247970208443056844461500846144186602987410118312382218187426771206700382659006402871728579591001710018697970256333140538517586243865002249186380349440000000000000 := by
    have hIcc : Finset.Icc (1 : ℕ) 28 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28} := by decide
    rw [hIcc]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have hv_eq : v = 1142598578938344598 + y := by omega
    rw [hv_eq]
    dsimp only [P56Z]
    ring
  have hpos : 0 < (∏ j ∈ Finset.Icc (1 : ℕ) 28, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 8 ^ 56 * P56Z v := by
    rw [hprod]
    positivity
  omega

private lemma negR56_s5_upper65 {v : ℤ} (hv : 1142598578938344598 ≤ v) :
    negR56_s5 (9 * v - 456) < 25 * 8 ^ 26 * (-R56Z v) := by
  set y := v - 1142598578938344598
  have hy0 : 0 ≤ y := by omega
  have hdiff : 25 * 8 ^ 26 * (-R56Z v) - negR56_s5 (9 * v - 456) =
      23877383017319657421643281473695121032293068785981935927516492548014080 * y ^ 26 + 709338861513256086062485621213591649922652458236915805288536602161968326628177197494435840 * y ^ 25 + 10131119689384870261715945546143160958285490952847504412599014702540333345130150040924243051639934220578586624 * y ^ 24 + 92606423681163487103814865391684891062413976010813714660589762054166845533720589931502997611774607141876749921493019596473499648 * y ^ 23 + 608418816567293063122040607290420391240970341365879580658675040779887722710827145838098370562455829765988036213529327020315732737482269617895243776 * y ^ 22 + 3058785290920208982351912825491613845082398373166991822070280220713074226490432235899345829281027677717484233473353507818015486118629676689797587859915154564130537472 * y ^ 21 + 12232373043390296121062357331626858259937634486967281721360871654844877988412651934781031525668482029377147529355541924366184779239014796435466628087989966950410229332305653694738726912 * y ^ 20 + 39933405875489902322602483735039812947191250259074924773840501622201129530259372992310141855906482337256532768031304958534479361409103127278472439009798245408091112722372666745749813483353510672710238208 * y ^ 19 + 108366150413069394934158275854354946551393629831525465025120354757220014435270051848781903475623720105678325282465085634963412727701354807051511604367600833061511762999919719642705786620919250714058569129058687046423412736 * y ^ 18 + 247638018933983990226497569907427239678456880664272883812393020270515224234183930212955544535822244810678467966636813930728106017533035958976367729693433194230066633455858388692735999825229095672882219241065509257173771788549611216554688512 * y ^ 17 + 481016442492630866737268949145141002996782210165546876872585854327408254770418908349524379167960637371114976339316089908624402481360302360930326109186716844794631669060814519499568426167863464581823376033316358831010761487368631000601409471029506234740899840 * y ^ 16 + 799430841655357067890980115647660059276689516822939031271140398904363816360044927659345344098274484963279411896288463176613057366225769578355479095156798721232899246791386981007659239716819413843510130473073682857584112321078682995338665730751289725400002193931877139603259392 * y ^ 15 + 1141785679543619704495476276977389697768376311848925038696423379540290343414560843016579018756785060747147261270167928386275387661729328088357131333718336605136688083565730140444849329153616563782709437904823613453454425843779568852988660333521557188839191522875093535883136767867011427819585536 * y ^ 14 + 1404956748352437525326120368631922439428201657906359608759450401199683029196093361290299419254582255788374119364974750149735293472710419635871542538854582454385138294838981724700878361039498504944720979643081821810613265523408667536301802444681785592144546698694788708842360668901993863263395215642673107028672512 * y ^ 13 + 1490637185270380210617932180658070739901455485176517730512776767483047180905138390662992118783440715807830433485983028872578533874243718030752963223299530611949129170314062770918809107881177680303882631808716393979593493355861566083617823552338874245551154882860988104488009353970512951650714631459995994992862922526443496229830656 * y ^ 12 + 1362559943682072259638221000767830533068643964619359730810606626158485979904257142155817881321678938045377097287682477162264554551387761877842901079758892359736439035462786766487494983182151879742980439690743101555649605824082553051595745090123448762020148490971906164378489062303003232238956764368518858312106773826504684007494544904890834447499264 * y ^ 11 + 1070340600566494544760780205390412763551583879492575713767582564759553570591061507223954525324855147798665648611159334168993070559033752591911012578425175167889595759674300603878797569530563860036559929819691461841950756145420355993145320552290984985682537648464710913304953703050823239262383517591235795430961459721121923325835298096488009391146580098844586649059328 * y ^ 10 + 719393911286641754029453358071988035888915773774288033071588578605374812061965164148123065753552745416645665819534930035346580874267970696289835180572029778576064704503344218828044366157709368832685943155428355948255686862951777599571960704560070921279435416884866576362840671860519305790589728675697756424448635198432597145117117511925899129993766608780336354043407634248611053699072 * y ^ 9 + 410989230366507204519695348252579891019523021495663238699584872105170723546690620647018345516949467216678399694475755087489149790271131466511294914898405840961033405402070228316896415245953008237492531142628162970751630494217303777432891644683072507371128198057560886156341463130036809633632522170998809660992789987894873009372058944663155369346988487647331394038159817637561852145464470463699730038784 * y ^ 8 + 197724509716098978889073125640315520935593117657811147411336587277895036441182769381893139188505647127806005770191088626391674317194160868010587616276875193841393977687062476171391125700706343733203725321399846809224517285568208262134209216821882610567963266045355133759017872213888946554779902539844597351615239533343522173284654375700100550477321972216729308705643439003582271881209248350002184639199594703476238581760 * y ^ 7 + 79071910338013460899572437248981089274656037629654040725327929855416656752156037276872195607702190112653059904798231642720489782180283128031603407838069594853326970807976840761830763663369048375036358009226871779510296389005789366054756143294364359193457060252553323369876002790035724795649897184903480053032632524280008312337186540615651091347973008598542079732390070135276017722841426733110345268665422444056284417932817946897410949120 * y ^ 6 + 25813557824615537053692957912879408639992166462396174199979672214106228941978144194703833491281664539007847123958249570578437874719330542673724029210886803940280963538905931442426871132541717144020504675694069546101885432387880497027194433990483186183041776002826389351421891742459626007798621007797354947337107240173719196400367046270211197559021049982584687738215115288872892016153664337926225417290638191892195295472138355866712534103578749720445583360 * y ^ 5 + 6703303292670113312305569086607146601985032829948844863465392994630217561086141533566550411395220036675845240375729715932787758061280952859684218656575481107516605292728801209890653828042095402421147743265063485720022539596985777295281396205155896273972986998426278374306199391286029763907131236310167375732409346471875379061081692805840831379546189911515899787610815135402374272581542715751818878676622172494726756556866308531915269746185796934496010085817929205370847232 * y ^ 4 + 1332032141982190909073361210867459452050939336435057059988281779873798076240257206713114914239981728076042751494194368104540395778390265607659254793440795176268546228788612101251429516711399732465710559205493596453554634352461483186608767298205808438720279352059411184260395733757330699124626701490111421142984236932784880519184427681783839807144345678992697379521029259149867788611765366423435840089359330448809966840654210418898714831794135605188023739699975378786045586305256640410025984 * y ^ 3 + 190247254066131324852888458618901604725744512186583680903329627454966200481764176588130649934637714882471465456850229622930833750811792244747916831138103622633162653774725653192419244524032657702230849482674608582712658214756082832736961721042212554598192002922994368293050086211361814686315228089706640564158766586272654267269391043590978517602348749768724585531108553493011334569169725842312838628403400402362327392519357901171756868213533570384564642945007526037093794869528484506222974215743788847988736 * y ^ 2 + 17390099371430708230036342035588762074399126683655157017662715412451605740508811963934215844482520152733673753253267840635606584648015135848354228124232418767614646058071183675019128436872127053675346516220857568731821250610225489026472493259427148244983830551736399056474082834626461058068603321639948831191785660702476773670684089479771075852986774820554743259242163310013924810302674912453524009870209414132542918122102640812845867806906580875805925073604542569091371188194676279469979259951485369695502043618296364793856 * y + 764227031899743340501446996044386816531412336606589828197372553081179846435236877565145728979378100881326500162443879128014623359256294022433438105772286542175486898671713442974819737776658004496572999052429794741703425686054327573121700380401418662665267102120397335819860197012796818363356674203948823966867081726057696717441436811993371193968628415505404375022590777472789065181930077444701056170809150915403901648232461436559545204153569068802227933086056935619903554677079504961159632363735180185523371867477346568274272505179137900544 := by
    have hv_eq : v = 1142598578938344598 + y := by omega
    rw [hv_eq]
    dsimp only [R56Z, negR56_s5]
    ring
  have hpos : 0 < 25 * 8 ^ 26 * (-R56Z v) - negR56_s5 (9 * v - 456) := by
    rw [hdiff]
    positivity
  omega

private lemma thresh_56_pos {v : ℤ} (hv : 1142598578938344598 ≤ v) :
    0 < 644513529856 * (10 * Q56Z v - 644513529856) + 24 * R56Z v := by
  set y := v - 1142598578938344598
  have hy0 : 0 ≤ y := by omega
  have heq : 644513529856 * (10 * Q56Z v - 644513529856) + 24 * R56Z v =
      6445135298560 * y ^ 28 + 206197668129600541476961009008640 * y ^ 27 + 3180092213723396062636602320299485012348393006039040 * y ^ 26 + 31480562417141792908328013133140615199798879183764269447224497149050880 * y ^ 25 + 224699230821761176888584818612065044528128048204682379070677998128867383622436600324030464 * y ^ 24 + 1231544793657589477056083815351208976887515567236269203503687508293174443915942355276301116556648044956745728 * y ^ 23 + 5389672167075733033794342826873479346788318810501059149578708240281003089389757243899299604495333069875015179779340264198373376 * y ^ 22 + 19335282680592393241455658358926202811457525863941500733668261116431187980692958041915357677604275209820353120661374477996445233566127252079378432 * y ^ 21 + 57925679804280404763599287512529015505441711199728293046740223708558641641691197361294744502464858044871873309812613677462979121779900996718179400682753402813284352 * y ^ 20 + 146885001172703042484551816935086080174459520830319572524229671009487516475787100939773367254172569982742591962506090209174091956543198317280089950678149678083754798763141130551820288 * y ^ 19 + 318402969918634563667472323926049503666053029491360321728677001418538606348265992630220412886602527796328609827766644175920984366448283668630972705796871114069005426197381572539794444695573580004458496 * y ^ 18 + 594333069238832700654953829442595915735484899025745384199611895489882830998145190307484181532129530909832434484831903282287998214157855557777698057840228632094198278138649569975149178541716968871027293502602651749056512 * y ^ 17 + 960278225101184319802745776553314816960382356983063961395400056118007777645191660450785114922667972148863432383773781961705540276914104002388920684661572934778666452780680066995830576751854869937483673486425500569343142390480828010332160 * y ^ 16 + 1347719043260863186202289110989188881051382753865882003611523991619371026746901099049465531275789095450851351927990307910774989360383931075697654441565521339892324107776267675734622974578591245148633824980309562598898364772717896729586195406565947182415872 * y ^ 15 + 1646318826012784606767220098800418668851819463640747018894798521350136001808282982876086562675783112642056841769752657540788270237986012177409448151075571290634846500650671068015671688191487343120685507234197850647116421454329088851138488901168947957446470744476483097460736 * y ^ 14 + 1751569196299651750966112046423582280691676404833033016482228481813556075756749507446201472058805814984702335607854967426033755113251937931541181142742862724397536487128340357859426537743798885060308565301870053339859826557778243727319939712844384898014754865427804300307829519450081918451712 * y ^ 13 + 1622004095658735064526029021438923394382396728634965611612627269315087648143415091589442569408659280654827222754439956484779815250467462364503095580268596240501986534562130975267299741362424246860655408645272974029129960498181243603125835777163515328104267282192884078963420619495926257380839076070275694985216 * y ^ 12 + 1304697065758994466480015980603844512514227050365124896280713862414580259907411653328777343046319157424985034678265744596823678891331638007221270059370483487452354823661257366916072228083742410238288751525962314788136141485623272042517811743643890471269061095683582532709698646486766855796173247165594444541201457408151413325824 * y ^ 11 + 908403524456911224485231526371006197271969515719546102997535604421414370780609668396480109768424894419397381137681175745374564894065803719411232796385257771423450044112074179047428485592569076331753561954513754048074843241608307482037726958604805298942018965387461489828131717844683645856472718368091624278923039274812872423952083677948598550528 * y ^ 10 + 544624324893694322881152130914894314509817542295898648395560964985678594826894529461833160309236736932664512397286387863823342910252574925311875328775304940871269201242556054891006376674570080584543425189330086982093297558638843553222315164387338190285630877020833340643518469225195984843832655067783399801989590415388753638922222207405932843727428607987555500032 * y ^ 9 + 279128099370864499588555574061840772793374056434887557910665436417174616204458956450345821061844668118647317267509132201310665396341743565138060380437607112929157937464299057462778816703417166068988846216482933626242360134343482043357254098419643600074795179771918007353370561786758797423881490888182724068702939465322759558917575308605840129991702006831087644428300455156251623424 * y ^ 8 + 121084821044173185745933075360841310487172874393404725905765052494388121556053766642955136312397389177064216593388053789081821363928379400874204141987825373358894923440481604610127176437845472916379354117757645963902951865777847533152635657466278990752781583618997771307443042449777337585106042273476067984881397383693893368558623336051608541511678654515572854033706408732890838427366907837415424000 * y ^ 7 + 43863286798397308218598878619105230822301572932445080849339997764108532667546045374966699848768737350598459646932655161409182557549133189621814963745062320692681895348888176748845334552260015268266831676590689949488129150727373138448680762559000884368335829930072047343341776595631661869419328801051748863900235843052038494830745692621372192012844455043156101517243581795590941420976912873218014113048391186844221440 * y ^ 6 + 13025083317251437176648779605285330385727565913386524835892757540533086733338910645199649959922222376256491794426943643753732908145969690830629995519844809686916159081381684015123550859267573015468816586841469573292330016682581478369316903809326881101423547022643192909985247269436937895841045024746633582421223374354203074249595609253581789072529305954293276154179329140805754544899415629558238515647163945399162200199598405635276800 * y ^ 5 + 3088261903702994656567850305672252014088947339874413039166097303697246029093948528982161876267515882141729474581131056117270000332554866859646275599353268219952094919048065356774736479897808468378589597060401288336637189895222320471148454062108512469863526563135852070646469750077887470974001656142702849553371182956794435371281176577566075879909359927222091636032015489394678600606715058042708633446131564449297936387411700073659627865440040949645312 * y ^ 4 + 562246737504740648731448961994051424234771892843166782462142459882974837040398303245597129499913103249468535597675355821797367088477311269331443804181471422409889910159080835201087462271218981471763802748289047373758887029277765858607341714029814301643062674640945343365384984759377455387680042982094448336702735623971186440630246685152965223728331069348761128142881981490962942487697969098257516712756490485619000812651696109365170570718383166708615023527080004419584 * y ^ 3 + 73804812035147459212103453809369180224147457293830459579086957983325581375596601618815411130626334294816571975307617666505087753958569326079927815538609453793155534168872086607694343161838455626618089840921388724896954028971063604142949348545550781321239112903337159725462138232674708614976517110182159121107187757255069141443725722738049377840204439419581063178123343924659636232290659010079667546267900969829773390770843275362542855301742121647639157578340781895538433008841823092736 * y ^ 2 + 6218371673675291134052270422067061562884560396598068273898104052666414985506595162411573391203199642783782789289228421974119848325013089671332084971752012008296942000779841100399284925419139438725299907782102367578398854847346610883109257147483380795865747513373626883639695814128552482065476733199849358798946691600392746894836629322145567035668532308396527687035265073401179496339567816688197949257103681502804264449918933393884498865718462297654828051080365888328992077721426387899249296798495277056 * y + 252556901112541505813365639360213467478322510461533140288838520977396399289239240228532846014728842894654044356984185042045977406957047968398643133219777344079596991335727632175467234833573264693132673341985545755938563933191345997025949568379945653249686045586330375235495631945444765781741933772716618170064877589706677961298834437359311822909422194828963491057340357489206574770457616640757464338757929453991351745742291142649389586899508795129069251506504051765413608414013691828351452512652029824415333098138370048 := by
    have hv_eq : v = 1142598578938344598 + y := by omega
    rw [hv_eq]
    dsimp only [Q56Z, R56Z]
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

private lemma asymp56_excl {m n : ℕ} (hmn : n < m) (hv_ge : (1142598578938344598 : ℤ) ≤ ((2 * n + 57 : ℕ) : ℤ))
    (hmid : P56 (2 * m + 57) = 25 * P56 (2 * n + 57)) : False := by
  set u : ℤ := ((2 * m + 57 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 57 : ℕ) : ℤ)
  have hv57 : 57 ≤ v := by omega
  have hvu : v < u := by omega
  have hPeq : P56Z u = 25 * P56Z v := by
    have hzm : (P56 (2 * m + 57) : ℤ) = P56Z u := P56_cast (by omega)
    have hzn : (P56 (2 * n + 57) : ℤ) = P56Z v := P56_cast (by omega)
    have hmidz : (P56 (2 * m + 57) : ℤ) = 25 * (P56 (2 * n + 57) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  have hu65 : 8 * u < 9 * v := by
    by_contra hge
    have h65 : 9 * v ≤ 8 * u := by omega
    have hprod_le : (∏ j ∈ Finset.Icc (1 : ℕ) 28, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2)) ≤
        ∏ j ∈ Finset.Icc (1 : ℕ) 28, ((8 * u) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2) := by
      refine finset_prod_le_prod_int ?_ ?_
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have h2j : 2 * (j : ℤ) - 1 ≤ 55 := by omega
        have h1 : 0 ≤ 2 * (j : ℤ) - 1 := by omega
        have hsq : (2 * (j : ℤ) - 1) ^ 2 ≤ 3025 := by nlinarith
        nlinarith
      · intro j _
        have hsq : (9 * v) ^ 2 ≤ (8 * u) ^ 2 := by nlinarith
        omega
    have hgt := P56Z_hom65_gt hv_ge
    rw [← P56Z_prod_scaled5 u] at hprod_le
    linarith only [hPeq, hgt, hprod_le]
  have hR_bound : 25 * R56Z v < R56Z u := by
    have hs5_lt : negR56_s5 (8 * u - 456) < negR56_s5 (9 * v - 456) :=
      negR56_s5_strictMono (by omega) (by omega)
    have hup65 := negR56_s5_upper65 hv_ge
    rw [← negR56_s5_eval u] at hs5_lt
    linarith only [hs5_lt, hup65]
  have hQu_lt_5Qv : Q56Z u < 5 * Q56Z v := by
    have hsq_eq : Q56Z u ^ 2 + R56Z u = 25 * Q56Z v ^ 2 + 25 * R56Z v := by
      linarith only [P56Z_eq u, P56Z_eq v, hPeq]
    have hsq_lt : Q56Z u ^ 2 < (5 * Q56Z v) ^ 2 := by linarith only [hsq_eq, hR_bound]
    have hQv_pos := Q56Z_pos hv57
    nlinarith only [hsq_lt, hQv_pos]
  obtain ⟨d, hd⟩ := Q56Z_diff_644513529856_dvd ((m : ℤ) + 28) ((n : ℤ) + 28)
  have hu_eq : 2 * ((m : ℤ) + 28) + 1 = u := by dsimp [u]; ring
  have hv_eq : 2 * ((n : ℤ) + 28) + 1 = v := by dsimp [v]; ring
  rw [hu_eq, hv_eq] at hd
  have hd_pos : 1 ≤ d := by nlinarith only [hd, hQu_lt_5Qv]
  have hQu_le : Q56Z u ≤ 5 * Q56Z v - 644513529856 := by nlinarith only [hd, hd_pos]
  have hQu_nonneg : 0 ≤ Q56Z u := le_of_lt (Q56Z_pos (by omega))
  have hsq_le : Q56Z u ^ 2 ≤ (5 * Q56Z v - 644513529856) ^ 2 := by nlinarith only [hQu_le, hQu_nonneg]
  have hRu_lt : R56Z u < R56Z v := R56Z_lt_of_lt hv57 hvu
  have hsq_eq : Q56Z u ^ 2 + R56Z u = 25 * Q56Z v ^ 2 + 25 * R56Z v := by
    linarith only [P56Z_eq u, P56Z_eq v, hPeq]
  have hneg_t : 644513529856 * (10 * Q56Z v - 644513529856) + 24 * R56Z v < 0 := by
    linarith only [hsq_le, hRu_lt, hsq_eq]
  exact absurd (thresh_56_pos hv_ge) (not_lt.mpr (le_of_lt hneg_t))

/-! ## 4. Main Theorems -/

/-- No integers `m ≥ n + 56` satisfy `∏_{i=1}^{56} (m + i) = 25 * ∏_{i=1}^{56} (n + i)`. -/
theorem no_sol_twenty_five_fifty_six_Icc :
    ¬ ∃ (m n : ℕ), m ≥ n + 56 ∧
      (∏ i ∈ Finset.Icc 1 56, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 56, (n + i)) := by
  rintro ⟨m, n, hmn, heq⟩
  have hmid : P56 (2 * m + 57) = 25 * P56 (2 * n + 57) := by
    have hm := prod56_midpoint m
    have hn := prod56_midpoint n
    have hmul : 2 ^ 56 * (∏ i ∈ Finset.Icc 1 56, (m + i)) =
        25 * (2 ^ 56 * (∏ i ∈ Finset.Icc 1 56, (n + i))) := by
      calc 2 ^ 56 * (∏ i ∈ Finset.Icc 1 56, (m + i))
          = 2 ^ 56 * (25 * (∏ i ∈ Finset.Icc 1 56, (n + i))) := by rw [heq]
        _ = 25 * (2 ^ 56 * (∏ i ∈ Finset.Icc 1 56, (n + i))) := by ring
    linarith only [hm, hn, hmul]
  by_cases hn_base : n < 929
  · exact base56_excl n hn_base m hmid
  · by_cases hv_cut : ((2 * n + 57 : ℕ) : ℤ) < 1142598578938344598
    · exact checkChain_sound cf_chain56_ok (by omega) (by omega) hv_cut (by omega) hmid
    · exact asymp56_excl (by omega) (by omega) hmid

/-- Official `Finset.range 56` formulation matching Erdős #686 (`N = 25`, `k = 56`). -/
theorem no_sol_twenty_five_fifty_six :
    ¬ ∃ (m n : ℕ), m ≥ n + 56 ∧
      (∏ i ∈ Finset.range 56, (m + i + 1)) = 25 * (∏ i ∈ Finset.range 56, (n + i + 1)) := by
  rintro ⟨m, n, hmn, heq⟩
  rw [prod56_range_eq_Icc m, prod56_range_eq_Icc n] at heq
  exact no_sol_twenty_five_fifty_six_Icc ⟨m, n, hmn, heq⟩

private lemma prod56_pos (n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 56, (n + i) := by
  apply Nat.pos_of_ne_zero
  intro h0
  obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.mp h0
  rw [Finset.mem_Icc] at hi
  omega

/-- Full unrestricted length-56 exclusion (`m, n : ℕ`, no disjointness assumption needed). -/
theorem length_fifty_six (m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 56, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 56, (n + i)) := by
  intro heq
  by_cases hmn : m ≥ n + 56
  · exact no_sol_twenty_five_fifty_six_Icc ⟨m, n, hmn, heq⟩
  · by_cases hn_base : n < 929
    · have hmid : P56 (2 * m + 57) = 25 * P56 (2 * n + 57) := by
        have hm := prod56_midpoint m
        have hn := prod56_midpoint n
        have hmul : 2 ^ 56 * (∏ i ∈ Finset.Icc 1 56, (m + i)) =
            25 * (2 ^ 56 * (∏ i ∈ Finset.Icc 1 56, (n + i))) := by
          calc 2 ^ 56 * (∏ i ∈ Finset.Icc 1 56, (m + i))
              = 2 ^ 56 * (25 * (∏ i ∈ Finset.Icc 1 56, (n + i))) := by rw [heq]
            _ = 25 * (2 ^ 56 * (∏ i ∈ Finset.Icc 1 56, (n + i))) := by ring
        linarith only [hm, hn, hmul]
      exact base56_excl n hn_base m hmid
    · have h_pt : ∀ i ∈ Finset.Icc 1 56, 930 * (m + i) ≤ 985 * (n + i) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        omega
      have hprod : ∏ i ∈ Finset.Icc 1 56, (930 * (m + i)) ≤
          ∏ i ∈ Finset.Icc 1 56, (985 * (n + i)) := finset_prod_le_prod_nat h_pt
      have hcard : (Finset.Icc 1 56).card = 56 := by simp [Nat.card_Icc]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard,
          Finset.prod_mul_distrib, Finset.prod_const, hcard, heq] at hprod
      have hP : 0 < ∏ i ∈ Finset.Icc 1 56, (n + i) := prod56_pos n
      have hpow : 985 ^ 56 < 930 ^ 56 * 25 := by norm_num
      nlinarith

/-- Direct interface to the `k = 56` case of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem no_ratio_twenty_five_fifty_six (m n : ℕ) :
    (25 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 56, (m + i)) / (∏ i ∈ Finset.Icc 1 56, (n + i)) := by
  intro h
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 56, (n + i) := prod56_pos n
  have hd : ((∏ i ∈ Finset.Icc 1 56, (n + i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hz := (eq_div_iff hd).mp h
  have hn : 25 * (∏ i ∈ Finset.Icc 1 56, (n + i)) = ∏ i ∈ Finset.Icc 1 56, (m + i) := by
    exact_mod_cast hz
  exact length_fifty_six m n hn.symm

/-- Bridge theorem discharging the `k = 56` branch of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem erdos_686_variants_twenty_five_k56_bridge :
    ¬ ∃ (n : ℕ), ∃ m ≥ n + 56,
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 56, (m + i)) / (∏ i ∈ Finset.Icc 1 56, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  exact no_ratio_twenty_five_fifty_six m n h

end Contribution.Erdos686FiftySixTwentyFive
