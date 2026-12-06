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
# Unconditional Exclusion of k = 44 for Erdős Problem #686 (N = 25)

Proves via exact unscaled polynomial square-completion (`P_44(x) = Q_44(x)^2 + R_44(x)`, `S = 1`),
modular congruence (`1982464 ∣ 5 * Q_44(2*b + 1) - Q_44(2*a + 1)` from `Q_44(2*a + 1) ≡ 0 [MOD 16384]`
and `121 ∣ Q_44(x)`), Level-1 Taylor-shift positivity above `v_0 = 302473307755846`,
an exact 22th-power sandwich (`(x^2 - 646)^22 < P_44(x) < (x^2 - 645)^22`)
feeding a 20-window continued-fraction lattice elimination across `409 ≤ v < 302473307755846`
(`decide +kernel`), and finite bracket verification over `0 ≤ n < 566` (`decide +kernel`),
that no integers `m, n : ℕ` satisfy `∏ i ∈ Finset.Icc 1 44, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 44, (n + i)`
(nor `Finset.range 44`, nor rational quotient `25`).
-/

namespace Contribution.Erdos686FortyFourTwentyFive

def P44 (x : ℕ) : ℕ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) * (x2 - 529) *
    (x2 - 625) * (x2 - 729) * (x2 - 841) * (x2 - 961) * (x2 - 1089) * (x2 - 1225) *
    (x2 - 1369) * (x2 - 1521) * (x2 - 1681) * (x2 - 1849)

def P44Z (x : ℤ) : ℤ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) * (x2 - 529) *
    (x2 - 625) * (x2 - 729) * (x2 - 841) * (x2 - 961) * (x2 - 1089) * (x2 - 1225) *
    (x2 - 1369) * (x2 - 1521) * (x2 - 1681) * (x2 - 1849)

def Q44Z (x : ℤ) : ℤ :=
  x ^ 22 - 7095 * x ^ 20 + 21053703 * x ^ 18 - 34111428505 * x ^ 16 + 33065294519466 * x ^ 14 - 19776463870990950 * x ^ 12 + 7270354485063825870 * x ^ 10 - 1589178551517494284050 * x ^ 8 + 191285343844606011438405 * x ^ 6 - 12897181158980174844612275 * x ^ 4 - 2707779605851791841492351173 * x ^ 2 - 5303050430991388786836734584965

def R44Z (x : ℤ) : ℤ :=
  -19047639486192051525713556646166528 * x ^ 20 + 100955297662708281056157566216887664640 * x ^ 18 - 219788725095725014587218631151218100961280 * x ^ 16 + 255114898792300002667039975116989788395929600 * x ^ 14 - 171706605449378747005011802826534650917799919616 * x ^ 12 + 68331541465209113578595676418159819539362801909760 * x ^ 10 - 15763319817470654076632211652046548466911348131168256 * x ^ 8 + 1953203579739609430366813426683043952669351537482137600 * x ^ 6 - 144044658530121081184583134446486396639068529079885922304 * x ^ 4 - 28719372242578953673362032314663571598199622644644093296640 * x ^ 2 - 28122343555697565850139059978278709278899602205884522981785600

def negR44_s5 (t : ℤ) : ℤ :=
  19047639486192051525713556646166528 * t ^ 20 + 137143004300582770985137607852399001600 * t ^ 19 + 462567935657579746781576534617323774935040 * t ^ 18 + 971234620322586667501798870865774252340019200 * t ^ 17 + 1422830906710131772108498731169784487434130554880 * t ^ 16 + 1544856002895601427299766787300678183340913511628800 * t ^ 15 + 1288944593866904097733654339269000455726157295884697600 * t ^ 14 + 845553374244917150603759756459840501800256759402594304000 * t ^ 13 + 442546698754469659033907651800488372774052098664902275629056 * t ^ 12 + 186436871744194477037610379022902348922782490138431987824721920 * t ^ 11 + 63499127848875492482878373165938290125311209350672982042067599360 * t ^ 10 + 17495254069972152632399456595259737283803266046334355687243513856000 * t ^ 9 + 3887464612984466520079004812819128641385247430953282408756381185212416 * t ^ 8 + 691850392220623860295125941103385626749000168160150689785020701296558080 * t ^ 7 + 97498153036597695527642110107348256702286697346463806752279022367303270400 * t ^ 6 + 10693051342076563446963066367978631479919933377967864267661997753302515712000 * t ^ 5 + 889502779370610116566932228528518063288240673789008890450588281912857066471424 * t ^ 4 + 53965714719893786706450321094952962770233042781839546591930123855403573376450560 * t ^ 3 + 2240795011741663862479358493317960820572212920232860076286468157201622986035036160 * t ^ 2 + 56631048641799628057980799411394538156875154154009287353596652169536615159640883200 * t + 653793670432078632365071229214448975160610070781158407579545501077313287892867481600

def D2 : ℤ := 100000000000000000000000000000000000000
def M2_lo : ℤ := 115755791177065456864272578047912732320
def M2_hi : ℤ := 115755791177065456864272578047912732321
def D1 : ℤ := 100000000000000000000000000000000000000
def A_lo : ℤ := 107589865311313340664156710900761818425
def A_hi : ℤ := 107589865311313340664156710900761818426

private lemma mul_lt_mul_nat {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hd : 0 < d) :
    a * c < b * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt hcd))
    (Nat.mul_lt_mul_of_pos_right hab hd)

private lemma P44_strictMono {a b : ℕ} (ha : 43 ≤ a) (hab : a < b) : P44 a < P44 b := by
  have hb : 43 ≤ b := by omega
  have hab2 : a * a < b * b := mul_lt_mul_nat hab hab (by omega)
  have ha2 : 1849 ≤ a * a := Nat.mul_le_mul ha ha
  dsimp only [P44]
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
  exact mul_lt_mul_nat p20 (by omega : a * a - 1849 < b * b - 1849) (by omega)

private lemma P44_mono {a b : ℕ} (ha : 43 ≤ a) (hab : a ≤ b) : P44 a ≤ P44 b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P44_strictMono ha hlt)

private lemma P44_cast {x : ℕ} (hx : 43 ≤ x) : (P44 x : ℤ) = P44Z (x : ℤ) := by
  have h1849 : 1849 ≤ x * x := Nat.mul_le_mul hx hx
  dsimp only [P44, P44Z]
  zify [show 1 ≤ x * x by omega, show 9 ≤ x * x by omega, show 25 ≤ x * x by omega, show 49 ≤ x * x by omega, show 81 ≤ x * x by omega, show 121 ≤ x * x by omega, show 169 ≤ x * x by omega, show 225 ≤ x * x by omega, show 289 ≤ x * x by omega, show 361 ≤ x * x by omega, show 441 ≤ x * x by omega, show 529 ≤ x * x by omega, show 625 ≤ x * x by omega, show 729 ≤ x * x by omega, show 841 ≤ x * x by omega, show 961 ≤ x * x by omega, show 1089 ≤ x * x by omega, show 1225 ≤ x * x by omega, show 1369 ≤ x * x by omega, show 1521 ≤ x * x by omega, show 1681 ≤ x * x by omega, h1849]

private lemma prod44_midpoint (m : ℕ) :
    2 ^ 44 * (∏ i ∈ Finset.Icc 1 44, (m + i)) = P44 (2 * m + 45) := by
  have hIcc : Finset.Icc 1 44 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  zify
  rw [P44_cast (by omega)]
  dsimp only [P44Z]
  push_cast
  ring

private lemma prod44_range_eq_Icc (m : ℕ) :
    (∏ i ∈ Finset.range 44, (m + i + 1)) = ∏ i ∈ Finset.Icc 1 44, (m + i) := by
  have hIcc : Finset.Icc 1 44 = (Finset.range 44).image (· + 1) := by decide
  rw [hIcc, Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-! ## 1. Finite Bracket Verification for 0 ≤ n < 566 -/

def advanceBracket44 (rhs u : ℕ) : ℕ → ℕ
  | 0 => u
  | fuel + 1 => if P44 u < rhs then advanceBracket44 rhs (u + 2) fuel else u

def findBracket44 (v : ℕ) : ℕ :=
  let rhs := 25 * P44 v
  let u0 := if v < 250 then v + 2 else 2 * ((v * 10758986531) / 20000000000) - 1
  advanceBracket44 rhs u0 40

def check44_v (v : ℕ) : Bool :=
  let rhs := 25 * P44 v
  let u := findBracket44 v
  decide (u ≥ 45 ∧ u % 2 = 1 ∧ P44 (u - 2) < rhs ∧ rhs < P44 u)

def stepBase44 (n : ℕ) : Bool := check44_v (2 * n + 45)

def checkBlock (stepFn : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepFn (start + k) && checkBlock stepFn start k

theorem base44_ok : checkBlock stepBase44 0 566 = true := by
  decide +kernel

private lemma check44_v_sound {v : ℕ} (hc : check44_v v = true) :
    ∀ m : ℕ, P44 (2 * m + 45) ≠ 25 * P44 v := by
  simp only [check44_v, decide_eq_true_eq] at hc
  rcases hc with ⟨hu45, hu_odd, hlo, hhi⟩
  intro m heq
  set u := findBracket44 v
  set x := 2 * m + 45
  by_cases hxu : x < u
  · have hle : x ≤ u - 2 := by omega
    have hpm : P44 x ≤ P44 (u - 2) := P44_mono (by omega) hle
    omega
  · have hge : u ≤ x := by omega
    have hpm : P44 u ≤ P44 x := P44_mono (by omega) hge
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

private lemma base44_excl : ∀ n < 566, ∀ m : ℕ, P44 (2 * m + 45) ≠ 25 * P44 (2 * n + 45) := by
  intro n hn m
  have hcell := checkBlock_sound base44_ok n hn
  simp only [Nat.zero_add, stepBase44] at hcell
  exact check44_v_sound hcell m

/-! ## 2. Exact 22th-Power Sandwich & Continued-Fraction Lattice Exclusion (409 ≤ v < 302473307755846) -/

def checkPair44 (v u : ℤ) : Bool :=
  if v < 409 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1 then true
  else if ¬ (M2_lo * (v * v - 646) < D2 * (u * u - 645) ∧
             D2 * (u * u - 646) < M2_hi * (v * v - 645)) then true
  else decide (P44 u.toNat ≠ 25 * P44 v.toNat)

def checkRangeA (pk qk pk1 qk1 B A_lo_w : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let A := A_lo_w + (k : ℤ)
    checkPair44 (A * qk + B * qk1) (A * pk + B * pk1) && checkRangeA pk qk pk1 qk1 B A_lo_w k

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
  checkRangeB pk qk pk1 qk1 det 50

def checkChain (lo : ℤ) : List (ℤ × ℤ × ℤ × ℤ × ℤ) → ℤ → Bool
  | [], hi => decide (hi ≤ lo)
  | (pk, qk, pk1, qk1, det) :: rest, hi =>
    decide (qk ≤ lo) && checkWindow pk qk pk1 qk1 det && checkChain qk1 rest hi

def cfWindows44 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (241, 224, 808, 751, 1),
  (808, 751, 9129, 8485, -1),
  (9129, 8485, 9937, 9236, 1),
  (9937, 9236, 19066, 17721, -1),
  (19066, 17721, 29003, 26957, 1),
  (29003, 26957, 106075, 98592, -1),
  (106075, 98592, 135078, 125549, 1),
  (135078, 125549, 3483025, 3237317, -1),
  (3483025, 3237317, 3618103, 3362866, 1),
  (3618103, 3362866, 21573540, 20051647, -1),
  (21573540, 20051647, 499809523, 464550747, 1),
  (499809523, 464550747, 2020811632, 1878254635, -1),
  (2020811632, 1878254635, 2520621155, 2342805382, 1),
  (2520621155, 2342805382, 29747644337, 27649113837, -1),
  (29747644337, 27649113837, 3572237941595, 3320236465822, 1),
  (3572237941595, 3320236465822, 25035413235502, 23269304374591, -1),
  (25035413235502, 23269304374591, 28607651177097, 26589540840413, 1),
  (28607651177097, 26589540840413, 53643064412599, 49858845215004, -1),
  (53643064412599, 49858845215004, 135893780002295, 126307231270421, 1),
  (135893780002295, 126307231270421, 325430624417189, 302473307755846, -1)
]

theorem cf_chain44_ok : checkChain 409 cfWindows44 302473307755846 = true := by
  decide +kernel

private lemma P44Z_lt_pow22 {x : ℤ} (hx : 45 ≤ x) : P44Z x < (x ^ 2 - 645) ^ 22 := by
  set y := x - 45
  have hy0 : 0 ≤ y := by omega
  have heq : (x ^ 2 - 645) ^ 22 - P44Z x =
      3655344 * y ^ 40 + 6579619200 * y ^ 39 + 5727353118080 * y ^ 38 + 3211851765196800 * y ^ 37 + 1304276691017270784 * y ^ 36 + 408713543397126190080 * y ^ 35 + 102850460637645231006720 * y ^ 34 + 21355951549736943130521600 * y ^ 33 + 3731147387496575459899633664 * y ^ 32 + 556572969341785131905781596160 * y ^ 31 + 71685701732313200094464295567360 * y ^ 30 + 8042462716079895743506115690496000 * y ^ 29 + 791434038075223070668885999024472064 * y ^ 28 + 68694226322420132647850584961990000640 * y ^ 27 + 5282371934763944758089888155117761331200 * y ^ 26 + 361131993170068423371802458080335626240000 * y ^ 25 + 22010102333873513691693289770832703259672576 * y ^ 24 + 1198396732637744561421809079953987517630382080 * y ^ 23 + 58378264604101399339091839040652550235498741760 * y ^ 22 + 2546791116767852206566132985512110490531554918400 * y ^ 21 + 99547998707756209152585081127537717554121126445056 * y ^ 20 + 3486337252729733841308032553321076076304421774950400 * y ^ 19 + 109345984873560519931244576320668325391645912302878720 * y ^ 18 + 3068510353815187134234089259004479994319306472239923200 * y ^ 17 + 76935314769737270850690815900704065540412204108707004416 * y ^ 16 + 1720092135286105785395252729393717939758369530262868459520 * y ^ 15 + 34206577461808716583512587364002020423847119990135277486080 * y ^ 14 + 603143888631057814682954842531272545472911351813337671270400 * y ^ 13 + 9392465104682311006704680457305005488712994403819758064500736 * y ^ 12 + 128555333728285189797287218755352403353231647530344596834877440 * y ^ 11 + 1537380566871505279768084230401236578092684048611570525604413440 * y ^ 10 + 15947227827884323569449214006026309438650851256114317128368128000 * y ^ 9 + 142187160820280063282583859445902968168997528320012656312252891136 * y ^ 8 + 1077285960926211781828500824633267629359623161374745015434042408960 * y ^ 7 + 6834082893523257174587231516378161945195142718586551745071651225600 * y ^ 6 + 35594904845468828101157776577331487723886927249176520084366032896000 * y ^ 5 + 148140711762479968962808670605387252329323571349544799077809520640000 * y ^ 4 + 473472931962333517630210713272511238029951244856590597496399462400000 * y ^ 3 + 1090790334805146246290061993264293013324056278282375050364452864000000 * y ^ 2 + 1612209817617085062467307480095660845202233334691546179819274240000000 * y + 1148158137623181475106412043817683654243007977618220727140352000000000 := by
    have hx_eq : x = 45 + y := by omega
    rw [hx_eq]
    dsimp only [P44Z]
    ring
  have hpos : 0 < (x ^ 2 - 645) ^ 22 - P44Z x := by
    rw [heq]
    positivity
  omega

private lemma pow22_lt_P44Z {x : ℤ} (hx : 409 ≤ x) : (x ^ 2 - 646) ^ 22 < P44Z x := by
  set y := x - 409
  have hy0 : 0 ≤ y := by omega
  have heq : P44Z x - (x ^ 2 - 646) ^ 22 =
      22 * y ^ 42 + 377916 * y ^ 41 + 3164683137 * y ^ 40 + 17214951824840 * y ^ 39 + 68391043367614220 * y ^ 38 + 211518323180208270424 * y ^ 37 + 530118011722957913121053 * y ^ 36 + 1106574415869714073412579988 * y ^ 35 + 1962367414154716814361215652714 * y ^ 34 + 3000839192904982545215458428213004 * y ^ 33 + 4002864895709038879114898935712279683 * y ^ 32 + 4700154085040802044329636899984624434144 * y ^ 31 + 4893555089983986090597453646508791247892624 * y ^ 30 + 4544202644626868917099039097834123855229238176 * y ^ 29 + 3781621755162724181581674779222591839337596539942 * y ^ 28 + 2831119526625796057796982774160413599357857457580648 * y ^ 27 + 1912676425916382437519834613736610013323727774722846980 * y ^ 26 + 1168933284775121750937762902011746020273382307819315894040 * y ^ 25 + 647466725190391252565831392903208010136202681633308453698938 * y ^ 24 + 325474530945271524566517515318664466245708003083268013460228528 * y ^ 23 + 148619447700418481790558527294043524009185222733792710494294208840 * y ^ 22 + 61671763847019082507202928215766348983218343245093595921753879004304 * y ^ 21 + 23256974571687424290244399410907774765024928358179343439742578600082218 * y ^ 20 + 7966934678658423553703352305665617047858570985384518204543234660716013768 * y ^ 19 + 2476973741001712868412729135986172662164890838637786346103838163294878568388 * y ^ 18 + 698006797480850763179744877544056807088442307805727600227479441047614637664248 * y ^ 17 + 177950800347312322008807877539140175957526920994672271782446856275274996380439702 * y ^ 16 + 40943915985356861936273769393375186065573519702010925880318573630409362992631029472 * y ^ 15 + 8476054227110755579364392288780413595888402876738217140015084575866389086668688926352 * y ^ 14 + 1572715838720248467611580611860462882443071454303704401094618050892870905264666161132192 * y ^ 13 + 260317383254322645969364835860538692987737855633238202568555278095424234480566092551435211 * y ^ 12 + 38213293684945383602452170853532027717583824398225938052788734098255577902138073127261234276 * y ^ 11 + 4939000098843766183110253305080611727467594520466727874239478123454745757079195912157027053066 * y ^ 10 + 556987071945738361566990561454527158052867740921477022905092781477151202820211729168765291406236 * y ^ 9 + 54181192036364845143385697888769418919915542283406549200163162832069556204956763942085225053008965 * y ^ 8 + 4479227689978725655009099422080177452976963170102115523403930916213713776266675482254321334859694600 * y ^ 7 + 308557520907244317616638668441305941253489535754247749690669537964081325433499935598405207236979111500 * y ^ 6 + 17234393018152246464910394973273772140017733162448679411749500799953460210676675469166454992171297815000 * y ^ 5 + 750005541474411054817571881900851418789377935962018906074487907612601940796681364479614739092833428615625 * y ^ 4 + 23868658741272043299724541887069086586420172603469257397247523316372509163947674448135730120379791008062500 * y ^ 3 + 494829860187890194119878649776074830940422759771294478543401905715868380055899283683648046786596642967031250 * y ^ 2 + 5051473308090427739995393855816540183926714590840722585187870847015664257501698304790073684015960259398437500 * y + 1434288727636324934652031533938919771981598852532949179512037277686197382283125409606461603300931122021484375 := by
    have hx_eq : x = 409 + y := by omega
    rw [hx_eq]
    dsimp only [P44Z]
    ring
  have hpos : 0 < P44Z x - (x ^ 2 - 646) ^ 22 := by
    rw [heq]
    positivity
  omega

private lemma quad_and_lin_bounds {u v : ℤ} (hv : 409 ≤ v) (hvu : v < u)
    (hPeq : P44Z u = 25 * P44Z v) :
    M2_lo * (v * v - 646) < D2 * (u * u - 645) ∧
    D2 * (u * u - 646) < M2_hi * (v * v - 645) ∧
    A_lo * v ^ 2 - 49 * D1 < D1 * u * v ∧
    D1 * u < A_hi * v := by
  have hu_lo_bnd : 409 ≤ u := by omega
  have hM2_lo_pow : M2_lo ^ 22 < 25 * D2 ^ 22 := by dsimp [M2_lo, D2]; norm_num
  have hM2_hi_pow : 25 * D2 ^ 22 < M2_hi ^ 22 := by dsimp [M2_hi, D2]; norm_num
  have hv_lo_pos : 0 < v ^ 2 - 646 := by nlinarith
  have hv_hi_pos : 0 < v ^ 2 - 645 := by nlinarith
  have hu_lo_pos : 0 < u ^ 2 - 646 := by nlinarith
  have hu_hi_pos : 0 < u ^ 2 - 645 := by nlinarith
  have hD2_pos : 0 < D2 := by dsimp [D2]; norm_num
  have hM2_lo_pos : 0 < M2_lo := by dsimp [M2_lo]; norm_num
  have hM2_hi_pos : 0 < M2_hi := by dsimp [M2_hi]; norm_num
  have hquad_lo : M2_lo * (v ^ 2 - 646) < D2 * (u ^ 2 - 645) := by
    have hpow : (M2_lo * (v ^ 2 - 646)) ^ 22 < (D2 * (u ^ 2 - 645)) ^ 22 := by
      rw [mul_pow, mul_pow]
      have h1 : (v ^ 2 - 646) ^ 22 < P44Z v := pow22_lt_P44Z hv
      have h2 : P44Z u < (u ^ 2 - 645) ^ 22 := P44Z_lt_pow22 (by omega)
      have h3 : 25 * (v ^ 2 - 646) ^ 22 < (u ^ 2 - 645) ^ 22 := by linarith only [h1, h2, hPeq]
      have hD2_r_pos : 0 < D2 ^ 22 := pow_pos hD2_pos 22
      have hv_r_pos : 0 < (v ^ 2 - 646) ^ 22 := pow_pos hv_lo_pos 22
      calc M2_lo ^ 22 * (v ^ 2 - 646) ^ 22
          < (25 * D2 ^ 22) * (v ^ 2 - 646) ^ 22 := mul_lt_mul_of_pos_right hM2_lo_pow hv_r_pos
        _ = D2 ^ 22 * (25 * (v ^ 2 - 646) ^ 22) := by ring
        _ < D2 ^ 22 * (u ^ 2 - 645) ^ 22 := mul_lt_mul_of_pos_left h3 hD2_r_pos
    exact lt_of_pow_lt_pow_left₀ 22 (mul_nonneg (le_of_lt hD2_pos) (le_of_lt hu_hi_pos)) hpow
  have hquad_hi : D2 * (u ^ 2 - 646) < M2_hi * (v ^ 2 - 645) := by
    have hpow : (D2 * (u ^ 2 - 646)) ^ 22 < (M2_hi * (v ^ 2 - 645)) ^ 22 := by
      rw [mul_pow, mul_pow]
      have h1 : (u ^ 2 - 646) ^ 22 < P44Z u := pow22_lt_P44Z hu_lo_bnd
      have h2 : P44Z v < (v ^ 2 - 645) ^ 22 := P44Z_lt_pow22 (by omega)
      have h3 : (u ^ 2 - 646) ^ 22 < 25 * (v ^ 2 - 645) ^ 22 := by linarith only [h1, h2, hPeq]
      have hD2_r_pos : 0 < D2 ^ 22 := pow_pos hD2_pos 22
      have hv_r_pos : 0 < (v ^ 2 - 645) ^ 22 := pow_pos hv_hi_pos 22
      calc D2 ^ 22 * (u ^ 2 - 646) ^ 22
          < D2 ^ 22 * (25 * (v ^ 2 - 645) ^ 22) := mul_lt_mul_of_pos_left h3 hD2_r_pos
        _ = (25 * D2 ^ 22) * (v ^ 2 - 645) ^ 22 := by ring
        _ < M2_hi ^ 22 * (v ^ 2 - 645) ^ 22 := mul_lt_mul_of_pos_right hM2_hi_pow hv_r_pos
    exact lt_of_pow_lt_pow_left₀ 22 (mul_nonneg (le_of_lt hM2_hi_pos) (le_of_lt hv_hi_pos)) hpow
  have hlin_hi : D1 * u < A_hi * v := by
    have hc_cmp : 646 * D2 < 645 * M2_hi := by dsimp [D2, M2_hi]; norm_num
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
  have hlin_lo : A_lo * v ^ 2 - 49 * D1 < D1 * u * v := by
    have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
    have hA_lo_pos : 0 < A_lo := by dsimp [A_lo]; norm_num
    have hc4 : 0 < D1 ^ 2 * M2_lo - D2 * A_lo ^ 2 := by dsimp [D1, M2_lo, D2, A_lo]; norm_num
    have hc2 : 0 < (D1 ^ 2 * (645 * D2 - 646 * M2_lo) + 98 * D1 * D2 * A_lo) * 409 ^ 2 - 2401 * D1 ^ 2 * D2 := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hc2_pos : 0 < D1 ^ 2 * (645 * D2 - 646 * M2_lo) + 98 * D1 * D2 * A_lo := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hv_sq_ge : 409 ^ 2 ≤ v ^ 2 := by nlinarith only [hv]
    have hv_sq_pos : 0 < v ^ 2 := by positivity
    have hpoly_pos : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
        (D1 ^ 2 * (645 * D2 - 646 * M2_lo) + 98 * D1 * D2 * A_lo) * v ^ 2 - 2401 * D1 ^ 2 * D2 := by
      have hv4_pos : 0 < v ^ 4 := by positivity
      have h1 : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 := mul_pos hc4 hv4_pos
      have h2 : (D1 ^ 2 * (645 * D2 - 646 * M2_lo) + 98 * D1 * D2 * A_lo) * 409 ^ 2 ≤
          (D1 ^ 2 * (645 * D2 - 646 * M2_lo) + 98 * D1 * D2 * A_lo) * v ^ 2 :=
        mul_le_mul_of_nonneg_left hv_sq_ge (le_of_lt hc2_pos)
      linarith only [h1, h2, hc2]
    have hsq_le : D2 * (A_lo * v ^ 2 - 49 * D1) ^ 2 <
        D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 646) + 645 * D2) := by
      have hid : D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 646) + 645 * D2) -
          D2 * (A_lo * v ^ 2 - 49 * D1) ^ 2 =
          (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
          (D1 ^ 2 * (645 * D2 - 646 * M2_lo) + 98 * D1 * D2 * A_lo) * v ^ 2 - 2401 * D1 ^ 2 * D2 := by
        ring
      linarith only [hid, hpoly_pos]
    have hmul_u2 : M2_lo * (v ^ 2 - 646) + 645 * D2 < D2 * u ^ 2 := by linarith only [hquad_lo]
    have hD1v_sq_pos : 0 < D1 ^ 2 * v ^ 2 := mul_pos (pow_pos hD1_pos 2) hv_sq_pos
    have hsq_lt : D2 * (A_lo * v ^ 2 - 49 * D1) ^ 2 < D2 * (D1 * u * v) ^ 2 := by
      calc D2 * (A_lo * v ^ 2 - 49 * D1) ^ 2
          < D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 646) + 645 * D2) := hsq_le
        _ < D1 ^ 2 * v ^ 2 * (D2 * u ^ 2) := mul_lt_mul_of_pos_left hmul_u2 hD1v_sq_pos
        _ = D2 * (D1 * u * v) ^ 2 := by ring
    have hsq' : (A_lo * v ^ 2 - 49 * D1) ^ 2 < (D1 * u * v) ^ 2 :=
      lt_of_mul_lt_mul_left hsq_lt (le_of_lt hD2_pos)
    have hrhs_pos : 0 < D1 * u * v := mul_pos (mul_pos hD1_pos (by omega)) (by omega)
    nlinarith only [hsq', hrhs_pos]
  refine ⟨?_, ?_, hlin_lo, hlin_hi⟩
  · simpa [sq] using hquad_lo
  · simpa [sq] using hquad_hi

private lemma checkRangeA_sound {pk qk pk1 qk1 B A_lo_w : ℤ} {k : ℕ}
    (h : checkRangeA pk qk pk1 qk1 B A_lo_w k = true) :
    ∀ t < k, checkPair44 ((A_lo_w + (t : ℤ)) * qk + B * qk1) ((A_lo_w + (t : ℤ)) * pk + B * pk1) = true := by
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
    (hv_ge : (409 : ℤ) ≤ ((2 * n + 45 : ℕ) : ℤ))
    (hv_lo : qk ≤ ((2 * n + 45 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 45 : ℕ) : ℤ) ≤ qk1)
    (hmn : n < m)
    (hmid : P44 (2 * m + 45) = 25 * P44 (2 * n + 45)) : False := by
  simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hqk_pos, hqk_lt, hdet_pm, hdet_eq, herr_lo, herr_hi⟩, hRB⟩
  set u : ℤ := ((2 * m + 45 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 45 : ℕ) : ℤ)
  have hPeq : P44Z u = 25 * P44Z v := by
    have hzm : (P44 (2 * m + 45) : ℤ) = P44Z u := P44_cast (by omega)
    have hzn : (P44 (2 * n + 45) : ℤ) = P44Z v := P44_cast (by omega)
    have hmidz : (P44 (2 * m + 45) : ℤ) = 25 * (P44 (2 * n + 45) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  obtain ⟨hquad_lo, hquad_hi, hlin_lo, hlin_hi⟩ :=
    quad_and_lin_bounds (by omega) (by omega) hPeq
  set b : ℤ := qk * u - pk * v
  have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
  have hv_pos : 0 < v := by omega
  have hb_lo : -49 ≤ b := by
    have hmul : qk * (A_lo * v ^ 2 - 49 * D1) < qk * (D1 * u * v) :=
      mul_lt_mul_of_pos_left hlin_lo hqk_pos
    have h1 : (qk * A_lo - D1 * pk) * v ^ 2 - 49 * D1 * qk < (D1 * v) * b := by
      have hrhs : (D1 * v) * b = qk * (D1 * u * v) - D1 * pk * v ^ 2 := by dsimp [b]; ring
      have hlhs : (qk * A_lo - D1 * pk) * v ^ 2 - 49 * D1 * qk =
          qk * (A_lo * v ^ 2 - 49 * D1) - D1 * pk * v ^ 2 := by ring
      linarith only [hmul, hrhs, hlhs]
    have h2 : -(D1 * v) < (qk * A_lo - D1 * pk) * v ^ 2 := by
      by_cases hneg : qk * A_lo - D1 * pk < 0
      · have hle : (qk * A_lo - D1 * pk) * qk1 ≤ (qk * A_lo - D1 * pk) * v := by
          nlinarith only [hneg, hv_hi]
        have hlt : -D1 < (qk * A_lo - D1 * pk) * v := lt_of_lt_of_le herr_lo hle
        nlinarith only [hlt, hv_pos]
      · have hnn : 0 ≤ (qk * A_lo - D1 * pk) * v ^ 2 := by nlinarith only [hneg, hv_pos]
        nlinarith only [hnn, hD1_pos, hv_pos]
    have h3 : -49 * (D1 * v) ≤ -49 * D1 * qk := by nlinarith only [hv_lo, hD1_pos]
    have h4 : (D1 * v) * (-50) < (D1 * v) * b := by linarith only [h1, h2, h3]
    have h5 : -50 < b := lt_of_mul_lt_mul_left h4 (mul_nonneg (le_of_lt hD1_pos) (le_of_lt hv_pos))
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
  have hj_lt : j < 50 := by omega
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
  dsimp only [checkPair44] at hpair
  have hcond1 : ¬ (v < 409 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1) := by omega
  have hcond2 : ¬ ¬ (M2_lo * (v * v - 646) < D2 * (u * u - 645) ∧
      D2 * (u * u - 646) < M2_hi * (v * v - 645)) := not_not.mpr ⟨hquad_lo, hquad_hi⟩
  simp only [hcond1, hcond2, ↓reduceIte, decide_eq_true_eq] at hpair
  have hu_toNat : u.toNat = 2 * m + 45 := by dsimp [u]; omega
  have hv_toNat : v.toNat = 2 * n + 45 := by dsimp [v]; omega
  rw [hu_toNat, hv_toNat] at hpair
  exact hpair hmid

private lemma checkChain_sound {lo hi : ℤ} {ws : List (ℤ × ℤ × ℤ × ℤ × ℤ)} {m n : ℕ}
    (hc : checkChain lo ws hi = true)
    (hv_ge : (409 : ℤ) ≤ ((2 * n + 45 : ℕ) : ℤ))
    (hv_lo : lo ≤ ((2 * n + 45 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 45 : ℕ) : ℤ) < hi)
    (hmn : n < m)
    (hmid : P44 (2 * m + 45) = 25 * P44 (2 * n + 45)) : False := by
  induction ws generalizing lo with
  | nil =>
    simp only [checkChain, decide_eq_true_eq] at hc
    omega
  | cons w rest ih =>
    rcases w with ⟨pk, qk, pk1, qk1, det⟩
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hle : ((2 * n + 45 : ℕ) : ℤ) ≤ qk1
    · exact checkWindow_sound hc.1.2 hv_ge (le_trans hc.1.1 hv_lo) hle hmn hmid
    · exact ih hc.2 (by omega)

/-! ## 3. Exact Square Completion, Modular Divisibility, and Level-1 Asymptotic Bound -/

private lemma P44Z_eq (x : ℤ) : P44Z x = Q44Z x ^ 2 + R44Z x := by
  dsimp only [P44Z, Q44Z, R44Z]
  ring

private lemma Q44Z_shift45 (y : ℤ) :
    Q44Z (45 + y) = y ^ 22 + 990 * y ^ 21 + 460680 * y ^ 20 + 133947000 * y ^ 19 + 27287324328 * y ^ 18 + 4139370805680 * y ^ 17 + 485097604634720 * y ^ 16 + 44969778098150400 * y ^ 15 + 3349342842213573216 * y ^ 14 + 202435049709472726080 * y ^ 13 + 9987011072545343731200 * y ^ 12 + 403154867286015270624000 * y ^ 11 + 13308848546808648766437120 * y ^ 10 + 358011758548599195991104000 * y ^ 9 + 7795026957001195943952307200 * y ^ 8 + 135946374461146134832776192000 * y ^ 7 + 1870609733737309928737880225280 * y ^ 6 + 19876268898742308915586265625600 * y ^ 5 + 158130528055731191635004705689600 * y ^ 4 + 899557760232973058101349718528000 * y ^ 3 + 3399110812762603388718930815741952 * y ^ 2 + 7459340747515196797317437314375680 * y + 6879817127986242985118956897320960 := by
  dsimp only [Q44Z]
  ring

private lemma negR44Z_shift45 (y : ℤ) :
    -R44Z (45 + y) = 19047639486192051525713556646166528 * y ^ 20 + 17142875537572846373142200981549875200 * y ^ 19 + 7227623994649683543462133353395683983360 * y ^ 18 + 1896942617817552084964450919659715336601600 * y ^ 17 + 347370826833528264674926448039498165877473280 * y ^ 16 + 47145263760241742776482140725728704325589401600 * y ^ 15 + 4916933417766205206808678967548372099785451110400 * y ^ 14 + 403191268084009719182853582601471186542633418752000 * y ^ 13 + 26377838775781968774432399976282618807199722448879616 * y ^ 12 + 1389062939168471671921092115513252831420171932417392640 * y ^ 11 + 59138171234052155616579924864637004328250148660198768640 * y ^ 10 + 2036715632999799287924479762471716069127813219830202368000 * y ^ 9 + 56570055501425908297518687509278659728955934856687707488256 * y ^ 8 + 1258468532288359456824993578454060528654736423341365825372160 * y ^ 7 + 22168513404857934694437542499906216267456033471367801837977600 * y ^ 6 + 303914798168891691345921411993306022620798028639452021129216000 * y ^ 5 + 3160148691601030593883096132858121277167529235146790577639522304 * y ^ 4 + 23965591608951524940729492161285635441029492468096660658685214720 * y ^ 3 + 124389110775039660876615160340794609160187274023593455368001290240 * y ^ 2 + 392956838192457164462978443177050129043148222710077950248196505600 * y + 567075614271785246084624951627737601094455108572156560777255321600 := by
  dsimp only [R44Z]
  ring

private lemma Q44Z_pos {v : ℤ} (hv : 45 ≤ v) : 0 < Q44Z v := by
  set y := v - 45
  have hy0 : 0 ≤ y := by omega
  have hsh := Q44Z_shift45 y
  rw [show 45 + y = v by omega] at hsh
  rw [hsh]
  positivity

private lemma R44Z_lt_of_lt {v u : ℤ} (hv : 45 ≤ v) (hvu : v < u) : R44Z u < R44Z v := by
  set xlo := v - 45
  set xhi := u - 45
  have hx0 : 0 ≤ xlo := by omega
  have hlt : xlo < xhi := by omega
  have h1 := negR44Z_shift45 xlo
  have h2 := negR44Z_shift45 xhi
  rw [show 45 + xlo = v by omega] at h1
  rw [show 45 + xhi = u by omega] at h2
  have hneg : -R44Z v < -R44Z u := by
    rw [h1, h2]
    have hpow20 : xlo ^ 20 ≤ xhi ^ 20 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 20
    have hm20 : (19047639486192051525713556646166528 : ℤ) * xlo ^ 20 ≤ (19047639486192051525713556646166528 : ℤ) * xhi ^ 20 := by linarith only [hpow20]
    have hpow19 : xlo ^ 19 ≤ xhi ^ 19 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 19
    have hm19 : (17142875537572846373142200981549875200 : ℤ) * xlo ^ 19 ≤ (17142875537572846373142200981549875200 : ℤ) * xhi ^ 19 := by linarith only [hpow19]
    have hpow18 : xlo ^ 18 ≤ xhi ^ 18 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 18
    have hm18 : (7227623994649683543462133353395683983360 : ℤ) * xlo ^ 18 ≤ (7227623994649683543462133353395683983360 : ℤ) * xhi ^ 18 := by linarith only [hpow18]
    have hpow17 : xlo ^ 17 ≤ xhi ^ 17 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 17
    have hm17 : (1896942617817552084964450919659715336601600 : ℤ) * xlo ^ 17 ≤ (1896942617817552084964450919659715336601600 : ℤ) * xhi ^ 17 := by linarith only [hpow17]
    have hpow16 : xlo ^ 16 ≤ xhi ^ 16 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 16
    have hm16 : (347370826833528264674926448039498165877473280 : ℤ) * xlo ^ 16 ≤ (347370826833528264674926448039498165877473280 : ℤ) * xhi ^ 16 := by linarith only [hpow16]
    have hpow15 : xlo ^ 15 ≤ xhi ^ 15 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 15
    have hm15 : (47145263760241742776482140725728704325589401600 : ℤ) * xlo ^ 15 ≤ (47145263760241742776482140725728704325589401600 : ℤ) * xhi ^ 15 := by linarith only [hpow15]
    have hpow14 : xlo ^ 14 ≤ xhi ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 14
    have hm14 : (4916933417766205206808678967548372099785451110400 : ℤ) * xlo ^ 14 ≤ (4916933417766205206808678967548372099785451110400 : ℤ) * xhi ^ 14 := by linarith only [hpow14]
    have hpow13 : xlo ^ 13 ≤ xhi ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 13
    have hm13 : (403191268084009719182853582601471186542633418752000 : ℤ) * xlo ^ 13 ≤ (403191268084009719182853582601471186542633418752000 : ℤ) * xhi ^ 13 := by linarith only [hpow13]
    have hpow12 : xlo ^ 12 ≤ xhi ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 12
    have hm12 : (26377838775781968774432399976282618807199722448879616 : ℤ) * xlo ^ 12 ≤ (26377838775781968774432399976282618807199722448879616 : ℤ) * xhi ^ 12 := by linarith only [hpow12]
    have hpow11 : xlo ^ 11 ≤ xhi ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 11
    have hm11 : (1389062939168471671921092115513252831420171932417392640 : ℤ) * xlo ^ 11 ≤ (1389062939168471671921092115513252831420171932417392640 : ℤ) * xhi ^ 11 := by linarith only [hpow11]
    have hpow10 : xlo ^ 10 ≤ xhi ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 10
    have hm10 : (59138171234052155616579924864637004328250148660198768640 : ℤ) * xlo ^ 10 ≤ (59138171234052155616579924864637004328250148660198768640 : ℤ) * xhi ^ 10 := by linarith only [hpow10]
    have hpow9 : xlo ^ 9 ≤ xhi ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 9
    have hm9 : (2036715632999799287924479762471716069127813219830202368000 : ℤ) * xlo ^ 9 ≤ (2036715632999799287924479762471716069127813219830202368000 : ℤ) * xhi ^ 9 := by linarith only [hpow9]
    have hpow8 : xlo ^ 8 ≤ xhi ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 8
    have hm8 : (56570055501425908297518687509278659728955934856687707488256 : ℤ) * xlo ^ 8 ≤ (56570055501425908297518687509278659728955934856687707488256 : ℤ) * xhi ^ 8 := by linarith only [hpow8]
    have hpow7 : xlo ^ 7 ≤ xhi ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 7
    have hm7 : (1258468532288359456824993578454060528654736423341365825372160 : ℤ) * xlo ^ 7 ≤ (1258468532288359456824993578454060528654736423341365825372160 : ℤ) * xhi ^ 7 := by linarith only [hpow7]
    have hpow6 : xlo ^ 6 ≤ xhi ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 6
    have hm6 : (22168513404857934694437542499906216267456033471367801837977600 : ℤ) * xlo ^ 6 ≤ (22168513404857934694437542499906216267456033471367801837977600 : ℤ) * xhi ^ 6 := by linarith only [hpow6]
    have hpow5 : xlo ^ 5 ≤ xhi ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 5
    have hm5 : (303914798168891691345921411993306022620798028639452021129216000 : ℤ) * xlo ^ 5 ≤ (303914798168891691345921411993306022620798028639452021129216000 : ℤ) * xhi ^ 5 := by linarith only [hpow5]
    have hpow4 : xlo ^ 4 ≤ xhi ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 4
    have hm4 : (3160148691601030593883096132858121277167529235146790577639522304 : ℤ) * xlo ^ 4 ≤ (3160148691601030593883096132858121277167529235146790577639522304 : ℤ) * xhi ^ 4 := by linarith only [hpow4]
    have hpow3 : xlo ^ 3 ≤ xhi ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 3
    have hm3 : (23965591608951524940729492161285635441029492468096660658685214720 : ℤ) * xlo ^ 3 ≤ (23965591608951524940729492161285635441029492468096660658685214720 : ℤ) * xhi ^ 3 := by linarith only [hpow3]
    have hpow2 : xlo ^ 2 ≤ xhi ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 2
    have hm2 : (124389110775039660876615160340794609160187274023593455368001290240 : ℤ) * xlo ^ 2 ≤ (124389110775039660876615160340794609160187274023593455368001290240 : ℤ) * xhi ^ 2 := by linarith only [hpow2]
    have hlt1 : (392956838192457164462978443177050129043148222710077950248196505600 : ℤ) * xlo < (392956838192457164462978443177050129043148222710077950248196505600 : ℤ) * xhi := by linarith only [hlt]
    linarith only [hm20, hm19, hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]
  omega

private lemma negR44_s5_strictMono {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    negR44_s5 a < negR44_s5 b := by
  have hx0 : 0 ≤ a := ha
  dsimp only [negR44_s5]
  have hpow20 : a ^ 20 ≤ b ^ 20 := pow_le_pow_left₀ hx0 (le_of_lt hab) 20
  have hm20 : (19047639486192051525713556646166528 : ℤ) * a ^ 20 ≤ (19047639486192051525713556646166528 : ℤ) * b ^ 20 := by linarith only [hpow20]
  have hpow19 : a ^ 19 ≤ b ^ 19 := pow_le_pow_left₀ hx0 (le_of_lt hab) 19
  have hm19 : (137143004300582770985137607852399001600 : ℤ) * a ^ 19 ≤ (137143004300582770985137607852399001600 : ℤ) * b ^ 19 := by linarith only [hpow19]
  have hpow18 : a ^ 18 ≤ b ^ 18 := pow_le_pow_left₀ hx0 (le_of_lt hab) 18
  have hm18 : (462567935657579746781576534617323774935040 : ℤ) * a ^ 18 ≤ (462567935657579746781576534617323774935040 : ℤ) * b ^ 18 := by linarith only [hpow18]
  have hpow17 : a ^ 17 ≤ b ^ 17 := pow_le_pow_left₀ hx0 (le_of_lt hab) 17
  have hm17 : (971234620322586667501798870865774252340019200 : ℤ) * a ^ 17 ≤ (971234620322586667501798870865774252340019200 : ℤ) * b ^ 17 := by linarith only [hpow17]
  have hpow16 : a ^ 16 ≤ b ^ 16 := pow_le_pow_left₀ hx0 (le_of_lt hab) 16
  have hm16 : (1422830906710131772108498731169784487434130554880 : ℤ) * a ^ 16 ≤ (1422830906710131772108498731169784487434130554880 : ℤ) * b ^ 16 := by linarith only [hpow16]
  have hpow15 : a ^ 15 ≤ b ^ 15 := pow_le_pow_left₀ hx0 (le_of_lt hab) 15
  have hm15 : (1544856002895601427299766787300678183340913511628800 : ℤ) * a ^ 15 ≤ (1544856002895601427299766787300678183340913511628800 : ℤ) * b ^ 15 := by linarith only [hpow15]
  have hpow14 : a ^ 14 ≤ b ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hab) 14
  have hm14 : (1288944593866904097733654339269000455726157295884697600 : ℤ) * a ^ 14 ≤ (1288944593866904097733654339269000455726157295884697600 : ℤ) * b ^ 14 := by linarith only [hpow14]
  have hpow13 : a ^ 13 ≤ b ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hab) 13
  have hm13 : (845553374244917150603759756459840501800256759402594304000 : ℤ) * a ^ 13 ≤ (845553374244917150603759756459840501800256759402594304000 : ℤ) * b ^ 13 := by linarith only [hpow13]
  have hpow12 : a ^ 12 ≤ b ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hab) 12
  have hm12 : (442546698754469659033907651800488372774052098664902275629056 : ℤ) * a ^ 12 ≤ (442546698754469659033907651800488372774052098664902275629056 : ℤ) * b ^ 12 := by linarith only [hpow12]
  have hpow11 : a ^ 11 ≤ b ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hab) 11
  have hm11 : (186436871744194477037610379022902348922782490138431987824721920 : ℤ) * a ^ 11 ≤ (186436871744194477037610379022902348922782490138431987824721920 : ℤ) * b ^ 11 := by linarith only [hpow11]
  have hpow10 : a ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hab) 10
  have hm10 : (63499127848875492482878373165938290125311209350672982042067599360 : ℤ) * a ^ 10 ≤ (63499127848875492482878373165938290125311209350672982042067599360 : ℤ) * b ^ 10 := by linarith only [hpow10]
  have hpow9 : a ^ 9 ≤ b ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hab) 9
  have hm9 : (17495254069972152632399456595259737283803266046334355687243513856000 : ℤ) * a ^ 9 ≤ (17495254069972152632399456595259737283803266046334355687243513856000 : ℤ) * b ^ 9 := by linarith only [hpow9]
  have hpow8 : a ^ 8 ≤ b ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hab) 8
  have hm8 : (3887464612984466520079004812819128641385247430953282408756381185212416 : ℤ) * a ^ 8 ≤ (3887464612984466520079004812819128641385247430953282408756381185212416 : ℤ) * b ^ 8 := by linarith only [hpow8]
  have hpow7 : a ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hab) 7
  have hm7 : (691850392220623860295125941103385626749000168160150689785020701296558080 : ℤ) * a ^ 7 ≤ (691850392220623860295125941103385626749000168160150689785020701296558080 : ℤ) * b ^ 7 := by linarith only [hpow7]
  have hpow6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hab) 6
  have hm6 : (97498153036597695527642110107348256702286697346463806752279022367303270400 : ℤ) * a ^ 6 ≤ (97498153036597695527642110107348256702286697346463806752279022367303270400 : ℤ) * b ^ 6 := by linarith only [hpow6]
  have hpow5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hab) 5
  have hm5 : (10693051342076563446963066367978631479919933377967864267661997753302515712000 : ℤ) * a ^ 5 ≤ (10693051342076563446963066367978631479919933377967864267661997753302515712000 : ℤ) * b ^ 5 := by linarith only [hpow5]
  have hpow4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hab) 4
  have hm4 : (889502779370610116566932228528518063288240673789008890450588281912857066471424 : ℤ) * a ^ 4 ≤ (889502779370610116566932228528518063288240673789008890450588281912857066471424 : ℤ) * b ^ 4 := by linarith only [hpow4]
  have hpow3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hab) 3
  have hm3 : (53965714719893786706450321094952962770233042781839546591930123855403573376450560 : ℤ) * a ^ 3 ≤ (53965714719893786706450321094952962770233042781839546591930123855403573376450560 : ℤ) * b ^ 3 := by linarith only [hpow3]
  have hpow2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hab) 2
  have hm2 : (2240795011741663862479358493317960820572212920232860076286468157201622986035036160 : ℤ) * a ^ 2 ≤ (2240795011741663862479358493317960820572212920232860076286468157201622986035036160 : ℤ) * b ^ 2 := by linarith only [hpow2]
  have hlt1 : (56631048641799628057980799411394538156875154154009287353596652169536615159640883200 : ℤ) * a < (56631048641799628057980799411394538156875154154009287353596652169536615159640883200 : ℤ) * b := by linarith only [hab]
  linarith only [hm20, hm19, hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]

private lemma negR44_s5_eval (u : ℤ) : -8 ^ 20 * R44Z u = negR44_s5 (8 * u - 360) := by
  dsimp only [R44Z, negR44_s5]
  ring

private lemma Q44Z_2adic (a : ℤ) : ∃ m : ℤ, Q44Z (2 * a + 1) = 16384 * m + 0 := by
  refine ⟨256 * a ^ 22 + 2816 * a ^ 21 - 439296 * a ^ 20 - 4491520 * a ^ 19 + 315407488 * a ^ 18 + 2967237504 * a ^ 17 - 123698050432 * a ^ 16 - 1057425729536 * a ^ 15 + 29036072747616 * a ^ 14 + 221995780965024 * a ^ 13 - 4207303730441664 * a ^ 12 - 28178766143055264 * a ^ 11 + 374870874064417456 * a ^ 10 + 2138079072073312016 * a ^ 9 - 19870360817500485072 * a ^ 8 - 92629185490567250624 * a ^ 7 + 579284939115892452278 * a ^ 6 + 2071356633987124676610 * a ^ 5 - 9900025861121797466736 * a ^ 4 - 23364816237392930083806 * a ^ 3 - 679281636665951227097637 * a ^ 2 - 667237898588642484538963 * a - 323838557011412576581552577, ?_⟩
  dsimp only [Q44Z]
  ring

private lemma Q44Z_modEq {m x y : ℤ} (h : x ≡ y [ZMOD m]) : Q44Z x ≡ Q44Z y [ZMOD m] := by
  dsimp only [Q44Z]
  have ht0 : x ^ 22 ≡ y ^ 22 [ZMOD m] := h.pow 22
  have ht1 : (7095 : ℤ) * x ^ 20 ≡ (7095 : ℤ) * y ^ 20 [ZMOD m] := (h.pow 20).mul_left 7095
  have ht2 : (21053703 : ℤ) * x ^ 18 ≡ (21053703 : ℤ) * y ^ 18 [ZMOD m] := (h.pow 18).mul_left 21053703
  have ht3 : (34111428505 : ℤ) * x ^ 16 ≡ (34111428505 : ℤ) * y ^ 16 [ZMOD m] := (h.pow 16).mul_left 34111428505
  have ht4 : (33065294519466 : ℤ) * x ^ 14 ≡ (33065294519466 : ℤ) * y ^ 14 [ZMOD m] := (h.pow 14).mul_left 33065294519466
  have ht5 : (19776463870990950 : ℤ) * x ^ 12 ≡ (19776463870990950 : ℤ) * y ^ 12 [ZMOD m] := (h.pow 12).mul_left 19776463870990950
  have ht6 : (7270354485063825870 : ℤ) * x ^ 10 ≡ (7270354485063825870 : ℤ) * y ^ 10 [ZMOD m] := (h.pow 10).mul_left 7270354485063825870
  have ht7 : (1589178551517494284050 : ℤ) * x ^ 8 ≡ (1589178551517494284050 : ℤ) * y ^ 8 [ZMOD m] := (h.pow 8).mul_left 1589178551517494284050
  have ht8 : (191285343844606011438405 : ℤ) * x ^ 6 ≡ (191285343844606011438405 : ℤ) * y ^ 6 [ZMOD m] := (h.pow 6).mul_left 191285343844606011438405
  have ht9 : (12897181158980174844612275 : ℤ) * x ^ 4 ≡ (12897181158980174844612275 : ℤ) * y ^ 4 [ZMOD m] := (h.pow 4).mul_left 12897181158980174844612275
  have ht10 : (2707779605851791841492351173 : ℤ) * x ^ 2 ≡ (2707779605851791841492351173 : ℤ) * y ^ 2 [ZMOD m] := (h.pow 2).mul_left 2707779605851791841492351173
  have ht11 : (5303050430991388786836734584965 : ℤ) ≡ (5303050430991388786836734584965 : ℤ) [ZMOD m] := Int.ModEq.refl 5303050430991388786836734584965
  have ha1 := ht0.sub ht1
  have ha2 := ha1.add ht2
  have ha3 := ha2.sub ht3
  have ha4 := ha3.add ht4
  have ha5 := ha4.sub ht5
  have ha6 := ha5.add ht6
  have ha7 := ha6.sub ht7
  have ha8 := ha7.add ht8
  have ha9 := ha8.sub ht9
  have ha10 := ha9.sub ht10
  have ha11 := ha10.sub ht11
  exact ha11

private lemma Q44Z_121_dvd (x : ℤ) : (121 : ℤ) ∣ Q44Z x := by
  have hcheck : ∀ r : Fin 121, Q44Z (r : ℤ) % 121 = 0 := by decide +kernel
  have hmod : Q44Z x ≡ Q44Z (x % 121) [ZMOD 121] :=
    Q44Z_modEq (Int.mod_modEq x 121).symm
  have hr0 : 0 ≤ x % 121 := Int.emod_nonneg x (by norm_num)
  have hrlt : x % 121 < 121 := Int.emod_lt_of_pos x (by norm_num)
  have hval := hcheck ⟨(x % 121).toNat, by omega⟩
  have hcast : ((⟨(x % 121).toNat, by omega⟩ : Fin 121) : ℤ) = x % 121 := by
    simp only; omega
  rw [hcast] at hval
  rw [Int.ModEq] at hmod
  exact Int.dvd_of_emod_eq_zero (by omega)

private lemma Q44Z_diff_1982464_dvd (a b : ℤ) :
    (1982464 : ℤ) ∣ 5 * Q44Z (2 * b + 1) - Q44Z (2 * a + 1) := by
  obtain ⟨ka, hka⟩ := Q44Z_2adic a
  obtain ⟨kb, hkb⟩ := Q44Z_2adic b
  obtain ⟨q121a, hq121a⟩ := Q44Z_121_dvd (2 * a + 1)
  obtain ⟨q121b, hq121b⟩ := Q44Z_121_dvd (2 * b + 1)
  set Z := 5 * Q44Z (2 * b + 1) - Q44Z (2 * a + 1)
  have h_16384 : Z = 16384 * (5 * kb - ka + 0) := by linarith only [hka, hkb]
  have h_121 : Z = 121 * (5 * q121b - q121a) := by linarith only [hq121a, hq121b]
  refine ⟨(42) * (5 * q121b - q121a) + (-5687) * (5 * kb - ka + 0), ?_⟩
  calc Z = ((42) * 16384 + (-5687) * 121) * Z := by ring
    _ = (42) * 16384 * Z + (-5687) * 121 * Z := by ring
    _ = (42) * 16384 * (121 * (5 * q121b - q121a)) + (-5687) * 121 * (16384 * (5 * kb - ka + 0)) := by
        rw [← h_121, ← h_16384]
    _ = 1982464 * ((42) * (5 * q121b - q121a) + (-5687) * (5 * kb - ka + 0)) := by ring

private lemma P44Z_prod_scaled5 (u : ℤ) :
    8 ^ 44 * P44Z u =
      ∏ j ∈ Finset.Icc (1 : ℕ) 22, ((8 * u) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2) := by
  have hIcc : Finset.Icc (1 : ℕ) 22 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  dsimp only [P44Z]
  ring

private lemma P44Z_hom65_gt {v : ℤ} (hv : 302473307755846 ≤ v) :
    25 * 8 ^ 44 * P44Z v <
      ∏ j ∈ Finset.Icc (1 : ℕ) 22, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2) := by
  set y := v - 302473307755846
  have hy0 : 0 ≤ y := by omega
  have hprod : (∏ j ∈ Finset.Icc (1 : ℕ) 22, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 8 ^ 44 * P44Z v = 833660783019148217491472099191373530977761 * y ^ 44 + 11095045921789736450266444204503063915190582164925924595464 * y ^ 43 + 72153037652835146985289777244143494961970766897912998562363887015197273736 * y ^ 42 + 305541151488792096251031192908290764354972919603884021137398066739619897501380489302508704 * y ^ 41 + 947284938150036003761269892734171480087615443075971194882280050564858328571879075664865034720508952062832 * y ^ 40 + 2292227269036267068701502849053996490797079116041584403338446672363006813295175323824567555796574128512226592576478364928 * y ^ 39 + 4506694167258069901382619526522316485498441420959764027701852347833333552847819967237436764516147828801982628951636705694124040447791872 * y ^ 38 + 7399982612707428404577271468960089238520611791014862397303016993731523830508623067915822035160495378220037464927204397874286965383780694866347424068608 * y ^ 37 + 10352124634181305497832395768663724388670670713070026358827355696230520176367581868691265321695033982763140582532194798524820227017611268192635412619291021545466737408 * y ^ 36 + 12524965521606386831016196448363411354531431085324793927174464429333892917068748360717639631332675006111287617168657497545435368261219878693446847938613074627950381290462655300749312 * y ^ 35 + 13259637127968731033599870583621688733572385453456731556883585531782751396261056919306462949291738928482414668311118905573844014974154440135274163550077169061675874382445835436224265544012197849088 * y ^ 34 + 12396666750829413672764233729979477752599337058229712296291457166530558153895158691084669758996861413305332301099178096499773967839814525625104297336804258317543318155424916477314793599107214364411280138023903232 * y ^ 33 + 10311567192493293989403412175906585549829871877196122669541566916667939328405975061248562266519570109724900792443140020562576335911476096689947363426019273503344598963594388922391060129600476291094994500889513671900637977268224 * y ^ 32 + 7677474059963345291016269100324778605288963881058285077571520610738369750775641449747170121738091325041733304682678425161869021693880012927736926704537553061981713085869668913886522081254408263413273465000221831407712338327722382171648557056 * y ^ 31 + 5142082871280809973270879470482423626922505488147484338070826917084004588371546681391782353025157578930346035373596622919983326943306152450973495129882438774223969568773379574148827321394435410082061194641421442016393228357299878569169470194806685224402944 * y ^ 30 + 3110685629661969376359879225187402698811465706818669465014433509242600828541095394854982569343467225791164203187128757752476022659037806607337896444084083984369867530023553466991004455626189494572140302740539794214434089062436154523840127350894180900581162605349008572416 * y ^ 29 + 1705380111373783833455978415680371196275680491030675439252922634385182217174512516842364725452388150776353583047661112968255075292206726279508778796496176551970216000830372708901025494021305676216007914643464507286053640901320206265490049577635694109245788392067405554344991045845647360 * y ^ 28 + 849605586559489438609405250046425288689724863306766532967043868491145678925110981839196816881713986615480786884503861353796676835038942842270964895453583755172807769859315400684494814031363058286079936726821816022630118519837977377409882751344603133149441303546915167211982655646035783401846661447680 * y ^ 27 + 385474518081741760359606211437718624183956671927878523196665471713987321163370540330897295463159880182587004482037096852569772701302305228547705795818094412684140275194523692812341044460816798487345160544019323201433543849193159747638908920575159657794261751438754676173028195421042028999739982869509218414147665920 * y ^ 26 + 159552082422850135706293596875357458790456189980348939269125702167864772430540557122873627231691294594345976019277006590460502169028304958664359422781023324500240528342392354639908128621589459410641738885700460651267840239296666168243496510133151753008803506131310259700410395301212627638783591779737444267339743456370407904378880 * y ^ 25 + 60325307662216070254328735649052093672134550746067393558832668891897335429624810516307021718893808042308536287516851792938825812786553367275277333400994802762312711723236482675754294926992399869736204407660294980533261546741994462089403876679639296816847938680478627471898594702804872381261680080594623442177163793278850302437207536235062493184 * y ^ 24 + 20853480399976658529858870319001712949862268811931752431401209909314062478840695338095117574651967580489007065412377107934352295289541812568876341932386330092551365546502332172727098134323844645558196820674846577578499391168193363189975819496770152503973816637663312015965192522163964001989032635967387179893096378110788238640062169287941951948551093449916416 * y ^ 23 + 6594331249111853391770424910663518673771818355647258085130881373905175900575242062149474380821848728783246325338683870510672054924366992349795632378059841531524019110380590666259676007274664680968388741214232352802074718780499721768399309323411207869502279899038130027473137305424983141715504006423072026557153848323833283725722798341269854762885094649477541548086876176384 * y ^ 22 + 1907887046862836701031809943413808990380503498597987213124069829680873281113919149427081246689789179033654722282616571319255850351921114458745085632977595016238025546470717492373231976651554731989517505523184569791059928733620092996346279964899877433739626650999283223349360960079650812866909047599302547841220585464665511456667891234752181508809721385140991725526856855641950988823166976 * y ^ 21 + 504949292652993112037005841605217170943480342195007809865734118417748069259027404903989769639850448850287258548380055692115759549461661557657927627494141338997915551840350440304055494089797491639802352241971120781934964362946190853464891937303246560806047183780987313231498349386394093339488525775762680199969735736929025268259663087022673132891095746718264493320359206551840607884320070700055698341888 * y ^ 20 + 122186946238180426480519115676090311180499497370968405014175515735115716503485092595699598703037169826609905897681926166192969510607928320530977809238209445106521580366319849058411469622787964565097808209135116583959733374939358254295369655937567155354394950879750272107330201066607974545720049046895368906813875507278878732678420697687484796147406099148881396867941085100478094951637035308458828518772433724010135552 * y ^ 19 + 27007981002758269180959903837414181587283460834122827577098996115445141525406212366424163241086211833225589868000874232327399627140665899626622676244065336802712893055727981488006227582539818145457528604755660389417750156318925340018580704023492379293187100317852857162579777392116091343638615765655363065012412286987539597571475891908684611804043953176038309550955125626307623175005042087433620687572383412177775101775433483419648 * y ^ 18 + 5446128899807562806514633499423380466319797327024227678599703294406276503827652524208290157095364318123786222038254197351003171399071835824903108770288061662195243030431942556446002895754666719753313500828794231338629057537022833122516376502544702249661139431626464710798706715706946953588663268425375869108744408796048466679473948613079285562390664094500171698725964566453730125722253697100530971895864221974448488443482151469103238187604508672 * y ^ 17 + 1000151663836482100418239308931369503103569152221122100670064349788227118972133797216159700534943627796583816525320210789601706232837415875177467240114334542682987070366788020063910273052853193032527601328184574482048469942344695474061103761810053663887796387704788785909277303997057984021519272927531805371784395060786399946333250028142381703979952938022427374520058137364393518224258192158718591744550962597199450962514389011909850453904506982827919788736512 * y ^ 16 + 166907134906556514573219627869177856256830733069329253492120243669575160011707835563440815579394621720288622318422557810163778610041019238561520765829645633874780749405867958853101173087926747848352788162017071704018137189138872542693557224609193528896692749967962225625174638253366026274055973224866705742553753377386637171555594079131819187629204596312564290301970949929695001389031408819760945354592479061554807320635158995576306028926712370746285066981203754139116371968 * y ^ 15 + 25242476591618687617968274805788125000113516940299511134148588578655247131740440624503859747582104088722580573208097206510712687752362257676924820037394567384292671425358001176193008743164524722387173241185611509602239495524148913585257324939296753213015523765988131866945242320304425761917326437103014726640003145882146662837317911285384493862704827490901873380250691568175099856892769497423534035468361381240843675798478492020195590422072183567700700050487716333542942781847452759621632 * y ^ 14 + 3448143724794511304563099783321156376932907478520975669465246200850803246697389800980469596284455977880353883510561119233074079493058540812141318681586889111280314643420820034253016872771477424037206852715631544282114710412432044568314855336510596356267485259518219609545347721501802154197662680871014482909994918289454054018917688457953874061748514771622443600236696425303254202462805836089688550618891350382471360276387442958615825953684203978460899830431202081142439614328410185529316918819026894848 * y ^ 13 + 423707146710314744692641349960768251481628969380237838916720080286515227572175136098557777872017640557421175377644055877380690458383909755988536300199410967415240468885937220773464467575708266363680845461644099095226880131087115003452707541118038542465044903204875342715393316136987591982805273083887753699315058184932546247659592103341569564859996706569524245317708161271511974347529405248705242843531417351961416659048262730261212418269751449270939025857031576096911220697346584786123577119571098883333596639133696 * y ^ 12 + 46603673521912881400163085707746597659843388444500330445672004903713321349707088124082267866958081086441297828714682577676134870228535399161067569535198352352256663493081841487933003802231125981309871513541395413252327475378019632301991070759931154242751281988186885749389960616496270385459559794733766028655433233130399600839095721889697973757778415464057096770489304629569912500905346087767492585788726652443398039215723027902092982822593371372676951166503196992933529415538285022015902674696086002014870607198693270889089204224 * y ^ 11 + 4560589415329758547598491419863468021372814828745706566273606050375593471277599669871194091208243814077337781909059981473458530651767786700072296078258040172849213800279399924993969484162404795655239323461701543685974019780040658373564503691374802138408654124746669799791191397589921308921137397781584041638431764726123047021508961850137742989196855826754833689952391835011082884537507682204121556366534205153831479993964108600964082270565529573884614195361441178355077660880491290009501533458311911974538574817759787995537373063173477316427776 * y ^ 10 + 394130447363169094463705508952319507829970168779318079856213503617378486069826657433528770693106376664822655869895086815542102222877020550533303274989712335316764662436536920024448552988566138298933673461484443837968542109491096487323557592764148925498987428605315384102751473741148822411932901986400807864675723030221705545727892938933157520017719372073455372609327782528949995457128480068714908705328786552520931707128124744956256984479881557905829844056669643578664502708193121448095672516623426255497517170505453806666615291745127857329868497400746737664 * y ^ 9 + 29803485025307277030073575905966845804029247263126993553654151940509884976888233790432025684935892401913220510605608944731276402276801731824703015546533167259894024788500052732893480652918284525697440324413838890332951335642127398894316522872917168174245398812900742357597596892427392708644264803393547460500980307067239028577428002190233912883326853801190103185047191391500584717301356050366197704607200973099952617992385483534122813126148708065441328294145492542188111894061766281424871479708123744953229343435624770395240585304762988845933008952606230251008950020341760 * y ^ 8 + 1949137015839246641489707466259238957766896299427763577612812757033220812449367402194612961357283266590888990031300143331824920948782704950291795857126082672958225349219545769300789007231861278924187213318634190326969470062520132797251370179040055940667338241545634710472750129905852284243674339919883565354367593786883082635149238759188052892041961678641369034900579047031494220703333463837938396033847466910869031614896502701749667796056873963632422713325223632724464708236195681036829740017688627707587653794695568852211353441049860415102388045442873653497042516734633578282247782400 * y ^ 7 + 108603511661889213221012238590403967764411388094012994092529064482306818348312422518896093303951245707025684274876642268391473208068743073097140063734426875580072169509563435911451608500043651792668666694058816245109022196109359217452244660428662601904219057535321096371282540843672331186931799759585835060430062430065514410304370503928691045932479785478094122749499703200910396631514659355552674484127797208238824449231679891916786112101161237598331005298037579095860594020283446232323102493496992856020084393663294719391982061752316046906594436847032507975377228576487174561475303428387552362496000 * y ^ 6 + 5053794370195727087104616583918241544045944688530254284181313166942814323236296068028490004367989718278547166284646383167469349963268449459469652087506673719839752540357703213480100777171282055966740615387547365259684801560769605432598386029742524629081249687038713132212458886201564283617178061413890962750388627917892264443371182210231024482986536312814147347679997935988234047077194414732592571966176828779226484144380881233316784340908213304740563209054525518669823006046808659828496118260652215812707887213487507764855145184548523495006190325518362306838431828924579441289397806408469658852781358590197760000 * y ^ 5 + 191079737483871758605121245199561004244745753108006498152512816790720507430082097094272670767778650484259057047517562480477748212393296919449924404864116004192871424983953526323110847882702883622669380627245583926601174104890377667207588916365209297023016447126163096909102585658797596309721449351820223960164591213176898089557036552747095340728904948703017400573383743966491110786392946220024613810656042514145436674882931516668326951841228314029152375254125238433491591876529077988670890230101399489432418758793590829248605129717648107642215571039916265426421460257864483236836680333499111009943683538003997633997596262400000 * y ^ 4 + 5638684901645405389993293964840953006589739272987587316602776631913842763251532399905731325656468088991947661086884374084813782902007134458336801097856967397490029713715008365798323392364168039149474050902065219608885652068482555881655243630252503662268879629776439997486396823280450076751776408788939940579616675395308467677626804447689945514987056433428883495773964957469147463612893871346739837314713561828938748649725039563015761051857163156607928404000534214863043261807313666588448724627452545099373395476707599434263477115337776852281367457290608497921415179876452372900523020299402835274953286999430574077359947063463851851776000000 * y ^ 3 + 121825119542402352702569243364837352791145203285088018969136905085778005384418033116613435390174384239578754999817779524644428378382699331616163191554474935073589096574077611246695391311762151154353028153970865159565771251101854703217938799669937386027011314493150790535815443039695832865652225749678204778833108907092159766425217245355481188394371403745264423576983230650835421535205904054398441618024476593091076041036111145307878881893467649355565263740703904084565600484457452755260197224033408274800589637646798757148107323140785427326673301368235113855066598147639148666677662814755955213909826951230900016368422032218767816613247279630909440000000 * y ^ 2 + 1713899854685664914054565345399285300282937399456403982199564358237844733014214539197516709467770725985967546149920375527536872054055840757859225088250886806547448309052968632544201649939341738520550321910456092737200871563068758786409750400042491280972934581204993234614959696528984853472254205708335850946617842973490995024155157274111719247871028824437942330447182606304299131681164797420343107633391308159653948223098195692163970520278670844516015792997544672820494273933677940449996327625283093932124597799774208390107651330573287308589962598647765100515425530945727152145132981367819530109410505808599379510984071908457197344604398554944035232369606656000000000 * y + 11782021777478110491197641780375826168906037963196836410467905958406247385187723438329364332097421685128616195746118378697166242259996004202848127344296155704652243036107181466928771910669441751754693314813660746823217518490650174199603240201831125690385305900387655743023007685501592938981788407850044191483902135390379940392816210327533542477494047078850425784903556814625402157243437528181581964617203707857425917514240160429036960516840153184737726630338081875261904162893700751961126865020128047249331890884776792550441405245987165921834216973010150048302553019025782774329058720416760012137900690390368255120754778493724804048249322710215529916831499143889289216000000000000 := by
    have hIcc : Finset.Icc (1 : ℕ) 22 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22} := by decide
    rw [hIcc]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have hv_eq : v = 302473307755846 + y := by omega
    rw [hv_eq]
    dsimp only [P44Z]
    ring
  have hpos : 0 < (∏ j ∈ Finset.Icc (1 : ℕ) 22, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 8 ^ 44 * P44Z v := by
    rw [hprod]
    positivity
  omega

private lemma negR44_s5_upper65 {v : ℤ} (hv : 302473307755846 ≤ v) :
    negR44_s5 (9 * v - 360) < 25 * 8 ^ 20 * (-R44Z v) := by
  set y := v - 302473307755846
  have hy0 : 0 ≤ y := by omega
  have hdiff : 25 * 8 ^ 20 * (-R44Z v) - negR44_s5 (9 * v - 360) =
      317436000732887270947780088118346409051856094045110272 * y ^ 20 + 1920318342849271358234599595174068684027786143002734648222598453002240 * y ^ 19 + 5518027890505516560131088111948778098003080546645707333307783802413592126780810199040 * y ^ 18 + 10014336889981300827678883460788471320881484861061068573516804746791444248857688609401825601241743360 * y ^ 17 + 12873545817399651769432370095784346963364475118954516456639898673412579007164317017564712265708581343623757512048640 * y ^ 16 + 12460492754992988554389976580998476497253778887796764671106779004900902237509490101545133499588038942945089522212789686848001671168 * y ^ 15 + 9422416149676209041874790010907619377793939265939817539148921102084485669935143960571096085085242910082747413624985322486971717661382996939243520 * y ^ 14 + 5700058759689330970374666215965040297128126600478183374481817597006283851649141280908937762146517026963501457877384670522968971061609332618892712295845823774720 * y ^ 13 + 2801687894599614872317190354101418562420335609108035059909534881349965450600663440033114130829730336751210614139942905309026906947322514250929301800811707186057692367808364544 * y ^ 12 + 1129914406372076719650271759668600220359173474275867868058973012517625614996461045670928504254409865670681339353335208933966262399241589674383196419628044601189936931959391761673856743374848 * y ^ 11 + 375945842773979722473942109930502652476874853053200743111197705052830324421559247696485607460825361515133420655476193543844857883811509596804398845984193744771042436770134278351973563930830507036530180096 * y ^ 10 + 103375984182640783349979062027705441419782745722074231304219211669378749194368714437561238726057057557052876326337091986249786626580264705917308221370697252208695994886735062694720633428107717748284062488401838447001600 * y ^ 9 + 23451356908679530405088258012473240751252235483813567672835732948946468333516939569837192314180729444298218847031494571088804746784764607017507510328542650088407297476493160717381638527520844522271206841378978995602157181351088881664 * y ^ 8 + 4365175074173051617742697437870232787833819147634070089395254397733872466650252660462811383661970533746416691305233132406539273869642751410562220071477823869451735005112981739206380097023896365704076587673960346863973693233660858059064172106219520 * y ^ 7 + 660174471809246666106868968081294570217778932462604648882111565013831394724350095790039106747841730055565843334145342561886975233907569440376156786087070875857558709314433469796971260247025752625900095279322329123980259012476436974240600907136444911212505858048 * y ^ 6 + 79874062473644538438080530719420286783608493119041765505659481739256385991661963859488624848252153293550874150538044212246278024745027886264407577847238274070240173185978350216032460882544984533310392959970774588495156179952044456410163679101196574274236860798746831659991040 * y ^ 5 + 7549928712593860783846613291210733193921887061080062984530085554085811727618389196624003592603798449878987376560038043031156391605798399399474545875176923574593225164510234468788517982086563996335038939237844012743762211912099849401593760572676383304508858292888307214886201367300759617536 * y ^ 4 + 537329861416259067502803903087912083754593063124691760967859948437161695564431450313285674381443010336579327782370493722029676426273862628072043682322155290813437669933519829856259899986248431742326527469985671907740161739711458528206049616091763136917985772151465174299912547273228953491480465719164928 * y ^ 3 + 27087990089761035024723846417301989761010873533483734872258001955463002993304570747907715097544388193220735152627678905303775836159803491289072832537158858218193909342981836644372132270222476702743613157880465931685153176297256496033623142013755880396362591728807539419720943121343962276174582165482853531393103757312 * y ^ 2 + 862462522411325901163849243689127423774536255960600995232670696017946021999835640074530880078593146091182613998937769281441500481750178968995884977449569438379870590520336950197023456753782768977644388934579431770996192916553505149993699316361402156547996522369281513295814178004025304187628381822215223443537738528310028585140224 * y + 13043594598460210364714783246826781596461056403377019919190761531118612437155534313258098888989351637341339655245684276615378131517409988371283314807915320023857704609291052446130050209177352472981310307793797233976851901750012159613047077840789651785923281347360697809924053995705797650274963922979246783545440539012786468005847689460895973376 := by
    have hv_eq : v = 302473307755846 + y := by omega
    rw [hv_eq]
    dsimp only [R44Z, negR44_s5]
    ring
  have hpos : 0 < 25 * 8 ^ 20 * (-R44Z v) - negR44_s5 (9 * v - 360) := by
    rw [hdiff]
    positivity
  omega

private lemma thresh_44_pos {v : ℤ} (hv : 302473307755846 ≤ v) :
    0 < 1982464 * (10 * Q44Z v - 1982464) + 24 * R44Z v := by
  set y := v - 302473307755846
  have hy0 : 0 ≤ y := by omega
  have heq : 1982464 * (10 * Q44Z v - 1982464) + 24 * R44Z v =
      19824640 * y ^ 22 + 131921337589114806599680 * y ^ 21 + 418521031765960760669036275434304339968 * y ^ 20 + 842099290151092261297792011482452760599309006357135360 * y ^ 19 + 1205911360627529117091303097429545958403264673317861735644280123392000 * y ^ 18 + 1307352887086016737927179620380211554737951950334361171818154758264953766641976606720 * y ^ 17 + 1114231715809746244556460117336076906135990318229695223038349486620419472390943422557121219191603200 * y ^ 16 + 765216662334697383669280151375039255480459719114895452439731267028438056177949420933192822247528638148097350828032 * y ^ 15 + 430590694838186823141619760189310147909566278358015095041843109521375643028365876511792885522534694357500420948113188293190942720 * y ^ 14 + 200774804467901927555312062553633632602211805654400132707413079221323940473688347805815668758978424298096034664622230679074150624988484380917760 * y ^ 13 + 78140776198003241564046757053801703810874520640332045820312746048673728998685562698044090891140068528068174774636733076321019757157852602030184870917291442176 * y ^ 12 + 25488325664044124636692705762674985987792976336694390889428269140481605634985690120145179252477566029073908346162826551352845819161819065766286576060906524163538434784755712 * y ^ 11 + 6976842647566337418380279668130134316180398227298593152979900172465608665719849559953507327376522004882116557436364114449342027450258104119235350729294461079637961472370031851242133848064 * y ^ 10 + 1600410828650089464256738783236742392450016767688581455319725857818421770765228127006233164995372458602352464204746612029840646198378654893211930254156184409273795950979941102980238920573715411381780480 * y ^ 9 + 306370632844193985077304773752032996956806952869922806792055933600680922353769935895765354136810237239532608888488006144098827862952201475411722188103836049569145606678354914323720034531657790199640234682854887325696 * y ^ 8 + 48585255265559304867291569238906439834294582244723041811428083704318110262816232358805255029480621306076820155241292378576866092880521307128209923292307794358848793603998616158873439020538429505899126236162789564775654223695052800 * y ^ 7 + 6310546869543881780002433240539427793350827283862450153649658470912791347816132987438876994762492305758536510038436351912800331217518862100560040697101311347033259971792897400340144499440499209198291622397781014262253313131988069719893922578432 * y ^ 6 + 660151573165925540581990329602187284298649550442961048417905483187391481427011873174387902155660232638029492542707062533250725916134317842592803878662252243563958382444327113177101768136928866815186722435140103878833258807330306099910605814262359602771394560 * y ^ 5 + 54258092561158822188448454375180694589016200344965313369763440340661154903831535755971054440827080697105131929418981228605953584307163604630059253268906699237976172367136921799607837285073341722928492389197697826392293978547991787486413897601545808597104303550518078111744 * y ^ 4 + 3373624669036287357570063896876254134098450572839302041650125243984396573970247098488992496847944577712523730431565617644183998179910699622139811227717000414021148942520469236364010322991215960036136407233995512018812571769112402207475533882140915892288946964890275758176153218051735552 * y ^ 3 + 149163738351506868938294061422676077625965217681191929928197327175932999518034075865987606732183501827549282415082197228492192149928418870184842222440999386956947170105807813489089712579276353775897376722695824069470935714090751407962164048328993076709097210893758903777755562994714217163605228617728 * y ^ 2 + 4178667317515043263626426162730839236780360576590818202884999337128260069423100036888728657610079225540450311596713161970855373006462350441012315316372142426498137515335770550245229995709960835796505970658917571298925170853950774586121969315472941529759577536098485929518696323681427832364428211218511556380327936 * y + 55743947960435211407686805722456250689252649507421760137287071606096294953077903294143334935855846476642054697085529731630527590231520971670423469052075453125651530665556443851948626158528676970441417096780191983538165574802601426800342492490503499798944455255507408174010298917418091300172438824769252519542376468891643772928 := by
    have hv_eq : v = 302473307755846 + y := by omega
    rw [hv_eq]
    dsimp only [Q44Z, R44Z]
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

private lemma asymp44_excl {m n : ℕ} (hmn : n < m) (hv_ge : (302473307755846 : ℤ) ≤ ((2 * n + 45 : ℕ) : ℤ))
    (hmid : P44 (2 * m + 45) = 25 * P44 (2 * n + 45)) : False := by
  set u : ℤ := ((2 * m + 45 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 45 : ℕ) : ℤ)
  have hv45 : 45 ≤ v := by omega
  have hvu : v < u := by omega
  have hPeq : P44Z u = 25 * P44Z v := by
    have hzm : (P44 (2 * m + 45) : ℤ) = P44Z u := P44_cast (by omega)
    have hzn : (P44 (2 * n + 45) : ℤ) = P44Z v := P44_cast (by omega)
    have hmidz : (P44 (2 * m + 45) : ℤ) = 25 * (P44 (2 * n + 45) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  have hu65 : 8 * u < 9 * v := by
    by_contra hge
    have h65 : 9 * v ≤ 8 * u := by omega
    have hprod_le : (∏ j ∈ Finset.Icc (1 : ℕ) 22, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2)) ≤
        ∏ j ∈ Finset.Icc (1 : ℕ) 22, ((8 * u) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2) := by
      refine finset_prod_le_prod_int ?_ ?_
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have h2j : 2 * (j : ℤ) - 1 ≤ 43 := by omega
        have h1 : 0 ≤ 2 * (j : ℤ) - 1 := by omega
        have hsq : (2 * (j : ℤ) - 1) ^ 2 ≤ 1849 := by nlinarith
        nlinarith
      · intro j _
        have hsq : (9 * v) ^ 2 ≤ (8 * u) ^ 2 := by nlinarith
        omega
    have hgt := P44Z_hom65_gt hv_ge
    rw [← P44Z_prod_scaled5 u] at hprod_le
    linarith only [hPeq, hgt, hprod_le]
  have hR_bound : 25 * R44Z v < R44Z u := by
    have hs5_lt : negR44_s5 (8 * u - 360) < negR44_s5 (9 * v - 360) :=
      negR44_s5_strictMono (by omega) (by omega)
    have hup65 := negR44_s5_upper65 hv_ge
    rw [← negR44_s5_eval u] at hs5_lt
    linarith only [hs5_lt, hup65]
  have hQu_lt_5Qv : Q44Z u < 5 * Q44Z v := by
    have hsq_eq : Q44Z u ^ 2 + R44Z u = 25 * Q44Z v ^ 2 + 25 * R44Z v := by
      linarith only [P44Z_eq u, P44Z_eq v, hPeq]
    have hsq_lt : Q44Z u ^ 2 < (5 * Q44Z v) ^ 2 := by linarith only [hsq_eq, hR_bound]
    have hQv_pos := Q44Z_pos hv45
    nlinarith only [hsq_lt, hQv_pos]
  obtain ⟨d, hd⟩ := Q44Z_diff_1982464_dvd ((m : ℤ) + 22) ((n : ℤ) + 22)
  have hu_eq : 2 * ((m : ℤ) + 22) + 1 = u := by dsimp [u]; ring
  have hv_eq : 2 * ((n : ℤ) + 22) + 1 = v := by dsimp [v]; ring
  rw [hu_eq, hv_eq] at hd
  have hd_pos : 1 ≤ d := by nlinarith only [hd, hQu_lt_5Qv]
  have hQu_le : Q44Z u ≤ 5 * Q44Z v - 1982464 := by nlinarith only [hd, hd_pos]
  have hQu_nonneg : 0 ≤ Q44Z u := le_of_lt (Q44Z_pos (by omega))
  have hsq_le : Q44Z u ^ 2 ≤ (5 * Q44Z v - 1982464) ^ 2 := by nlinarith only [hQu_le, hQu_nonneg]
  have hRu_lt : R44Z u < R44Z v := R44Z_lt_of_lt hv45 hvu
  have hsq_eq : Q44Z u ^ 2 + R44Z u = 25 * Q44Z v ^ 2 + 25 * R44Z v := by
    linarith only [P44Z_eq u, P44Z_eq v, hPeq]
  have hneg_t : 1982464 * (10 * Q44Z v - 1982464) + 24 * R44Z v < 0 := by
    linarith only [hsq_le, hRu_lt, hsq_eq]
  exact absurd (thresh_44_pos hv_ge) (not_lt.mpr (le_of_lt hneg_t))

/-! ## 4. Main Theorems -/

/-- No integers `m ≥ n + 44` satisfy `∏_{i=1}^{44} (m + i) = 25 * ∏_{i=1}^{44} (n + i)`. -/
theorem no_sol_twenty_five_forty_four_Icc :
    ¬ ∃ (m n : ℕ), m ≥ n + 44 ∧
      (∏ i ∈ Finset.Icc 1 44, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 44, (n + i)) := by
  rintro ⟨m, n, hmn, heq⟩
  have hmid : P44 (2 * m + 45) = 25 * P44 (2 * n + 45) := by
    have hm := prod44_midpoint m
    have hn := prod44_midpoint n
    have hmul : 2 ^ 44 * (∏ i ∈ Finset.Icc 1 44, (m + i)) =
        25 * (2 ^ 44 * (∏ i ∈ Finset.Icc 1 44, (n + i))) := by
      calc 2 ^ 44 * (∏ i ∈ Finset.Icc 1 44, (m + i))
          = 2 ^ 44 * (25 * (∏ i ∈ Finset.Icc 1 44, (n + i))) := by rw [heq]
        _ = 25 * (2 ^ 44 * (∏ i ∈ Finset.Icc 1 44, (n + i))) := by ring
    linarith only [hm, hn, hmul]
  by_cases hn_base : n < 566
  · exact base44_excl n hn_base m hmid
  · by_cases hv_cut : ((2 * n + 45 : ℕ) : ℤ) < 302473307755846
    · exact checkChain_sound cf_chain44_ok (by omega) (by omega) hv_cut (by omega) hmid
    · exact asymp44_excl (by omega) (by omega) hmid

/-- Official `Finset.range 44` formulation matching Erdős #686 (`N = 25`, `k = 44`). -/
theorem no_sol_twenty_five_forty_four :
    ¬ ∃ (m n : ℕ), m ≥ n + 44 ∧
      (∏ i ∈ Finset.range 44, (m + i + 1)) = 25 * (∏ i ∈ Finset.range 44, (n + i + 1)) := by
  rintro ⟨m, n, hmn, heq⟩
  rw [prod44_range_eq_Icc m, prod44_range_eq_Icc n] at heq
  exact no_sol_twenty_five_forty_four_Icc ⟨m, n, hmn, heq⟩

private lemma prod44_pos (n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 44, (n + i) := by
  apply Nat.pos_of_ne_zero
  intro h0
  obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.mp h0
  rw [Finset.mem_Icc] at hi
  omega

/-- Full unrestricted length-44 exclusion (`m, n : ℕ`, no disjointness assumption needed). -/
theorem length_forty_four (m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 44, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 44, (n + i)) := by
  intro heq
  by_cases hmn : m ≥ n + 44
  · exact no_sol_twenty_five_forty_four_Icc ⟨m, n, hmn, heq⟩
  · by_cases hn_base : n < 566
    · have hmid : P44 (2 * m + 45) = 25 * P44 (2 * n + 45) := by
        have hm := prod44_midpoint m
        have hn := prod44_midpoint n
        have hmul : 2 ^ 44 * (∏ i ∈ Finset.Icc 1 44, (m + i)) =
            25 * (2 ^ 44 * (∏ i ∈ Finset.Icc 1 44, (n + i))) := by
          calc 2 ^ 44 * (∏ i ∈ Finset.Icc 1 44, (m + i))
              = 2 ^ 44 * (25 * (∏ i ∈ Finset.Icc 1 44, (n + i))) := by rw [heq]
            _ = 25 * (2 ^ 44 * (∏ i ∈ Finset.Icc 1 44, (n + i))) := by ring
        linarith only [hm, hn, hmul]
      exact base44_excl n hn_base m hmid
    · have h_pt : ∀ i ∈ Finset.Icc 1 44, 567 * (m + i) ≤ 610 * (n + i) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        omega
      have hprod : ∏ i ∈ Finset.Icc 1 44, (567 * (m + i)) ≤
          ∏ i ∈ Finset.Icc 1 44, (610 * (n + i)) := finset_prod_le_prod_nat h_pt
      have hcard : (Finset.Icc 1 44).card = 44 := by simp [Nat.card_Icc]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard,
          Finset.prod_mul_distrib, Finset.prod_const, hcard, heq] at hprod
      have hP : 0 < ∏ i ∈ Finset.Icc 1 44, (n + i) := prod44_pos n
      have hpow : 610 ^ 44 < 567 ^ 44 * 25 := by norm_num
      nlinarith

/-- Direct interface to the `k = 44` case of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem no_ratio_twenty_five_forty_four (m n : ℕ) :
    (25 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 44, (m + i)) / (∏ i ∈ Finset.Icc 1 44, (n + i)) := by
  intro h
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 44, (n + i) := prod44_pos n
  have hd : ((∏ i ∈ Finset.Icc 1 44, (n + i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hz := (eq_div_iff hd).mp h
  have hn : 25 * (∏ i ∈ Finset.Icc 1 44, (n + i)) = ∏ i ∈ Finset.Icc 1 44, (m + i) := by
    exact_mod_cast hz
  exact length_forty_four m n hn.symm

/-- Bridge theorem discharging the `k = 44` branch of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem erdos_686_variants_twenty_five_k44_bridge :
    ¬ ∃ (n : ℕ), ∃ m ≥ n + 44,
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 44, (m + i)) / (∏ i ∈ Finset.Icc 1 44, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  exact no_ratio_twenty_five_forty_four m n h

end Contribution.Erdos686FortyFourTwentyFive
