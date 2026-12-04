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
# Unconditional Exclusion of k = 36 for Erdős Problem #686 (N = 25)

Proves via exact unscaled polynomial square-completion (`P_36(x) = Q_36(x)^2 + R_36(x)`,
`S = 1`), modular congruence (`134369280 ∣ 5 * Q_36(2*b + 1) - Q_36(2*a + 1)` from
`Q_36(2*a + 1) ≡ 2048 [MOD 4096]`, `6561 ∣ Q_36(x)`, and `5 ∣ Q_36(x)`), Level-1 Taylor-shift
positivity above `v_0 = 2713617323`, an exact 18th-power sandwich
(`(x^2 - 432)^18 < P_36(x) < (x^2 - 431)^18`) feeding a 9-window continued-fraction lattice
elimination across `866 ≤ v < 2713617323` (`decide +kernel`), and finite bracket verification
over `0 ≤ n < 420` (`decide +kernel`), that no integers `m, n : ℕ` satisfy
`∏ i ∈ Finset.Icc 1 36, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 36, (n + i)` (nor `Finset.range 36`,
nor rational quotient `25`).
-/

namespace Contribution.Erdos686ThirtySixTwentyFive

def P36 (x : ℕ) : ℕ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) *
    (x2 - 529) * (x2 - 625) * (x2 - 729) * (x2 - 841) * (x2 - 961) *
    (x2 - 1089) * (x2 - 1225)

def P36Z (x : ℤ) : ℤ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) *
    (x2 - 529) * (x2 - 625) * (x2 - 729) * (x2 - 841) * (x2 - 961) *
    (x2 - 1089) * (x2 - 1225)

def Q36Z (x : ℤ) : ℤ :=
  x ^ 18 - 3885 * x ^ 16 + 6038844 * x ^ 14 - 4843059500 * x ^ 12 + 2156061798870 * x ^ 10 - 534446549274750 * x ^ 8 + 69973380904168540 * x ^ 6 - 4429765370502693900 * x ^ 4 - 52363815035740537455 * x ^ 2 - 174468909190312877341725

def R36Z (x : ℤ) : ℤ :=
  -412274006574786234152902656 * x ^ 16 + 1114406379938308087014332497920 * x ^ 14 - 1171888314648047907813818663436288 * x ^ 12 + 610414073029098780179566091464212480 * x ^ 10 - 166660479488407195893159448761810272256 * x ^ 8 + 23094614765461832246431241664681900441600 * x ^ 6 - 1536829666300167871705658966529060898406400 * x ^ 4 - 18331639611054282167968954464968222539776000 * x ^ 2 - 30439351148395868699691277557557709225384960000

def negR36_s5 (t : ℤ) : ℤ :=
  412274006574786234152902656 * t ^ 16 + 1220331059461367253092591861760 * t ^ 15 + 1665349185504189361490612895744000 * t ^ 14 + 1389646254751279849664110447165440000 * t ^ 13 + 792872355738882513561630502942126080000 * t ^ 12 + 327652269982151289812187954294918758400000 * t ^ 11 + 101333274063411631018045964330208761856000000 * t ^ 10 + 23895477774206156473879829593324782182400000000 * t ^ 9 + 4336120710505482281759995042496419124121600000000 * t ^ 8 + 606587006741773957882164982447497614352384000000000 * t ^ 7 + 65089037150454215393598356762553245056942080000000000 * t ^ 6 + 5290858133287190284505354143886774278711296000000000000 * t ^ 5 + 318701771248029114636380437151181942449517120000000000000 * t ^ 4 + 13719351023597273284886230164854436774147682560000000000000 * t ^ 3 + 396975837291758938898322031049192228024085369600000000000000 * t ^ 2 + 6879076354902222857246179438352471281551020160000000000000000 * t + 53660075563350677057312507069858402667548304000000000000000000

def D2 : ℤ := 10000000000000000000000000
def M2_lo : ℤ := 11958131745004019414600484
def M2_hi : ℤ := 11958131745004019414600485
def D1 : ℤ := 10000000000000000000000000
def A_lo : ℤ := 10935324295604597850229520
def A_hi : ℤ := 10935324295604597850229522

private lemma mul_lt_mul_nat {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hd : 0 < d) :
    a * c < b * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt hcd))
    (Nat.mul_lt_mul_of_pos_right hab hd)

private lemma P36_strictMono {a b : ℕ} (ha : 35 ≤ a) (hab : a < b) : P36 a < P36 b := by
  have hb : 35 ≤ b := by omega
  have hab2 : a * a < b * b := mul_lt_mul_nat hab hab (by omega)
  have ha2 : 1225 ≤ a * a := Nat.mul_le_mul ha ha
  dsimp only [P36]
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
  exact mul_lt_mul_nat p16 (by omega : a * a - 1225 < b * b - 1225) (by omega)

private lemma P36_mono {a b : ℕ} (ha : 35 ≤ a) (hab : a ≤ b) : P36 a ≤ P36 b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P36_strictMono ha hlt)

private lemma P36_cast {x : ℕ} (hx : 35 ≤ x) : (P36 x : ℤ) = P36Z (x : ℤ) := by
  have h1225 : 1225 ≤ x * x := Nat.mul_le_mul hx hx
  dsimp only [P36, P36Z]
  zify [show 1 ≤ x * x by omega, show 9 ≤ x * x by omega, show 25 ≤ x * x by omega,
    show 49 ≤ x * x by omega, show 81 ≤ x * x by omega, show 121 ≤ x * x by omega,
    show 169 ≤ x * x by omega, show 225 ≤ x * x by omega, show 289 ≤ x * x by omega,
    show 361 ≤ x * x by omega, show 441 ≤ x * x by omega, show 529 ≤ x * x by omega,
    show 625 ≤ x * x by omega, show 729 ≤ x * x by omega, show 841 ≤ x * x by omega,
    show 961 ≤ x * x by omega, show 1089 ≤ x * x by omega, h1225]

private lemma prod36_midpoint (m : ℕ) :
    2 ^ 36 * (∏ i ∈ Finset.Icc 1 36, (m + i)) = P36 (2 * m + 37) := by
  have hIcc : Finset.Icc 1 36 =
      {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
        19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36} := by
    decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  zify
  rw [P36_cast (by omega)]
  dsimp only [P36Z]
  push_cast
  ring

private lemma prod36_range_eq_Icc (m : ℕ) :
    (∏ i ∈ Finset.range 36, (m + i + 1)) = ∏ i ∈ Finset.Icc 1 36, (m + i) := by
  have hIcc : Finset.Icc 1 36 = (Finset.range 36).image (· + 1) := by decide
  rw [hIcc, Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-! ## 1. Finite Bracket Verification for 0 ≤ n < 420 -/

def advanceBracket36 (rhs u : ℕ) : ℕ → ℕ
  | 0 => u
  | fuel + 1 => if P36 u < rhs then advanceBracket36 rhs (u + 2) fuel else u

def findBracket36 (v : ℕ) : ℕ :=
  let rhs := 25 * P36 v
  let u0 := if v < 120 then 39 else 2 * ((v * 10935455500) / 20000000000) + 1
  advanceBracket36 rhs u0 50

def check36_v (v : ℕ) : Bool :=
  let rhs := 25 * P36 v
  let u := findBracket36 v
  decide (u ≥ 37 ∧ u % 2 = 1 ∧ P36 (u - 2) < rhs ∧ rhs < P36 u)

def stepBase36 (n : ℕ) : Bool := check36_v (2 * n + 37)

def checkBlock (stepFn : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepFn (start + k) && checkBlock stepFn start k

theorem base36_ok : checkBlock stepBase36 0 420 = true := by
  decide +kernel

private lemma check36_v_sound {v : ℕ} (hc : check36_v v = true) :
    ∀ m : ℕ, P36 (2 * m + 37) ≠ 25 * P36 v := by
  simp only [check36_v, decide_eq_true_eq] at hc
  rcases hc with ⟨hu37, hu_odd, hlo, hhi⟩
  intro m heq
  set u := findBracket36 v
  set x := 2 * m + 37
  by_cases hxu : x < u
  · have hle : x ≤ u - 2 := by omega
    have hpm : P36 x ≤ P36 (u - 2) := P36_mono (by omega) hle
    omega
  · have hge : u ≤ x := by omega
    have hpm : P36 u ≤ P36 x := P36_mono (by omega) hge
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

private lemma base36_excl : ∀ n < 420, ∀ m : ℕ, P36 (2 * m + 37) ≠ 25 * P36 (2 * n + 37) := by
  intro n hn m
  have hstep : stepBase36 (0 + n) = true := checkBlock_sound base36_ok n hn
  simp only [Nat.zero_add, stepBase36] at hstep
  exact check36_v_sound hstep m

/-! ## 2. Exact 18th-Power Sandwich & Continued-Fraction Lattice Exclusion (866 ≤ v < 2713617323) -/

def checkPair36 (v u : ℤ) : Bool :=
  if v < 866 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1 then true
  else if ¬ (M2_lo * (v * v - 432) < D2 * (u * u - 431) ∧
             D2 * (u * u - 432) < M2_hi * (v * v - 431)) then true
  else decide (P36 u.toNat ≠ 25 * P36 v.toNat)

def checkRangeA (pk qk pk1 qk1 B A_lo_w : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let A := A_lo_w + (k : ℤ)
    checkPair36 (A * qk + B * qk1) (A * pk + B * pk1) && checkRangeA pk qk pk1 qk1 B A_lo_w k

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
  checkRangeB pk qk pk1 qk1 det 45

def checkChain (lo : ℤ) : List (ℤ × ℤ × ℤ × ℤ × ℤ) → ℤ → Bool
  | [], hi => decide (hi ≤ lo)
  | (pk, qk, pk1, qk1, det) :: rest, hi =>
    decide (qk ≤ lo) && checkWindow pk qk pk1 qk1 det && checkChain qk1 rest hi

def cfWindows36 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (947, 866, 1099, 1005, -1),
  (1099, 1005, 10838, 9911, 1),
  (10838, 9911, 11937, 10916, -1),
  (11937, 10916, 1001609, 915939, 1),
  (1001609, 915939, 1013546, 926855, -1),
  (1013546, 926855, 4042247, 3696504, 1),
  (4042247, 3696504, 25267028, 23105879, -1),
  (25267028, 23105879, 155644415, 142331778, 1),
  (155644415, 142331778, 3605088573, 3296736773, -1)
]

theorem cf_chain36_ok : checkChain 866 cfWindows36 2713617323 = true := by
  decide +kernel

private lemma P36Z_lt_pow18 {x : ℤ} (hx : 37 ≤ x) : P36Z x < (x ^ 2 - 431) ^ 18 := by
  set y := x - 37
  have hy0 : 0 ≤ y := by omega
  have heq : (x ^ 2 - 431) ^ 18 - P36Z x =
      12 * y ^ 34 + 15096 * y ^ 33 + 10466628 * y ^ 32 + 5117906304 * y ^ 31 + 1883402715136 * y ^ 30 + 536040664614144 * y ^ 29 + 120518678798784576 * y ^ 28 + 21825056246059774720 * y ^ 27 + 3238755164395693521408 * y ^ 26 + 399631472183323116891648 * y ^ 25 + 41497829208456663045291264 * y ^ 24 + 3661961208015198783190505472 * y ^ 23 + 276771491691553048730412552192 * y ^ 22 + 18027459110412955086194734067712 * y ^ 21 + 1016804927199606394256318338776576 * y ^ 20 + 49842269878397658262341085473748992 * y ^ 19 + 2128766367895843074019025050487771136 * y ^ 18 + 79347237133386868457454879469991571456 * y ^ 17 + 2583046231920986850530019629370905671680 * y ^ 16 + 73432037692514018718139177349820875636736 * y ^ 15 + 1821303219691713726670703926246023667187712 * y ^ 14 + 39339785219654720833945813736704403813892096 * y ^ 13 + 737961090031379274293244564668927180673204224 * y ^ 12 + 11976326160265429124466104126249370344873459712 * y ^ 11 + 167301724286563430258530761601858722280920711168 * y ^ 10 + 1998520161674092580836025326244964766779119108096 * y ^ 9 + 20242755327622210808969770220240864628000102088704 * y ^ 8 + 171959355400538728857132575338934920914878838865920 * y ^ 7 + 1207643509285859142685023209156796376780539052425216 * y ^ 6 + 6877533289562983664634197449742209671359965770547200 * y ^ 5 + 30920431539182246505308242826933486584907008416743424 * y ^ 4 + 105494753143025330115857064431039613110829578320084992 * y ^ 3 + 256430938344609493865863000546146157860929021966548992 * y ^ 2 + 395338770398523149774962275830341437438686166325395456 * y + 290410626080749900221849117915463533579204354701000704 := by
    have hx_eq : x = 37 + y := by omega
    rw [hx_eq]
    dsimp only [P36Z]
    ring
  have hpos : 0 < (x ^ 2 - 431) ^ 18 - P36Z x := by
    rw [heq]
    positivity
  omega

private lemma pow18_lt_P36Z {x : ℤ} (hx : 473 ≤ x) : (x ^ 2 - 432) ^ 18 < P36Z x := by
  set y := x - 473
  have hy0 : 0 ≤ y := by omega
  have heq : P36Z x - (x ^ 2 - 432) ^ 18 =
      6 * y ^ 34 + 96492 * y ^ 33 + 751689255 * y ^ 32 + 3778571912544 * y ^ 31 + 13774598169128048 * y ^ 30 + 38802139388488843488 * y ^ 29 + 87879233575992724955532 * y ^ 28 + 164386421862508733050563664 * y ^ 27 + 258921062666048364561345035160 * y ^ 26 + 348337350721174187835515563917264 * y ^ 25 + 404646321961715342961192046161338364 * y ^ 24 + 409275211294459756324900449994021447968 * y ^ 23 + 362754191194676482326829042351043417710608 * y ^ 22 + 283142211129328050253611922398916934211117984 * y ^ 21 + 195340671918782465634546280248705425802652807314 * y ^ 20 + 119431695000294287628622863177193205476132854128808 * y ^ 19 + 64822126888983699959508841455066453722222970418040636 * y ^ 18 + 31258537083820956492219033471431774879445317476434037416 * y ^ 17 + 13392538972261730068093215910130131620825449732133653772690 * y ^ 16 + 5093960935534202739153103012862970253042249176779715776240544 * y ^ 15 + 1717209968858118257006008830997384172229039903707312927926956048 * y ^ 14 + 511726729844620838653154625801623881033733147694457117295184580896 * y ^ 13 + 134311786974635245211643924326075351541849822732139649654963235379708 * y ^ 12 + 30897900871930984566285663845321732998744766203498800203231136883362768 * y ^ 11 + 6190217017576649540141044876017183369408850358231240385065764366682891160 * y ^ 10 + 1071125223371197132663441566980424625909895329155752356388219887810595612752 * y ^ 9 + 158357352465223975262263989497243437850192137064927202377082360625851040162188 * y ^ 8 + 19720119398679622257152599500688585869092094746866613706600899405695129746722016 * y ^ 7 + 2029096672078860821222442385305952249524228430130045473080685779720381935796121968 * y ^ 6 + 167937338882786577033840688028348659437754638470078972689344940029415289626645899360 * y ^ 5 + 10745983590854093417541344742800332988061514872476348552424939980426249514578291880423 * y ^ 4 + 498980602656189201344055792197559911281566631296086930571426548092779755368806074261436 * y ^ 3 + 14963818217214812536710439610868067747873697073923785176692576597461373601531858593681226 * y ^ 2 + 217775532773624365102623445624117890464591943586942333770898612112180852563229542832368764 * y + 11249274773453390422211402299316620740304622070225512532231973237352379340054186523171711 := by
    have hx_eq : x = 473 + y := by omega
    rw [hx_eq]
    dsimp only [P36Z]
    ring
  have hpos : 0 < P36Z x - (x ^ 2 - 432) ^ 18 := by
    rw [heq]
    positivity
  omega

private lemma quad_and_lin_bounds {u v : ℤ} (hv : 473 ≤ v) (hvu : v < u)
    (hPeq : P36Z u = 25 * P36Z v) :
    M2_lo * (v * v - 432) < D2 * (u * u - 431) ∧
    D2 * (u * u - 432) < M2_hi * (v * v - 431) ∧
    A_lo * v ^ 2 - 44 * D1 < D1 * u * v ∧
    D1 * u < A_hi * v := by
  have hu_sand : 473 ≤ u := by omega
  have hM2_lo_pow : M2_lo ^ 18 < 25 * D2 ^ 18 := by dsimp [M2_lo, D2]; norm_num
  have hM2_hi_pow : 25 * D2 ^ 18 < M2_hi ^ 18 := by dsimp [M2_hi, D2]; norm_num
  have hv_lo_pos : 0 < v ^ 2 - 432 := by nlinarith
  have hv_hi_pos : 0 < v ^ 2 - 431 := by nlinarith
  have hu_lo_pos : 0 < u ^ 2 - 432 := by nlinarith
  have hu_hi_pos : 0 < u ^ 2 - 431 := by nlinarith
  have hD2_pos : 0 < D2 := by dsimp [D2]; norm_num
  have hM2_lo_pos : 0 < M2_lo := by dsimp [M2_lo]; norm_num
  have hM2_hi_pos : 0 < M2_hi := by dsimp [M2_hi]; norm_num
  have hquad_lo : M2_lo * (v ^ 2 - 432) < D2 * (u ^ 2 - 431) := by
    have hpow : (M2_lo * (v ^ 2 - 432)) ^ 18 < (D2 * (u ^ 2 - 431)) ^ 18 := by
      rw [mul_pow, mul_pow]
      have h1 : (v ^ 2 - 432) ^ 18 < P36Z v := pow18_lt_P36Z hv
      have h2 : P36Z u < (u ^ 2 - 431) ^ 18 := P36Z_lt_pow18 (by omega)
      have h3 : 25 * (v ^ 2 - 432) ^ 18 < (u ^ 2 - 431) ^ 18 := by linarith only [h1, h2, hPeq]
      have hD2_18_pos : 0 < D2 ^ 18 := pow_pos hD2_pos 18
      have hv_18_pos : 0 < (v ^ 2 - 432) ^ 18 := pow_pos hv_lo_pos 18
      calc M2_lo ^ 18 * (v ^ 2 - 432) ^ 18
          < (25 * D2 ^ 18) * (v ^ 2 - 432) ^ 18 := mul_lt_mul_of_pos_right hM2_lo_pow hv_18_pos
        _ = D2 ^ 18 * (25 * (v ^ 2 - 432) ^ 18) := by ring
        _ < D2 ^ 18 * (u ^ 2 - 431) ^ 18 := mul_lt_mul_of_pos_left h3 hD2_18_pos
    exact lt_of_pow_lt_pow_left₀ 18 (by positivity) hpow
  have hquad_hi : D2 * (u ^ 2 - 432) < M2_hi * (v ^ 2 - 431) := by
    have hpow : (D2 * (u ^ 2 - 432)) ^ 18 < (M2_hi * (v ^ 2 - 431)) ^ 18 := by
      rw [mul_pow, mul_pow]
      have h1 : (u ^ 2 - 432) ^ 18 < P36Z u := pow18_lt_P36Z hu_sand
      have h2 : P36Z v < (v ^ 2 - 431) ^ 18 := P36Z_lt_pow18 (by omega)
      have h3 : (u ^ 2 - 432) ^ 18 < 25 * (v ^ 2 - 431) ^ 18 := by linarith only [h1, h2, hPeq]
      have hD2_18_pos : 0 < D2 ^ 18 := pow_pos hD2_pos 18
      have hv_18_pos : 0 < (v ^ 2 - 431) ^ 18 := pow_pos hv_hi_pos 18
      calc D2 ^ 18 * (u ^ 2 - 432) ^ 18
          < D2 ^ 18 * (25 * (v ^ 2 - 431) ^ 18) := mul_lt_mul_of_pos_left h3 hD2_18_pos
        _ = (25 * D2 ^ 18) * (v ^ 2 - 431) ^ 18 := by ring
        _ < M2_hi ^ 18 * (v ^ 2 - 431) ^ 18 := mul_lt_mul_of_pos_right hM2_hi_pow hv_18_pos
    exact lt_of_pow_lt_pow_left₀ 18 (by positivity) hpow
  have hlin_hi : D1 * u < A_hi * v := by
    have hc_ineq : 432 * D2 < 431 * M2_hi := by dsimp [D2, M2_hi]; norm_num
    have hu2_lt : D2 * u ^ 2 < M2_hi * v ^ 2 := by linarith only [hquad_hi, hc_ineq]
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
  have hlin_lo : A_lo * v ^ 2 - 44 * D1 < D1 * u * v := by
    have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
    have hA_lo_pos : 0 < A_lo := by dsimp [A_lo]; norm_num
    have hc4 : 0 < D1 ^ 2 * M2_lo - D2 * A_lo ^ 2 := by dsimp [D1, M2_lo, D2, A_lo]; norm_num
    have hc2 : 0 < (D1 ^ 2 * (431 * D2 - 432 * M2_lo) + 88 * D1 * D2 * A_lo) * 473 ^ 2 - 1936 * D1 ^ 2 * D2 := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hc2_pos : 0 < D1 ^ 2 * (431 * D2 - 432 * M2_lo) + 88 * D1 * D2 * A_lo := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hv_sq_ge : 473 ^ 2 ≤ v ^ 2 := by nlinarith only [hv]
    have hv_sq_pos : 0 < v ^ 2 := by positivity
    have hpoly_pos : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
        (D1 ^ 2 * (431 * D2 - 432 * M2_lo) + 88 * D1 * D2 * A_lo) * v ^ 2 - 1936 * D1 ^ 2 * D2 := by
      have h1 : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 := by positivity
      have h2 : (D1 ^ 2 * (431 * D2 - 432 * M2_lo) + 88 * D1 * D2 * A_lo) * 473 ^ 2 ≤
          (D1 ^ 2 * (431 * D2 - 432 * M2_lo) + 88 * D1 * D2 * A_lo) * v ^ 2 :=
        mul_le_mul_of_nonneg_left hv_sq_ge (le_of_lt hc2_pos)
      linarith only [h1, h2, hc2]
    have hsq_le : D2 * (A_lo * v ^ 2 - 44 * D1) ^ 2 <
        D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 432) + 431 * D2) := by
      have hid : D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 432) + 431 * D2) -
          D2 * (A_lo * v ^ 2 - 44 * D1) ^ 2 =
          (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
          (D1 ^ 2 * (431 * D2 - 432 * M2_lo) + 88 * D1 * D2 * A_lo) * v ^ 2 - 1936 * D1 ^ 2 * D2 := by
        ring
      linarith only [hid, hpoly_pos]
    have hmul_u2 : M2_lo * (v ^ 2 - 432) + 431 * D2 < D2 * u ^ 2 := by linarith only [hquad_lo]
    have hsq_lt : D2 * (A_lo * v ^ 2 - 44 * D1) ^ 2 < D2 * (D1 * u * v) ^ 2 := by
      calc D2 * (A_lo * v ^ 2 - 44 * D1) ^ 2
          < D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 432) + 431 * D2) := hsq_le
        _ < D1 ^ 2 * v ^ 2 * (D2 * u ^ 2) := mul_lt_mul_of_pos_left hmul_u2 (by positivity)
        _ = D2 * (D1 * u * v) ^ 2 := by ring
    have hsq' : (A_lo * v ^ 2 - 44 * D1) ^ 2 < (D1 * u * v) ^ 2 :=
      lt_of_mul_lt_mul_left hsq_lt (le_of_lt hD2_pos)
    have hrhs_pos : 0 < D1 * u * v := by positivity
    nlinarith only [hsq', hrhs_pos]
  refine ⟨?_, ?_, hlin_lo, hlin_hi⟩
  · simpa [sq] using hquad_lo
  · simpa [sq] using hquad_hi

private lemma checkRangeA_sound {pk qk pk1 qk1 B A_lo_w : ℤ} {k : ℕ}
    (h : checkRangeA pk qk pk1 qk1 B A_lo_w k = true) :
    ∀ t < k, checkPair36 ((A_lo_w + (t : ℤ)) * qk + B * qk1) ((A_lo_w + (t : ℤ)) * pk + B * pk1) = true := by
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
    (hv_ge_lo : (866 : ℤ) ≤ ((2 * n + 37 : ℕ) : ℤ))
    (hv_lo : qk ≤ ((2 * n + 37 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 37 : ℕ) : ℤ) ≤ qk1)
    (hmn : n < m)
    (hmid : P36 (2 * m + 37) = 25 * P36 (2 * n + 37)) : False := by
  simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hqk_pos, hqk_lt, hdet_pm, hdet_eq, herr_lo, herr_hi⟩, hRB⟩
  set u : ℤ := ((2 * m + 37 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 37 : ℕ) : ℤ)
  have hPeq : P36Z u = 25 * P36Z v := by
    have hzm : (P36 (2 * m + 37) : ℤ) = P36Z u := P36_cast (by omega)
    have hzn : (P36 (2 * n + 37) : ℤ) = P36Z v := P36_cast (by omega)
    have hmidz : (P36 (2 * m + 37) : ℤ) = 25 * (P36 (2 * n + 37) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  obtain ⟨hquad_lo, hquad_hi, hlin_lo, hlin_hi⟩ :=
    quad_and_lin_bounds (by omega) (by omega) hPeq
  set b : ℤ := qk * u - pk * v
  have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
  have hv_pos : 0 < v := by omega
  have hb_lo : -44 ≤ b := by
    have hmul : qk * (A_lo * v ^ 2 - 44 * D1) < qk * (D1 * u * v) :=
      mul_lt_mul_of_pos_left hlin_lo hqk_pos
    have h1 : (qk * A_lo - D1 * pk) * v ^ 2 - 44 * D1 * qk < (D1 * v) * b := by
      have hrhs : (D1 * v) * b = qk * (D1 * u * v) - D1 * pk * v ^ 2 := by dsimp [b]; ring
      have hlhs : (qk * A_lo - D1 * pk) * v ^ 2 - 44 * D1 * qk =
          qk * (A_lo * v ^ 2 - 44 * D1) - D1 * pk * v ^ 2 := by ring
      linarith only [hmul, hrhs, hlhs]
    have h2 : -(D1 * v) < (qk * A_lo - D1 * pk) * v ^ 2 := by
      by_cases hneg : qk * A_lo - D1 * pk < 0
      · have hle : (qk * A_lo - D1 * pk) * qk1 ≤ (qk * A_lo - D1 * pk) * v := by
          nlinarith only [hneg, hv_hi]
        have hlt : -D1 < (qk * A_lo - D1 * pk) * v := lt_of_lt_of_le herr_lo hle
        nlinarith only [hlt, hv_pos]
      · have hnn : 0 ≤ (qk * A_lo - D1 * pk) * v ^ 2 := by nlinarith only [hneg, hv_pos]
        nlinarith only [hnn, hD1_pos, hv_pos]
    have h3 : -44 * (D1 * v) ≤ -44 * D1 * qk := by nlinarith only [hv_lo, hD1_pos]
    have h4 : (D1 * v) * (-45) < (D1 * v) * b := by linarith only [h1, h2, h3]
    have h5 : -45 < b := lt_of_mul_lt_mul_left h4 (mul_nonneg (le_of_lt hD1_pos) (le_of_lt hv_pos))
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
  have hj_lt : j < 45 := by omega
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
  dsimp only [checkPair36] at hpair
  have hcond1 : ¬ (v < 866 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1) := by omega
  have hcond2 : ¬ ¬ (M2_lo * (v * v - 432) < D2 * (u * u - 431) ∧
      D2 * (u * u - 432) < M2_hi * (v * v - 431)) := not_not.mpr ⟨hquad_lo, hquad_hi⟩
  simp only [hcond1, hcond2, ↓reduceIte, decide_eq_true_eq] at hpair
  have hu_toNat : u.toNat = 2 * m + 37 := by dsimp [u]; omega
  have hv_toNat : v.toNat = 2 * n + 37 := by dsimp [v]; omega
  rw [hu_toNat, hv_toNat] at hpair
  exact hpair hmid

private lemma checkChain_sound {lo hi : ℤ} {ws : List (ℤ × ℤ × ℤ × ℤ × ℤ)} {m n : ℕ}
    (hc : checkChain lo ws hi = true)
    (hv_ge_lo : (866 : ℤ) ≤ ((2 * n + 37 : ℕ) : ℤ))
    (hv_lo : lo ≤ ((2 * n + 37 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 37 : ℕ) : ℤ) < hi)
    (hmn : n < m)
    (hmid : P36 (2 * m + 37) = 25 * P36 (2 * n + 37)) : False := by
  induction ws generalizing lo with
  | nil =>
    simp only [checkChain, decide_eq_true_eq] at hc
    omega
  | cons w rest ih =>
    rcases w with ⟨pk, qk, pk1, qk1, det⟩
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hle : ((2 * n + 37 : ℕ) : ℤ) ≤ qk1
    · exact checkWindow_sound hc.1.2 hv_ge_lo (le_trans hc.1.1 hv_lo) hle hmn hmid
    · exact ih hc.2 (by omega)

/-! ## 3. Exact Square Completion, Modular Divisibility, and Level-1 Asymptotic Bound -/

private lemma P36Z_eq (x : ℤ) : P36Z x = Q36Z x ^ 2 + R36Z x := by
  dsimp only [P36Z, Q36Z, R36Z]
  ring

private lemma Q36Z_shift37 (y : ℤ) :
    Q36Z (37 + y) = y ^ 18 + 666 * y ^ 17 + 205572 * y ^ 16 + 39032928 * y ^ 15 + 5102743704 * y ^ 14 + 487066477968 * y ^ 13 + 35125984961152 * y ^ 12 + 1953559324946880 * y ^ 11 + 84770206315693152 * y ^ 10 + 2884729995233297856 * y ^ 9 + 76958121041626673280 * y ^ 8 + 1600435968528672216576 * y ^ 7 + 25649809067746667627776 * y ^ 6 + 310948513958048542152192 * y ^ 5 + 2770649574204982753898496 * y ^ 4 + 17356230737811967960221696 * y ^ 3 + 71078797405019150070216192 * y ^ 2 + 166426353678896945896946688 * y + 160980910164832392994682880 := by
  dsimp only [Q36Z]
  ring

private lemma negR36Z_shift37 (y : ℤ) :
    -R36Z (37 + y) = 412274006574786234152902656 * y ^ 16 + 244066211892273450618518372352 * y ^ 15 + 66613967420167574459624515829760 * y ^ 14 + 11117170038010238797312883577323520 * y ^ 13 + 1268595769182212021698608804707401728 * y ^ 12 + 104848726394288412739900145374374002688 * y ^ 11 + 6485329540058344385154941717133360758784 * y ^ 10 + 305862115509838802865661818794557211934720 * y ^ 9 + 11100469018894034641305587308790832957751296 * y ^ 8 + 310572547451788266435668471013118778548420608 * y ^ 7 + 6665117404206511656304471732485452293830868992 * y ^ 6 + 108356774569721657026669652866801137228007342080 * y ^ 5 + 1305402455031927253550614270571241236273222123520 * y ^ 4 + 11238892358530886274978799751048754605381781553152 * y ^ 3 + 65040521181881784549101081567099654639466146955264 * y ^ 2 + 225413573997436038586242807835933778953863828602880 * y + 351666671211974997162803246333024027722044565094400 := by
  dsimp only [R36Z]
  ring

private lemma Q36Z_pos {v : ℤ} (hv : 37 ≤ v) : 0 < Q36Z v := by
  set y := v - 37
  have hy0 : 0 ≤ y := by omega
  have hsh := Q36Z_shift37 y
  rw [show 37 + y = v by omega] at hsh
  rw [hsh]
  positivity

private lemma R36Z_lt_of_lt {v u : ℤ} (hv : 37 ≤ v) (hvu : v < u) : R36Z u < R36Z v := by
  set xlo := v - 37
  set xhi := u - 37
  have hx0 : 0 ≤ xlo := by omega
  have hlt : xlo < xhi := by omega
  have h1 := negR36Z_shift37 xlo
  have h2 := negR36Z_shift37 xhi
  rw [show 37 + xlo = v by omega] at h1
  rw [show 37 + xhi = u by omega] at h2
  have hneg : -R36Z v < -R36Z u := by
    rw [h1, h2]
    have hpow16 : xlo ^ 16 ≤ xhi ^ 16 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 16
    have hm16 : (412274006574786234152902656 : ℤ) * xlo ^ 16 ≤ (412274006574786234152902656 : ℤ) * xhi ^ 16 := by linarith only [hpow16]
    have hpow15 : xlo ^ 15 ≤ xhi ^ 15 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 15
    have hm15 : (244066211892273450618518372352 : ℤ) * xlo ^ 15 ≤ (244066211892273450618518372352 : ℤ) * xhi ^ 15 := by linarith only [hpow15]
    have hpow14 : xlo ^ 14 ≤ xhi ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 14
    have hm14 : (66613967420167574459624515829760 : ℤ) * xlo ^ 14 ≤ (66613967420167574459624515829760 : ℤ) * xhi ^ 14 := by linarith only [hpow14]
    have hpow13 : xlo ^ 13 ≤ xhi ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 13
    have hm13 : (11117170038010238797312883577323520 : ℤ) * xlo ^ 13 ≤ (11117170038010238797312883577323520 : ℤ) * xhi ^ 13 := by linarith only [hpow13]
    have hpow12 : xlo ^ 12 ≤ xhi ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 12
    have hm12 : (1268595769182212021698608804707401728 : ℤ) * xlo ^ 12 ≤ (1268595769182212021698608804707401728 : ℤ) * xhi ^ 12 := by linarith only [hpow12]
    have hpow11 : xlo ^ 11 ≤ xhi ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 11
    have hm11 : (104848726394288412739900145374374002688 : ℤ) * xlo ^ 11 ≤ (104848726394288412739900145374374002688 : ℤ) * xhi ^ 11 := by linarith only [hpow11]
    have hpow10 : xlo ^ 10 ≤ xhi ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 10
    have hm10 : (6485329540058344385154941717133360758784 : ℤ) * xlo ^ 10 ≤ (6485329540058344385154941717133360758784 : ℤ) * xhi ^ 10 := by linarith only [hpow10]
    have hpow9 : xlo ^ 9 ≤ xhi ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 9
    have hm9 : (305862115509838802865661818794557211934720 : ℤ) * xlo ^ 9 ≤ (305862115509838802865661818794557211934720 : ℤ) * xhi ^ 9 := by linarith only [hpow9]
    have hpow8 : xlo ^ 8 ≤ xhi ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 8
    have hm8 : (11100469018894034641305587308790832957751296 : ℤ) * xlo ^ 8 ≤ (11100469018894034641305587308790832957751296 : ℤ) * xhi ^ 8 := by linarith only [hpow8]
    have hpow7 : xlo ^ 7 ≤ xhi ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 7
    have hm7 : (310572547451788266435668471013118778548420608 : ℤ) * xlo ^ 7 ≤ (310572547451788266435668471013118778548420608 : ℤ) * xhi ^ 7 := by linarith only [hpow7]
    have hpow6 : xlo ^ 6 ≤ xhi ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 6
    have hm6 : (6665117404206511656304471732485452293830868992 : ℤ) * xlo ^ 6 ≤ (6665117404206511656304471732485452293830868992 : ℤ) * xhi ^ 6 := by linarith only [hpow6]
    have hpow5 : xlo ^ 5 ≤ xhi ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 5
    have hm5 : (108356774569721657026669652866801137228007342080 : ℤ) * xlo ^ 5 ≤ (108356774569721657026669652866801137228007342080 : ℤ) * xhi ^ 5 := by linarith only [hpow5]
    have hpow4 : xlo ^ 4 ≤ xhi ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 4
    have hm4 : (1305402455031927253550614270571241236273222123520 : ℤ) * xlo ^ 4 ≤ (1305402455031927253550614270571241236273222123520 : ℤ) * xhi ^ 4 := by linarith only [hpow4]
    have hpow3 : xlo ^ 3 ≤ xhi ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 3
    have hm3 : (11238892358530886274978799751048754605381781553152 : ℤ) * xlo ^ 3 ≤ (11238892358530886274978799751048754605381781553152 : ℤ) * xhi ^ 3 := by linarith only [hpow3]
    have hpow2 : xlo ^ 2 ≤ xhi ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 2
    have hm2 : (65040521181881784549101081567099654639466146955264 : ℤ) * xlo ^ 2 ≤ (65040521181881784549101081567099654639466146955264 : ℤ) * xhi ^ 2 := by linarith only [hpow2]
    have hlt1 : (225413573997436038586242807835933778953863828602880 : ℤ) * xlo < (225413573997436038586242807835933778953863828602880 : ℤ) * xhi := by linarith only [hlt]
    linarith only [hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]
  omega

private lemma negR36_s5_strictMono {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    negR36_s5 a < negR36_s5 b := by
  have hx0 : 0 ≤ a := ha
  dsimp only [negR36_s5]
  have hpow16 : a ^ 16 ≤ b ^ 16 := pow_le_pow_left₀ hx0 (le_of_lt hab) 16
  have hm16 : (412274006574786234152902656 : ℤ) * a ^ 16 ≤ (412274006574786234152902656 : ℤ) * b ^ 16 := by linarith only [hpow16]
  have hpow15 : a ^ 15 ≤ b ^ 15 := pow_le_pow_left₀ hx0 (le_of_lt hab) 15
  have hm15 : (1220331059461367253092591861760 : ℤ) * a ^ 15 ≤ (1220331059461367253092591861760 : ℤ) * b ^ 15 := by linarith only [hpow15]
  have hpow14 : a ^ 14 ≤ b ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hab) 14
  have hm14 : (1665349185504189361490612895744000 : ℤ) * a ^ 14 ≤ (1665349185504189361490612895744000 : ℤ) * b ^ 14 := by linarith only [hpow14]
  have hpow13 : a ^ 13 ≤ b ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hab) 13
  have hm13 : (1389646254751279849664110447165440000 : ℤ) * a ^ 13 ≤ (1389646254751279849664110447165440000 : ℤ) * b ^ 13 := by linarith only [hpow13]
  have hpow12 : a ^ 12 ≤ b ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hab) 12
  have hm12 : (792872355738882513561630502942126080000 : ℤ) * a ^ 12 ≤ (792872355738882513561630502942126080000 : ℤ) * b ^ 12 := by linarith only [hpow12]
  have hpow11 : a ^ 11 ≤ b ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hab) 11
  have hm11 : (327652269982151289812187954294918758400000 : ℤ) * a ^ 11 ≤ (327652269982151289812187954294918758400000 : ℤ) * b ^ 11 := by linarith only [hpow11]
  have hpow10 : a ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hab) 10
  have hm10 : (101333274063411631018045964330208761856000000 : ℤ) * a ^ 10 ≤ (101333274063411631018045964330208761856000000 : ℤ) * b ^ 10 := by linarith only [hpow10]
  have hpow9 : a ^ 9 ≤ b ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hab) 9
  have hm9 : (23895477774206156473879829593324782182400000000 : ℤ) * a ^ 9 ≤ (23895477774206156473879829593324782182400000000 : ℤ) * b ^ 9 := by linarith only [hpow9]
  have hpow8 : a ^ 8 ≤ b ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hab) 8
  have hm8 : (4336120710505482281759995042496419124121600000000 : ℤ) * a ^ 8 ≤ (4336120710505482281759995042496419124121600000000 : ℤ) * b ^ 8 := by linarith only [hpow8]
  have hpow7 : a ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hab) 7
  have hm7 : (606587006741773957882164982447497614352384000000000 : ℤ) * a ^ 7 ≤ (606587006741773957882164982447497614352384000000000 : ℤ) * b ^ 7 := by linarith only [hpow7]
  have hpow6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hab) 6
  have hm6 : (65089037150454215393598356762553245056942080000000000 : ℤ) * a ^ 6 ≤ (65089037150454215393598356762553245056942080000000000 : ℤ) * b ^ 6 := by linarith only [hpow6]
  have hpow5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hab) 5
  have hm5 : (5290858133287190284505354143886774278711296000000000000 : ℤ) * a ^ 5 ≤ (5290858133287190284505354143886774278711296000000000000 : ℤ) * b ^ 5 := by linarith only [hpow5]
  have hpow4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hab) 4
  have hm4 : (318701771248029114636380437151181942449517120000000000000 : ℤ) * a ^ 4 ≤ (318701771248029114636380437151181942449517120000000000000 : ℤ) * b ^ 4 := by linarith only [hpow4]
  have hpow3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hab) 3
  have hm3 : (13719351023597273284886230164854436774147682560000000000000 : ℤ) * a ^ 3 ≤ (13719351023597273284886230164854436774147682560000000000000 : ℤ) * b ^ 3 := by linarith only [hpow3]
  have hpow2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hab) 2
  have hm2 : (396975837291758938898322031049192228024085369600000000000000 : ℤ) * a ^ 2 ≤ (396975837291758938898322031049192228024085369600000000000000 : ℤ) * b ^ 2 := by linarith only [hpow2]
  have hlt1 : (6879076354902222857246179438352471281551020160000000000000000 : ℤ) * a < (6879076354902222857246179438352471281551020160000000000000000 : ℤ) * b := by linarith only [hab]
  linarith only [hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]

private lemma negR36_s5_eval (u : ℤ) : -5 ^ 16 * R36Z u = negR36_s5 (5 * u - 185) := by
  dsimp only [R36Z, negR36_s5]
  ring

private lemma Q36Z_2048_odd (a : ℤ) : ∃ k : ℤ, Q36Z (2 * a + 1) = 2048 * (2 * k + 1) := by
  set c := a / 2
  have ha_cases : 2 * a + 1 = 4 * c + 1 ∨ 2 * a + 1 = 4 * c + 3 := by omega
  rcases ha_cases with h | h
  · rw [h]
    refine ⟨16777216 * c ^ 18 + 75497472 * c ^ 17 - 3913285632 * c ^ 16 - 16080961536 * c ^ 15 + 365409337344 * c ^ 14 + 1349661229056 * c ^ 13 - 17615162703872 * c ^ 12 - 57277964943360 * c ^ 11 + 471663023972352 * c ^ 10 + 1312460177190912 * c ^ 9 - 7036847969372160 * c ^ 8 - 16082640002230272 * c ^ 7 + 55457193618816256 * c ^ 6 + 97612695652155264 * c ^ 5 - 213570345855517056 * c ^ 4 - 255457268852313312 * c ^ 3 - 304326852909710058 * c ^ 2 - 119171001306518829 * c - 42608797199617563698, ?_⟩
    dsimp only [Q36Z]; ring
  · rw [h]
    refine ⟨16777216 * c ^ 18 + 226492416 * c ^ 17 - 2629828608 * c ^ 16 - 43109056512 * c ^ 15 + 137029484544 * c ^ 14 + 3227193704448 * c ^ 13 - 1869577453568 * c ^ 12 - 121911722311680 * c ^ 11 - 64889066201088 * c ^ 10 + 2480361643708416 * c ^ 9 + 2519531225425920 * c ^ 8 - 26914782865250304 * c ^ 7 - 31177649604725504 * c ^ 6 + 143828140436330112 * c ^ 5 + 143814064943840256 * c ^ 4 - 345297754871560224 * c ^ 3 - 847049329907678538 * c ^ 2 - 683117989603207047 * c - 42785977944718354703, ?_⟩
    dsimp only [Q36Z]; ring

private lemma Q36Z_6561_dvd (x : ℤ) : (6561 : ℤ) ∣ Q36Z x := by
  set q := x / 9
  set r := x % 9
  have hx_eq : x = 9 * q + r := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
  rcases hr with h | h | h | h | h | h | h | h | h
  · refine ⟨22876792454961 * q ^ 18 - 1097238749228685 * q ^ 16 + 21056147059272444 * q ^ 14 - 208477831082899500 * q ^ 12 + 1145819638453271670 * q ^ 10 - 3506503809791634750 * q ^ 8 + 5667843853237651740 * q ^ 6 - 4429765370502693900 * q ^ 4 - 646466852293093055 * q ^ 2 - 26591816672810985725, ?_⟩
    rw [hx_eq, h]; dsimp only [Q36Z]; ring
  · refine ⟨22876792454961 * q ^ 18 + 45753584909922 * q ^ 17 - 1054027030147092 * q ^ 16 - 1925039720654496 * q ^ 15 + 19441277731793304 * q ^ 14 + 31914453939527376 * q ^ 13 - 185125731026167872 * q ^ 12 - 267537822956228160 * q ^ 11 + 979144801261291872 * q ^ 10 + 1210929078171033792 * q ^ 9 - 2885547470440671360 * q ^ 8 - 2931061140406467072 * q ^ 7 + 4492032683124116736 * q ^ 6 + 3514057043477589504 * q ^ 5 - 3417125533688272896 * q ^ 4 - 1816585022949783552 * q ^ 3 - 961823140060318208 * q ^ 2 - 167395206224794624 * q - 26600462327333263360, ?_⟩
    rw [hx_eq, h]; dsimp only [Q36Z]; ring
  · refine ⟨22876792454961 * q ^ 18 + 91507169819844 * q ^ 17 - 924391872902313 * q ^ 16 - 3696437773463328 * q ^ 15 + 14724704472560604 * q ^ 14 + 58871258346336912 * q ^ 13 - 118673929098350748 * q ^ 12 - 474409640283092640 * q ^ 11 + 516684110687764182 * q ^ 10 + 2065454880738417144 * q ^ 9 - 1204367303800072710 * q ^ 8 - 4812448164796531296 * q ^ 7 + 1383313670657256636 * q ^ 6 + 5554351659577201488 * q ^ 5 - 801572732314748604 * q ^ 4 - 2796392684961448416 * q ^ 3 - 1763182567472209823 * q ^ 2 - 464072997843589788 * q - 26633881577542117625, ?_⟩
    rw [hx_eq, h]; dsimp only [Q36Z]; ring
  · refine ⟨22876792454961 * q ^ 18 + 137260754729766 * q ^ 17 - 708333277494348 * q ^ 16 - 5160552490580832 * q ^ 15 + 7290531451188504 * q ^ 14 + 76311093937681008 * q ^ 13 - 19648237068269568 * q ^ 12 - 569433582571654080 * q ^ 11 - 134705899339735968 * q ^ 10 + 2288482417177160256 * q ^ 9 + 1033165273126216320 * q ^ 8 - 4905219177191867904 * q ^ 7 - 2525389617982765824 * q ^ 6 + 5177813055707884032 * q ^ 5 + 2301025039101444096 * q ^ 4 - 2455450701308872704 * q ^ 3 - 2677094178473650688 * q ^ 2 - 959551195272543232 * q - 26711075394233559040, ?_⟩
    rw [hx_eq, h]; dsimp only [Q36Z]; ring
  · refine ⟨22876792454961 * q ^ 18 + 183014339639688 * q ^ 17 - 405851243923197 * q ^ 16 - 6163742204161344 * q ^ 15 - 2221067716299396 * q ^ 14 + 80471301930752544 * q ^ 13 + 95367268643746068 * q ^ 12 - 519628898298323520 * q ^ 11 - 815911952534643978 * q ^ 10 + 1754740393858426608 * q ^ 9 + 3118141843859616930 * q ^ 8 - 3020574169324283328 * q ^ 7 - 5728496262394736484 * q ^ 6 + 2344739784471808416 * q ^ 5 + 4490232314275569204 * q ^ 4 - 887651572251803328 * q ^ 3 - 3261551882463584063 * q ^ 2 - 1629151092297687096 * q - 26853678332659521005, ?_⟩
    rw [hx_eq, h]; dsimp only [Q36Z]; ring
  · refine ⟨22876792454961 * q ^ 18 + 228767924549610 * q ^ 17 - 16945772188860 * q ^ 16 - 6552365246359200 * q ^ 15 - 12913849967470056 * q ^ 14 + 68784214292655120 * q ^ 13 + 205168661757417600 * q ^ 12 - 317398626378792000 * q ^ 11 - 1342394592285682080 * q ^ 10 + 532752694173144000 * q ^ 9 + 4310914358116944000 * q ^ 8 + 372086144994240000 * q ^ 7 - 6827749511766485760 * q ^ 6 - 1988058355317619200 * q ^ 5 + 4623667247988633600 * q ^ 4 + 1227419568868608000 * q ^ 3 - 3206656514443143680 * q ^ 2 - 2361008045896115200 * q - 27075466065665689600, ?_⟩
    rw [hx_eq, h]; dsimp only [Q36Z]; ring
  · refine ⟨22876792454961 * q ^ 18 + 274521509459532 * q ^ 17 + 458383137708663 * q ^ 16 - 6172779949328736 * q ^ 15 - 23635502793480996 * q ^ 14 + 40275483990373296 * q ^ 13 + 285945946840700388 * q ^ 12 + 14589194944534560 * q ^ 11 - 1538469251795214378 * q ^ 10 - 1105401501814070808 * q ^ 9 + 4042949606195729850 * q ^ 8 + 4206818124504700128 * q ^ 7 - 5031838782669439044 * q ^ 6 - 6108008307318940176 * q ^ 5 + 2319237076012952004 * q ^ 4 + 2855747922718121568 * q ^ 3 - 2497541652193055903 * q ^ 2 - 3004965123469042644 * q - 27375046558646107865, ?_⟩
    rw [hx_eq, h]; dsimp only [Q36Z]; ring
  · refine ⟨22876792454961 * q ^ 18 + 320275094369454 * q ^ 17 + 1020135485769372 * q ^ 16 - 4871344645224288 * q ^ 15 - 32977644239080296 * q ^ 14 - 4037584759257168 * q ^ 13 + 313872205934590272 * q ^ 12 + 421588937437093440 * q ^ 11 - 1275756115612049568 * q ^ 10 - 2715080942471115456 * q ^ 9 + 2108454586801637760 * q ^ 8 + 7060696836049672704 * q ^ 7 - 538295907641819904 * q ^ 6 - 8089074516426849792 * q ^ 5 - 1763777075103074304 * q ^ 4 + 3020459739953854464 * q ^ 3 - 1467421247014865408 * q ^ 2 - 3446584526950878208 * q - 27735606519664015360, ?_⟩
    rw [hx_eq, h]; dsimp only [Q36Z]; ring
  · refine ⟨22876792454961 * q ^ 18 + 366028679279376 * q ^ 17 + 1668311271993267 * q ^ 16 - 2494417666200192 * q ^ 15 - 39275822902606596 * q ^ 14 - 60747706239579072 * q ^ 13 + 268268111094553812 * q ^ 12 + 818800564984214400 * q ^ 11 - 511579422503451018 * q ^ 10 - 3753203599441357344 * q ^ 9 - 1196558619491145150 * q ^ 8 + 7543552233482349696 * q ^ 7 + 5332363750826194716 * q ^ 6 - 6512588852874003648 * q ^ 5 - 6002170468496616204 * q ^ 4 + 1262345461048642176 * q ^ 3 - 700842972532365503 * q ^ 2 - 3676610328165386352 * q - 28132938687584316605, ?_⟩
    rw [hx_eq, h]; dsimp only [Q36Z]; ring

private lemma Q36Z_5_dvd (x : ℤ) : (5 : ℤ) ∣ Q36Z x := by
  set q := x / 5
  set r := x % 5
  have hx_eq : x = 5 * q + r := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr with h | h | h | h | h
  · refine ⟨762939453125 * q ^ 18 - 118560791015625 * q ^ 16 + 7371635742187500 * q ^ 14 - 236477514648437500 * q ^ 12 + 4211058200917968750 * q ^ 10 - 41753636662089843750 * q ^ 8 + 218666815325526687500 * q ^ 6 - 553720671312836737500 * q ^ 4 - 261819075178702687275 * q ^ 2 - 34893781838062575468345, ?_⟩
    rw [hx_eq, h]; dsimp only [Q36Z]; ring
  · refine ⟨762939453125 * q ^ 18 + 2746582031250 * q ^ 17 - 113891601562500 * q ^ 16 - 374414062500000 * q ^ 15 + 6806279296875000 * q ^ 14 + 20111519531250000 * q ^ 13 - 209989103125000000 * q ^ 12 - 546245240625000000 * q ^ 11 + 3598503295687500000 * q ^ 10 + 8010621198675000000 * q ^ 9 - 34359609225450000000 * q ^ 8 - 62822812508712000000 * q ^ 7 + 173303730058800800000 * q ^ 6 + 244031739130388160000 * q ^ 5 - 427140691711034112000 * q ^ 4 - 408731630163701299200 * q ^ 3 - 389538371724428874240 * q ^ 2 - 122031105337875280896 * q - 34905126665926708180992, ?_⟩
    rw [hx_eq, h]; dsimp only [Q36Z]; ring
  · refine ⟨762939453125 * q ^ 18 + 5493164062500 * q ^ 17 - 99884033203125 * q ^ 16 - 718945312500000 * q ^ 15 + 5155034179687500 * q ^ 14 + 37098878906250000 * q ^ 13 - 134612470117187500 * q ^ 12 - 968625689062500000 * q ^ 11 + 1898891229105468750 * q ^ 10 + 13663538972521875000 * q ^ 9 - 14340983936805468750 * q ^ 8 - 103147465809253500000 * q ^ 7 + 53368582972887987500 * q ^ 6 + 385718865248416770000 * q ^ 5 - 100196591539343575500 * q ^ 4 - 629188354116325893600 * q ^ 3 - 714088939826244978315 * q ^ 2 - 338309215427976955452 * q - 34948979406050766747525, ?_⟩
    rw [hx_eq, h]; dsimp only [Q36Z]; ring
  · refine ⟨762939453125 * q ^ 18 + 8239746093750 * q ^ 17 - 76538085937500 * q ^ 16 - 1003710937500000 * q ^ 15 + 2552373046875000 * q ^ 14 + 48088933593750000 * q ^ 13 - 22287100000000000 * q ^ 12 - 1162640784375000000 * q ^ 11 - 495064286812500000 * q ^ 10 + 15138926048025000000 * q ^ 9 + 12302398561650000000 * q ^ 8 - 105135870567384000000 * q ^ 7 - 97430155014767200000 * q ^ 6 + 359570351090825280000 * q ^ 5 + 287628129887680512000 * q ^ 4 - 552476407794496358400 * q ^ 3 - 1084223142281828528640 * q ^ 2 - 699512821353684016128 * q - 35050273132313276172288, ?_⟩
    rw [hx_eq, h]; dsimp only [Q36Z]; ring
  · refine ⟨762939453125 * q ^ 18 + 10986328125000 * q ^ 17 - 43853759765625 * q ^ 16 - 1198828125000000 * q ^ 15 - 777583007812500 * q ^ 14 + 50710570312500000 * q ^ 13 + 108175600976562500 * q ^ 12 - 1060952090625000000 * q ^ 11 - 2998598211832031250 * q ^ 10 + 11608079160543750000 * q ^ 9 + 37129222915947656250 * q ^ 8 - 64741387374063000000 * q ^ 7 - 221006800246710512500 * q ^ 6 + 162829151699431140000 * q ^ 5 + 561279039284446150500 * q ^ 4 - 199721603756655748800 * q ^ 3 - 1320928512397751545515 * q ^ 2 - 1187651146285013892984 * q - 35237396708115823462761, ?_⟩
    rw [hx_eq, h]; dsimp only [Q36Z]; ring

private lemma Q36Z_diff_134369280_dvd (a b : ℤ) :
    (134369280 : ℤ) ∣ 5 * Q36Z (2 * b + 1) - Q36Z (2 * a + 1) := by
  obtain ⟨ka, hka⟩ := Q36Z_2048_odd a
  obtain ⟨kb, hkb⟩ := Q36Z_2048_odd b
  obtain ⟨q3a, hq3a⟩ := Q36Z_6561_dvd (2 * a + 1)
  obtain ⟨q3b, hq3b⟩ := Q36Z_6561_dvd (2 * b + 1)
  obtain ⟨q5a, hq5a⟩ := Q36Z_5_dvd (2 * a + 1)
  obtain ⟨q5b, hq5b⟩ := Q36Z_5_dvd (2 * b + 1)
  set Z := 5 * Q36Z (2 * b + 1) - Q36Z (2 * a + 1)
  have h4096 : Z = 4096 * (5 * kb - ka + 2) := by linarith only [hka, hkb]
  have h6561 : Z = 6561 * (5 * q3b - q3a) := by linarith only [hq3a, hq3b]
  have h5 : Z = 5 * (5 * q5b - q5a) := by linarith only [hq5a, hq5b]
  have h32805 : Z = 32805 * ((5 * q5b - q5a) - 1312 * (5 * q3b - q3a)) := by
    calc Z = (6561 - 1312 * 5) * Z := by ring
      _ = 6561 * Z - 1312 * 5 * Z := by ring
      _ = 6561 * (5 * (5 * q5b - q5a)) - 1312 * 5 * (6561 * (5 * q3b - q3a)) := by
          rw [← h5, ← h6561]
      _ = 32805 * ((5 * q5b - q5a) - 1312 * (5 * q3b - q3a)) := by ring
  set w := (5 * q5b - q5a) - 1312 * (5 * q3b - q3a)
  refine ⟨8866 * w - 1107 * (5 * kb - ka + 2), ?_⟩
  calc Z = (8866 * 4096 - 1107 * 32805) * Z := by ring
    _ = 8866 * 4096 * Z - 1107 * 32805 * Z := by ring
    _ = 8866 * 4096 * (32805 * w) - 1107 * 32805 * (4096 * (5 * kb - ka + 2)) := by
        rw [← h32805, ← h4096]
    _ = 134369280 * (8866 * w - 1107 * (5 * kb - ka + 2)) := by ring

private lemma P36Z_prod_scaled5 (u : ℤ) :
    5 ^ 36 * P36Z u =
      ∏ j ∈ Finset.Icc (1 : ℕ) 18, ((5 * u) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
  have hIcc : Finset.Icc (1 : ℕ) 18 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  dsimp only [P36Z]
  ring

private lemma P36Z_hom65_gt {v : ℤ} (hv : 2713617323 ≤ v) :
    25 * 5 ^ 36 * P36Z v <
      ∏ j ∈ Finset.Icc (1 : ℕ) 18, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
  set y := v - 2713617323
  have hy0 : 0 ≤ y := by omega
  have hprod : (∏ j ∈ Finset.Icc (1 : ℕ) 18, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 5 ^ 36 * P36Z v = 9950626917781364251005933431 * y ^ 36 + 972078968836857843291694360829271307668 * y ^ 35 + 46162380760294305524955112683690236733095214781620 * y ^ 34 + 1419693075823307427992699538163666147827776324016902409371280 * y ^ 33 + 31783155722152555961865520833430140391475962136228793460884690005474880 * y ^ 32 + 551982860462334401997053569454252892356407957412266567087884033169592679739182336 * y ^ 31 + 7738996302773359137487407567933965014364564086779951541845647443709284496788810474900457728 * y ^ 30 + 90002890413594600660802260449736407239899588554981670736185384240709889892817668783182138906161013760 * y ^ 29 + 885346084230703411472695845048901869152337213380000069921580138249503587867791971441637560947578264516697674240 * y ^ 28 + 7474414798724700971984722841956456537427078845191357553311319696460232695736470751886525611213515278573778047278391203840 * y ^ 27 + 54763293988188647973006441048990634590615510434231833329478837977550097170826652744076162970959639008155898024528002827180500670464 * y ^ 26 + 351252018545741112872907763986609338240899475631360450519251419557011490737709491017689228525372343175906401510704730045590717597064221745152 * y ^ 25 + 1985757421384250707846711193928915502663929025005537299840681960612549122124480891777748813258524824570748686917936066676874513900238679689847884595200 * y ^ 24 + 9948158285435286066807704538908059767160521584470351933249434781730104720763552604265166957152730852682931126585224391394727030634464229477565398470292335820800 * y ^ 23 + 44349741219426637192060878090309668781580307420560475067730768612819964113163382440785434346109689724928328524670947447889905618892637792274961751114597056185907539148800 * y ^ 22 + 176510731530618121829635083695356947544108537980928250569159127993223644241184338919383142477068211123322509241791157343508044422502420332108379847031634179950304607515417039339520 * y ^ 21 + 628664634644665017095038818887632377043909667794539536747683368865368007220892330406904599902634686813485851163479619036820507394446240698024639447336555997971385036379306591811871148277760 * y ^ 20 + 2007006168152034010217032910352835602032582004110461759541004912276710113470425884185778813898970698140898578066533036043957763165001906517489215918739494129225290011718014585278970609777561652428800 * y ^ 19 + 5748815966668833075290862249870780987936369154738017622016934754555373058017645489592792910800041881466688961598833801187963208963978450040866508507335121011527561092172414495527659176620667008632053412659200 * y ^ 18 + 14779029404739349625642024812618347499805826544295101273840524503127899114096098112838901234354853260557311534225876675420631130934729859503945950326190375123010873389260742793277975632700241124571183825066178196275200 * y ^ 17 + 34088935678353015086095510892253960643660318893528655978606108665970244596615949903850842205910960432252654319489078677149766597106207790728862941230917588787821391074888815830299647374552918614067613857639655411953941827420160 * y ^ 16 + 70479486765265901508320709775064594519007455840512684644361892933226819006884124113801713930633542423552914943639187086132308092980764327382574599732881276328528844874497194138682292978659022032313523334841289450199865025579368086241280 * y ^ 15 + 130400697410710077571289684989598300535509872357848864324262589137217918350618669043534794342293376184614601310878420591072947938651812480274654406583774339992168586622321369350680731242774349694962148952527742224693938375602296217314182581452800 * y ^ 14 + 215391577389120758542077413345595344537234906256546727914242184561967802836842099814152900672756702534595066213933784238678245351587469377343268791891029296126814962125611562029279410055332785517692201548271579929003025735524535939509000417572776981299200 * y ^ 13 + 316598920967015476147692259039094490789429170269266011636750312568950669080298309047694225701742107273166078673943516136476642567872323530200520646965927297834322061561180117590919085622510469431916961235400509062056801818619543407359971312399531445820868680499200 * y ^ 12 + 412381591862016520361762728525028157346116897505292805290745750707429535642389855839094751110695095936848766408921512663097688358290348005633658690502445955740689694090122404229596259663007290865305053619054319105621912710704014836071897416726981746634666734063967647367168 * y ^ 11 + 473442467115150848340373199938053274235785943033182392913158732380323658771175854190474542790886506503976784837362123443633288809319876668011236302488944051715346853833133155861460757297116702153780964458721327417663060942149461864632725447882680617250663031786989802373468423266304 * y ^ 10 + 475830251928715236884399930931703495618125118553475465350779747331287019411730932626938190349550634448810430615185961837795082763976037588418630589981369971814534937917617471552024342508288437241799743662486633885584012816722459663377563481803809471941436203588427019924766748043050742824960 * y ^ 9 + 415035390356105074729195483810779964350823234339027636045977923168530902480431907608801571844055616203593335617539760430068177199993160821046992348049757218738473159249917123974509021179272700021506561430010102185282140856649002603916381906990235985472057015530576206772712548033664505534736619402240 * y ^ 8 + 310688889635418988553049274784383282442405704103229492226063830425541447378553305995634620593479131419454913996922888181691326576191525370145224384106282235650351233275462763814228028228080228837540850703030296096531035469983667418086830793145456497272345803832343671835754980210783287726700810765010538455040 * y ^ 7 + 196721175694938555201460647047152515559897233982999425559561017400795862332022032786543588549569470793582624180668321674643583628278851638284149192207615614889160468833888667470003503274076849642079836713039929992447029731479432647993691106661821843194468885653480999606759045505869292269927670761910818340877436802048 * y ^ 6 + 103321159387105511320252013143871999573129285784202033830850965468919852223690701610145699456824054060598110048489950264643167196215848954201627028410384173239731855161394534958951888349108329883836059835689116611120936762059921912761146367682479494411553394469851892754915020081233555101214260249333516146908874124305709819904 * y ^ 5 + 43808451241452120062617048656883546945438902839742640162029936363455428019298131064077624602716327441658618486461739342293581803617151408617997232688110360983184364559155052425405852922907515998082853274016085355980364519531067821472377501563211624567826257482111822218317520794605381719306689532225445269772292042929144174750313371280 * y ^ 4 + 14409620870618827190731815781297722288210289027719152742694660549362270104167184416653653968150145249660330066043100962666854291470857830240389871641217820307432382958606300382543628431055690531110843461150476759219197930752853576590712202774444142059008919494797628323090574090350596360579018555411007859964183401139440102504338859872031254720 * y ^ 3 + 3450193836385904975118669038841592001403291821861884548106853786176565963005288890054347469907267661096305902601217750288808531624701848844694404415974463664419102528697451173083091799102493420537585824425502235761328059819353813045937418667846280524467536861989741957455923352079272838071209317158959267456417511957277788933640928436601806489312470520 * y ^ 2 + 535000329264263947955582539087193931573459214333229537233821043371536680389619288701249416889203063190764439910104625490996459247475683164163854834074573495182748530198306472478552477272656777800052951165698810643973039150033319860826973276212712170506944180035801986178207328546479882735186793168560540289973399621031705483459968303895157621108089292770780112 * y + 40327393369505845440744981940703044074933618894011506068918956621736956633431904184276735292120232791204456774644934966689364105598757577979720602931036009647070794263678244480215053322253247596925335388353329775033994704772515033145277040289419713763376087278464293693793822012720015087316855288224931655900202620042495887119169642514551620199429568263452202897790241 := by
    have hIcc : Finset.Icc (1 : ℕ) 18 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18} := by decide
    rw [hIcc]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have hv_eq : v = 2713617323 + y := by omega
    rw [hv_eq]
    dsimp only [P36Z]
    ring
  have hpos : 0 < (∏ j ∈ Finset.Icc (1 : ℕ) 18, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 5 ^ 36 * P36Z v := by
    rw [hprod]
    positivity
  omega

private lemma negR36_s5_upper65 {v : ℤ} (hv : 2713617323 ≤ v) :
    negR36_s5 (6 * v - 185) < 25 * 5 ^ 16 * (-R36Z v) := by
  set y := v - 2713617323
  have hy0 : 0 ≤ y := by omega
  have hdiff : 25 * 5 ^ 16 * (-R36Z v) - negR36_s5 (6 * v - 185) =
      409630241034390790917890791578063396864 * y ^ 16 + 17785275489529412623783352362374645448357988401152 * y ^ 15 + 361968237470357392036465541103799801247331258503705019678720 * y ^ 14 + 4583801971351584365105674333283729304667124038351847046884492212961280 * y ^ 13 + 40425724412648928741258626817833436107575959340981913059284881353458965942599680 * y ^ 12 + 263279870546371514022856634107889282699595078765589949815296977776594284368270931796033536 * y ^ 11 + 1309808165438357190537343194200993743143652471966790157702660378199812867331240817126473581280493568 * y ^ 10 + 5077597325057679770101667515405790136810391553108817145972245827606236766889791710240655423745174025359851520 * y ^ 9 + 15500988068056853903238241556800711530176430897977111679825918782910625844467201017979622569945657037032624153413550080 * y ^ 8 + 37389999773418115358455759874858938676735252966086775927726464664104527709648700518072572451123270769680126836897637305239470080 * y ^ 7 + 71023505764479427279357011252195695673263447530198989068920119612903844464332431403109525012603407163625502794725571319406564985314213888 * y ^ 6 + 105125790317826393235578087256870258883586355933650408046639592281057483304008890383262680640001503270518701260169416546758909487801594985687547904 * y ^ 5 + 118862985708549732693217856150946198380940530029007592367739027223928755982041128606675367526687283793813407121671674203527198811496053791032139849516974080 * y ^ 4 + 99245740640683680532650461346903982546980697128007250686417106947781217923038028730715188776752420416620813478259332711415480383884930059606259152467529528608030720 * y ^ 3 + 57710348793540928726163384469374601165318404043351573942475471104272777733636366743705029355043548274165322304676926440223672923951199699170507919601369073709035752385413120 * y ^ 2 + 20880506960336640290077376633916820205587181072253151506571831499170370122199582109343309438520661374159701951138300895520293333484962945272793023063171634528574017049590659094151168 * y + 3541356587536973509202627723606605297135622448391878397443258023628241477674750763830508901134175275651706096225117999204426154101075006907320401753179853515442405438418005899936092166856704 := by
    have hv_eq : v = 2713617323 + y := by omega
    rw [hv_eq]
    dsimp only [R36Z, negR36_s5]
    ring
  have hpos : 0 < 25 * 5 ^ 16 * (-R36Z v) - negR36_s5 (6 * v - 185) := by
    rw [hdiff]
    positivity
  omega

private lemma thresh_36_pos {v : ℤ} (hv : 2713617323 ≤ v) :
    0 < 134369280 * (10 * Q36Z v - 134369280) + 24 * R36Z v := by
  set y := v - 2713617323
  have hy0 : 0 ≤ y := by omega
  have heq : 134369280 * (10 * Q36Z v - 134369280) + 24 * R36Z v =
      1343692800 * y ^ 18 + 65632825059666739200 * y ^ 17 + 1503975577676596588010450681856 * y ^ 16 + 21480074636912398321148939817344999620608 * y ^ 15 + 214210982185147795091147389975247163529782587228160 * y ^ 14 + 1583314064450141617331051466143854868188759076849329532436480 * y ^ 13 + 8983608625839470100719871708616823183198598433914997091947691923734528 * y ^ 12 + 39973987961222515861502964848422789989668710587827173764422721308260653344489472 * y ^ 11 + 141242325792754244000920677797609983246705406170415573213478895317491824495220038196527104 * y ^ 10 + 398608726929789640946631519222613051068254070227173240364348982917466039760661876730361263363194880 * y ^ 9 + 898619438736593036357523748752987099924923267081386867538544191864311418297611216731068434005269916964356096 * y ^ 8 + 1609251912869633269734106854937790763844745055607599638334896219988902306378515524289711987001926421642332273505206272 * y ^ 7 + 2261427182055709705164136204286161487274906697522429903571256526601369084525430480246730281266267826812937923108316881860165632 * y ^ 6 + 2441637126469135712183254229132213346367966385496488657306420500691505442076871649288632164787558251977431855667605790031996389152522240 * y ^ 5 + 1956149837971859543698796258434036108241297970995284593552723531449108763131346538094792191011873873211465079844211023607380508662498507431608320 * y ^ 4 + 1095895141362317164552388632011026302702033783546302968988003726084605745932869876964485226631306024019315296396945147397953813002435805527002391299227648 * y ^ 3 + 383346568250166459572527828299659145313141289536187747332181091862587917654887087025575180597484298222953741045003534968733982120901667030428389623794880011567104 * y ^ 2 + 63045811720545345153882327015169825878790525674638311664506330229736738032917571991410189011802739974875243981666599020693651379963991948435582550830086770463380550451200 * y + 95593666658988543661684303052469104785222552709129041488756888201307633862784069548110741300210874180506521382549995496802223429161262595132322999524832759349973195161600 := by
    have hv_eq : v = 2713617323 + y := by omega
    rw [hv_eq]
    dsimp only [Q36Z, R36Z]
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
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hfs (le_trans hfa hga)

private lemma finset_prod_le_prod_nat {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℕ}
    (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))

private lemma asymp36_excl {m n : ℕ} (hmn : n < m) (hv_ge : (2713617323 : ℤ) ≤ ((2 * n + 37 : ℕ) : ℤ))
    (hmid : P36 (2 * m + 37) = 25 * P36 (2 * n + 37)) : False := by
  set u : ℤ := ((2 * m + 37 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 37 : ℕ) : ℤ)
  have hv37 : 37 ≤ v := by omega
  have hvu : v < u := by omega
  have hPeq : P36Z u = 25 * P36Z v := by
    have hzm : (P36 (2 * m + 37) : ℤ) = P36Z u := P36_cast (by omega)
    have hzn : (P36 (2 * n + 37) : ℤ) = P36Z v := P36_cast (by omega)
    have hmidz : (P36 (2 * m + 37) : ℤ) = 25 * (P36 (2 * n + 37) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  have hu65 : 5 * u < 6 * v := by
    by_contra hge
    have h65 : 6 * v ≤ 5 * u := by omega
    have hprod_le : (∏ j ∈ Finset.Icc (1 : ℕ) 18, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) ≤
        ∏ j ∈ Finset.Icc (1 : ℕ) 18, ((5 * u) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
      refine finset_prod_le_prod_int ?_ ?_
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have h2j : 2 * (j : ℤ) - 1 ≤ 35 := by omega
        have h1 : 0 ≤ 2 * (j : ℤ) - 1 := by omega
        have hsq : (2 * (j : ℤ) - 1) ^ 2 ≤ 1225 := by nlinarith
        nlinarith
      · intro j _
        have hsq : (6 * v) ^ 2 ≤ (5 * u) ^ 2 := by nlinarith
        omega
    have hgt := P36Z_hom65_gt hv_ge
    rw [← P36Z_prod_scaled5 u] at hprod_le
    linarith only [hPeq, hgt, hprod_le]
  have hR_bound : 25 * R36Z v < R36Z u := by
    have hs5_lt : negR36_s5 (5 * u - 185) < negR36_s5 (6 * v - 185) :=
      negR36_s5_strictMono (by omega) (by omega)
    have hup65 := negR36_s5_upper65 hv_ge
    rw [← negR36_s5_eval u] at hs5_lt
    linarith only [hs5_lt, hup65]
  have hQu_lt_5Qv : Q36Z u < 5 * Q36Z v := by
    have hsq_eq : Q36Z u ^ 2 + R36Z u = 25 * Q36Z v ^ 2 + 25 * R36Z v := by
      linarith only [P36Z_eq u, P36Z_eq v, hPeq]
    have hsq_lt : Q36Z u ^ 2 < (5 * Q36Z v) ^ 2 := by linarith only [hsq_eq, hR_bound]
    have hQv_pos := Q36Z_pos hv37
    nlinarith only [hsq_lt, hQv_pos]
  obtain ⟨d, hd⟩ := Q36Z_diff_134369280_dvd ((m : ℤ) + 18) ((n : ℤ) + 18)
  have hu_eq : 2 * ((m : ℤ) + 18) + 1 = u := by dsimp [u]; ring
  have hv_eq : 2 * ((n : ℤ) + 18) + 1 = v := by dsimp [v]; ring
  rw [hu_eq, hv_eq] at hd
  have hd_pos : 1 ≤ d := by nlinarith only [hd, hQu_lt_5Qv]
  have hQu_le : Q36Z u ≤ 5 * Q36Z v - 134369280 := by nlinarith only [hd, hd_pos]
  have hQu_nonneg : 0 ≤ Q36Z u := le_of_lt (Q36Z_pos (by omega))
  have hsq_le : Q36Z u ^ 2 ≤ (5 * Q36Z v - 134369280) ^ 2 := by nlinarith only [hQu_le, hQu_nonneg]
  have hRu_lt : R36Z u < R36Z v := R36Z_lt_of_lt hv37 hvu
  have hsq_eq : Q36Z u ^ 2 + R36Z u = 25 * Q36Z v ^ 2 + 25 * R36Z v := by
    linarith only [P36Z_eq u, P36Z_eq v, hPeq]
  have hneg_t : 134369280 * (10 * Q36Z v - 134369280) + 24 * R36Z v < 0 := by
    linarith only [hsq_le, hRu_lt, hsq_eq]
  exact absurd (thresh_36_pos hv_ge) (not_lt.mpr (le_of_lt hneg_t))

/-! ## 4. Main Theorems -/

/-- No integers `m ≥ n + 36` satisfy `∏_{i=1}^{36} (m + i) = 25 * ∏_{i=1}^{36} (n + i)`. -/
theorem no_sol_twenty_five_thirty_six_Icc :
    ¬ ∃ (m n : ℕ), m ≥ n + 36 ∧
      (∏ i ∈ Finset.Icc 1 36, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 36, (n + i)) := by
  rintro ⟨m, n, hmn, heq⟩
  have hmid : P36 (2 * m + 37) = 25 * P36 (2 * n + 37) := by
    have hm := prod36_midpoint m
    have hn := prod36_midpoint n
    have hmul : 2 ^ 36 * (∏ i ∈ Finset.Icc 1 36, (m + i)) =
        25 * (2 ^ 36 * (∏ i ∈ Finset.Icc 1 36, (n + i))) := by
      calc 2 ^ 36 * (∏ i ∈ Finset.Icc 1 36, (m + i))
          = 2 ^ 36 * (25 * (∏ i ∈ Finset.Icc 1 36, (n + i))) := by rw [heq]
        _ = 25 * (2 ^ 36 * (∏ i ∈ Finset.Icc 1 36, (n + i))) := by ring
    linarith only [hm, hn, hmul]
  by_cases hn_base : n < 420
  · exact base36_excl n hn_base m hmid
  · by_cases hv_cut : ((2 * n + 37 : ℕ) : ℤ) < 2713617323
    · exact checkChain_sound cf_chain36_ok (by omega) (by omega) hv_cut (by omega) hmid
    · exact asymp36_excl (by omega) (by omega) hmid

/-- Official `Finset.range 36` formulation matching Erdős #686 (`N = 25`, `k = 36`). -/
theorem no_sol_twenty_five_thirty_six :
    ¬ ∃ (m n : ℕ), m ≥ n + 36 ∧
      (∏ i ∈ Finset.range 36, (m + i + 1)) = 25 * (∏ i ∈ Finset.range 36, (n + i + 1)) := by
  rintro ⟨m, n, hmn, heq⟩
  rw [prod36_range_eq_Icc m, prod36_range_eq_Icc n] at heq
  exact no_sol_twenty_five_thirty_six_Icc ⟨m, n, hmn, heq⟩

private lemma prod36_pos (n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 36, (n + i) := by
  apply Nat.pos_of_ne_zero
  intro h0
  obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.mp h0
  rw [Finset.mem_Icc] at hi
  omega

/-- Full unrestricted length-36 exclusion (`m, n : ℕ`, no disjointness assumption needed). -/
theorem length_thirty_six (m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 36, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 36, (n + i)) := by
  intro heq
  by_cases hmn : m ≥ n + 36
  · exact no_sol_twenty_five_thirty_six_Icc ⟨m, n, hmn, heq⟩
  · by_cases hn_base : n < 420
    · have hmid : P36 (2 * m + 37) = 25 * P36 (2 * n + 37) := by
        have hm := prod36_midpoint m
        have hn := prod36_midpoint n
        have hmul : 2 ^ 36 * (∏ i ∈ Finset.Icc 1 36, (m + i)) =
            25 * (2 ^ 36 * (∏ i ∈ Finset.Icc 1 36, (n + i))) := by
          calc 2 ^ 36 * (∏ i ∈ Finset.Icc 1 36, (m + i))
              = 2 ^ 36 * (25 * (∏ i ∈ Finset.Icc 1 36, (n + i))) := by rw [heq]
            _ = 25 * (2 ^ 36 * (∏ i ∈ Finset.Icc 1 36, (n + i))) := by ring
        linarith only [hm, hn, hmul]
      exact base36_excl n hn_base m hmid
    · have h_pt : ∀ i ∈ Finset.Icc 1 36, 12 * (m + i) ≤ 13 * (n + i) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        omega
      have hprod : ∏ i ∈ Finset.Icc 1 36, (12 * (m + i)) ≤
          ∏ i ∈ Finset.Icc 1 36, (13 * (n + i)) := finset_prod_le_prod_nat h_pt
      have hcard : (Finset.Icc 1 36).card = 36 := by simp [Nat.card_Icc]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard,
          Finset.prod_mul_distrib, Finset.prod_const, hcard, heq] at hprod
      have hP : 0 < ∏ i ∈ Finset.Icc 1 36, (n + i) := prod36_pos n
      have hpow : 13 ^ 36 < 12 ^ 36 * 25 := by norm_num
      nlinarith

/-- Direct interface to the `k = 36` case of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem no_ratio_twenty_five_thirty_six (m n : ℕ) :
    (25 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 36, (m + i)) / (∏ i ∈ Finset.Icc 1 36, (n + i)) := by
  intro h
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 36, (n + i) := prod36_pos n
  have hd : ((∏ i ∈ Finset.Icc 1 36, (n + i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hz := (eq_div_iff hd).mp h
  have hn : 25 * (∏ i ∈ Finset.Icc 1 36, (n + i)) = ∏ i ∈ Finset.Icc 1 36, (m + i) := by
    exact_mod_cast hz
  exact length_thirty_six m n hn.symm

/-- Bridge theorem discharging the `k = 36` branch of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem erdos_686_variants_twenty_five_k36_bridge :
    ¬ ∃ (n : ℕ), ∃ m ≥ n + 36,
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 36, (m + i)) / (∏ i ∈ Finset.Icc 1 36, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  exact no_ratio_twenty_five_thirty_six m n h

end Contribution.Erdos686ThirtySixTwentyFive
