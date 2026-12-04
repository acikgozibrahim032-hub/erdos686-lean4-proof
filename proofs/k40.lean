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
# Unconditional Exclusion of k = 40 for Erdős Problem #686 (N = 25)

Proves via exact unscaled polynomial square-completion (`P_40(x) = Q_40(x)^2 + R_40(x)`,
`S = 1`), modular congruence (`167772160000 ∣ 5 * Q_40(2*b + 1) - Q_40(2*a + 1)` from
`Q_40(2*a + 1) ≡ 2^27 [MOD 2^28]` and `625 ∣ Q_40(x)`), Level-1 Taylor-shift positivity above
`v_0 = 6032624295`, an exact 20th-power sandwich (`(x^2 - 534)^20 < P_40(x) < (x^2 - 533)^20`) feeding
a 13-window continued-fraction lattice elimination across `11110 ≤ v < 6032624295` (`decide +kernel`),
and finite bracket verification over `0 ≤ n < 5535` (`decide +kernel`), that no integers `m, n : ℕ`
satisfy `∏ i ∈ Finset.Icc 1 40, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 40, (n + i)` (nor `Finset.range 40`,
nor rational quotient `25`).
-/

namespace Contribution.Erdos686FortyTwentyFive

def P40 (x : ℕ) : ℕ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) *
    (x2 - 529) * (x2 - 625) * (x2 - 729) * (x2 - 841) * (x2 - 961) *
    (x2 - 1089) * (x2 - 1225) * (x2 - 1369) * (x2 - 1521)

def P40Z (x : ℤ) : ℤ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) *
    (x2 - 529) * (x2 - 625) * (x2 - 729) * (x2 - 841) * (x2 - 961) *
    (x2 - 1089) * (x2 - 1225) * (x2 - 1369) * (x2 - 1521)

def Q40Z (x : ℤ) : ℤ :=
  x ^ 20 - 5330 * x ^ 18 + 11649781 * x ^ 16 - 13562142360 * x ^ 14 + 9147020935026 * x ^ 12 - 3646458304127340 * x ^ 10 + 841071393746636226 * x ^ 8 - 105700395910814416920 * x ^ 6 + 5912866981890005803341 * x ^ 4 - 721456870551951477708050 * x ^ 2 - 862573162689371926069184375

def R40Z (x : ℤ) : ℤ :=
  -2544024044437228182568960000000 * x ^ 18 + 9813844645757719909089935360000000 * x ^ 16 - 15183221259804670635173478400000000000 * x ^ 14 + 12134785098482426400629999932538880000000 * x ^ 12 - 5390601216688107391420014738511233024000000 * x ^ 10 + 1332871100244333243860214135101136568320000000 * x ^ 8 - 175636754495969429253351937639599185068032000000 * x ^ 6 + 9704440036560913031185647254195675164835840000000 * x ^ 4 - 1244743588293928302022235553736818005569961984000000 * x ^ 2 - 744032358700085588489571254435039974260736000000000000

def negR40_s6 (t : ℤ) : ℤ :=
  2544024044437228182568960000000 * t ^ 18 + 11264938468768046392415354880000000 * t ^ 17 + 23201687930946707089813269381120000000 * t ^ 16 + 29513559544785222448342737774182400000000 * t ^ 15 + 25963123750038498337219429523678822400000000 * t ^ 14 + 16759480068180531171857741354544849223680000000 * t ^ 13 + 8219546260902245664721861981060642646261760000000 * t ^ 12 + 3128577796245646871785548755308358883134668800000000 * t ^ 11 + 935868626741282488258736596872863658639102050304000000 * t ^ 10 + 221394438649004974183304229395578366150485831843840000000 * t ^ 9 + 41462548649662194623793457375004195556929202856919040000000 * t ^ 8 + 6123651780819341319357860486740047143188494203800780800000000 * t ^ 7 + 706768164999517137173771381217197086600202137422079721472000000 * t ^ 6 + 62765564180532914567028498644163542485438171010209928970240000000 * t ^ 5 + 4185825007071965468419678137158013523315882472089830744391680000000 * t ^ 4 + 201805502326868474772812934006251004866502699295332518540083200000000 * t ^ 3 + 6606342731912739224715928607245858439926977217065230682411761664000000 * t ^ 2 + 130688796732846249215525027179220520865141317072762364720903618560000000 * t + 1173254191978663564259704548579055411244120308989544230798596505600000000

def D2 : ℤ := 10000000000000000000000000
def M2_lo : ℤ := 11746189430880190059144636
def M2_hi : ℤ := 11746189430880190059144637
def D1 : ℤ := 10000000000000000000000000
def A_lo : ℤ := 10837983867343681398392334
def A_hi : ℤ := 10837983867343681398392336

private lemma mul_lt_mul_nat {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hd : 0 < d) :
    a * c < b * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt hcd))
    (Nat.mul_lt_mul_of_pos_right hab hd)

private lemma P40_strictMono {a b : ℕ} (ha : 39 ≤ a) (hab : a < b) : P40 a < P40 b := by
  have hb : 39 ≤ b := by omega
  have hab2 : a * a < b * b := mul_lt_mul_nat hab hab (by omega)
  have ha2 : 1521 ≤ a * a := Nat.mul_le_mul ha ha
  dsimp only [P40]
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
  exact mul_lt_mul_nat p18 (by omega : a * a - 1521 < b * b - 1521) (by omega)

private lemma P40_mono {a b : ℕ} (ha : 39 ≤ a) (hab : a ≤ b) : P40 a ≤ P40 b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P40_strictMono ha hlt)

private lemma P40_cast {x : ℕ} (hx : 39 ≤ x) : (P40 x : ℤ) = P40Z (x : ℤ) := by
  have h1521 : 1521 ≤ x * x := Nat.mul_le_mul hx hx
  dsimp only [P40, P40Z]
  zify [show 1 ≤ x * x by omega, show 9 ≤ x * x by omega, show 25 ≤ x * x by omega,
    show 49 ≤ x * x by omega, show 81 ≤ x * x by omega, show 121 ≤ x * x by omega,
    show 169 ≤ x * x by omega, show 225 ≤ x * x by omega, show 289 ≤ x * x by omega,
    show 361 ≤ x * x by omega, show 441 ≤ x * x by omega, show 529 ≤ x * x by omega,
    show 625 ≤ x * x by omega, show 729 ≤ x * x by omega, show 841 ≤ x * x by omega,
    show 961 ≤ x * x by omega, show 1089 ≤ x * x by omega, show 1225 ≤ x * x by omega,
    show 1369 ≤ x * x by omega, h1521]

private lemma prod40_midpoint (m : ℕ) :
    2 ^ 40 * (∏ i ∈ Finset.Icc 1 40, (m + i)) = P40 (2 * m + 41) := by
  have hIcc : Finset.Icc 1 40 =
      {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
        21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40} := by
    decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  zify
  rw [P40_cast (by omega)]
  dsimp only [P40Z]
  push_cast
  ring

private lemma prod40_range_eq_Icc (m : ℕ) :
    (∏ i ∈ Finset.range 40, (m + i + 1)) = ∏ i ∈ Finset.Icc 1 40, (m + i) := by
  have hIcc : Finset.Icc 1 40 = (Finset.range 40).image (· + 1) := by decide
  rw [hIcc, Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-! ## 1. Finite Bracket Verification for 0 ≤ n < 5535 -/

def advanceBracket40 (rhs u : ℕ) : ℕ → ℕ
  | 0 => u
  | fuel + 1 => if P40 u < rhs then advanceBracket40 rhs (u + 2) fuel else u

def findBracket40 (v : ℕ) : ℕ :=
  let rhs := 25 * P40 v
  let u0 := if v < 140 then 43 else 2 * ((v * 10837983860) / 20000000000) + 1
  advanceBracket40 rhs u0 60

def check40_v (v : ℕ) : Bool :=
  let rhs := 25 * P40 v
  let u := findBracket40 v
  decide (u ≥ 41 ∧ u % 2 = 1 ∧ P40 (u - 2) < rhs ∧ rhs < P40 u)

def stepBase40 (n : ℕ) : Bool := check40_v (2 * n + 41)

def checkBlock (stepFn : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepFn (start + k) && checkBlock stepFn start k

def checkGrid (stepFn : ℕ → Bool) (start blockSize : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 => checkBlock stepFn (start + b * blockSize) blockSize && checkGrid stepFn start blockSize b

theorem base40_main_ok : checkGrid stepBase40 0 1000 5 = true := by decide +kernel
theorem base40_tail_ok : checkBlock stepBase40 5000 535 = true := by decide +kernel

private lemma check40_v_sound {v : ℕ} (hc : check40_v v = true) :
    ∀ m : ℕ, P40 (2 * m + 41) ≠ 25 * P40 v := by
  simp only [check40_v, decide_eq_true_eq] at hc
  rcases hc with ⟨hu41, hu_odd, hlo, hhi⟩
  intro m heq
  set u := findBracket40 v
  set x := 2 * m + 41
  by_cases hxu : x < u
  · have hle : x ≤ u - 2 := by omega
    have hpm : P40 x ≤ P40 (u - 2) := P40_mono (by omega) hle
    omega
  · have hge : u ≤ x := by omega
    have hpm : P40 u ≤ P40 x := P40_mono (by omega) hge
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

private lemma checkGrid_sound {f : ℕ → Bool} {start bs b : ℕ} (h : checkGrid f start bs b = true) :
    ∀ j < b * bs, f (start + j) = true := by
  induction b with
  | zero => intro j hj; simp at hj
  | succ b ih =>
    simp only [checkGrid, Bool.and_eq_true] at h
    intro j hj
    by_cases hlt : j < b * bs
    · exact ih h.2 j hlt
    · have hj_ge : b * bs ≤ j := Nat.le_of_not_lt hlt
      have hsub : j - b * bs < bs := by
        have : (b + 1) * bs = b * bs + bs := by ring
        omega
      have hstep := checkBlock_sound h.1 (j - b * bs) hsub
      have heq : start + b * bs + (j - b * bs) = start + j := by omega
      rwa [heq] at hstep

private lemma base40_excl : ∀ n < 5535, ∀ m : ℕ, P40 (2 * m + 41) ≠ 25 * P40 (2 * n + 41) := by
  intro n hn m
  by_cases h5000 : n < 5000
  · have hstep := checkGrid_sound base40_main_ok n (by omega)
    simpa [stepBase40] using check40_v_sound hstep m
  · have hstep := checkBlock_sound base40_tail_ok (n - 5000) (by omega)
    have heq : 5000 + (n - 5000) = n := by omega
    rw [heq] at hstep
    simpa [stepBase40] using check40_v_sound hstep m

/-! ## 2. Exact 20th-Power Sandwich & Continued-Fraction Lattice Exclusion (11110 ≤ v < 6032624295) -/

def checkPair40 (v u : ℤ) : Bool :=
  if v < 11110 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1 then true
  else if ¬ (M2_lo * (v * v - 534) < D2 * (u * u - 533) ∧
             D2 * (u * u - 534) < M2_hi * (v * v - 533)) then true
  else decide (P40 u.toNat ≠ 25 * P40 v.toNat)

def checkRangeA (pk qk pk1 qk1 B A_lo_w : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let A := A_lo_w + (k : ℤ)
    checkPair40 (A * qk + B * qk1) (A * pk + B * pk1) && checkRangeA pk qk pk1 qk1 B A_lo_w k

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

def cfWindows40 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (12041, 11110, 12235, 11289, 1),
  (12235, 11289, 85451, 78844, -1),
  (85451, 78844, 268588, 247821, 1),
  (268588, 247821, 891215, 822307, -1),
  (891215, 822307, 2051018, 1892435, 1),
  (2051018, 1892435, 2942233, 2714742, -1),
  (2942233, 2714742, 31473348, 29039855, 1),
  (31473348, 29039855, 34415581, 31754597, -1),
  (34415581, 31754597, 169135672, 156058243, 1),
  (169135672, 156058243, 2740586333, 2528686485, -1),
  (2740586333, 2528686485, 2909722005, 2684744728, 1),
  (2909722005, 2684744728, 5650308338, 5213431213, -1),
  (5650308338, 5213431213, 14210338681, 13111607154, 1)
]

theorem cf_chain40_ok : checkChain 11110 cfWindows40 6032624295 = true := by
  decide +kernel

private lemma P40Z_lt_pow20 {x : ℤ} (hx : 41 ≤ x) : P40Z x < (x ^ 2 - 533) ^ 20 := by
  set y := x - 41
  have hy0 : 0 ≤ y := by omega
  have heq : (x ^ 2 - 533) ^ 20 - P40Z x =
      2268448 * y ^ 36 + 3348229248 * y ^ 35 + 2381047277440 * y ^ 34 + 1086591802949120 * y ^ 33 + 357585331383817472 * y ^ 32 + 90412380047660236800 * y ^ 31 + 18272740150789205426176 * y ^ 30 + 3032323545651681616691200 * y ^ 29 + 421211211718076368498589696 * y ^ 28 + 49680088739965403546584678400 * y ^ 27 + 5029733944704648945217869250560 * y ^ 26 + 440795111983356876320248412504064 * y ^ 25 + 33658759501857711780575962359398400 * y ^ 24 + 2250808561636839691652727319355719680 * y ^ 23 + 132330167877845023187489778792938864640 * y ^ 22 + 6860192759222331426291679941459097681920 * y ^ 21 + 314256742658009771499315203347629295534080 * y ^ 20 + 12737817391239220475076425620317364499251200 * y ^ 19 + 457154991859847280057474178749584764074721280 * y ^ 18 + 14528000536984563983837906935671410134886645760 * y ^ 17 + 408566985645469889610383452587189059400784412672 * y ^ 16 + 10155413042295654916713248221956214956835641229312 * y ^ 15 + 222677782256290904650252898200648211148983762944000 * y ^ 14 + 4295854240385538974347092450597461944724750629601280 * y ^ 13 + 72661506406662303905130469998199317675506415926509568 * y ^ 12 + 1072785376114276439183643747109950648253387801320488960 * y ^ 11 + 13748201139198254373050928734410033152644477627687501824 * y ^ 10 + 151864125036883899021673335485229513765896970339006545920 * y ^ 9 + 1433176946998348158380185368658324344433112754383323398144 * y ^ 8 + 11425795365951500214273756185172940499123253912755660390400 * y ^ 7 + 75834304271390184115899318000414910520631272477933803929600 * y ^ 6 + 410934195628438747677485973500015259052992181491521034387456 * y ^ 5 + 1769589715822740415381621839318851910725619075299984036331520 * y ^ 4 + 5820530411688419791423141011579501245646410906408576457113600 * y ^ 3 + 13726967008493486739021936585994016813912694486753461802106880 * y ^ 2 + 20661662319340956802433971270580138093447182714329794011463680 * y + 14909466109288804436712087905938645429909275232407792256024576 := by
    have hx_eq : x = 41 + y := by omega
    rw [hx_eq]
    dsimp only [P40Z]
    ring
  have hpos : 0 < (x ^ 2 - 533) ^ 20 - P40Z x := by
    rw [heq]
    positivity
  omega

private lemma pow20_lt_P40Z {x : ℤ} (hx : 339 ≤ x) : (x ^ 2 - 534) ^ 20 < P40Z x := by
  set y := x - 339
  have hy0 : 0 ≤ y := by omega
  have heq : P40Z x - (x ^ 2 - 534) ^ 20 =
      20 * y ^ 38 + 257640 * y ^ 37 + 1613318082 * y ^ 36 + 6542872453368 * y ^ 35 + 19318360767633740 * y ^ 34 + 44257935873415393560 * y ^ 33 + 81879062409997444129603 * y ^ 32 + 125700420843618423135060000 * y ^ 31 + 163303681126003669755240308208 * y ^ 30 + 182186878874169416035925120119200 * y ^ 29 + 176517497765252701995332158234405464 * y ^ 28 + 149839850125092189067735460797737318240 * y ^ 27 + 112215329266697498371886184336437019509040 * y ^ 26 + 74551073732551096899697398473306482064986080 * y ^ 25 + 44128806269322746183824065146768677090059173550 * y ^ 24 + 23352387180902923469736687130790638671917136138480 * y ^ 23 + 11076465505332404212071260025471145269350689284071720 * y ^ 22 + 4717811454952441413643237890905580427268507328660874800 * y ^ 21 + 1806657800603425174025424468826318568797162625773081006828 * y ^ 20 + 622400035440714406353460040105991624890701573327773969521040 * y ^ 19 + 192898520203465681860490920943198192680155161188701195186918760 * y ^ 18 + 53753386930844419286256530830503288677913701978454152448470018640 * y ^ 17 + 13452063157665824405597627478926266886034124380943341895937389460878 * y ^ 16 + 3017763151101120128443545621923574422072539519299925296340715844857760 * y ^ 15 + 605329032447392606577411072832043251070617405045868233425310433075015600 * y ^ 14 + 108206245351727676240811960830806246323362577853037992290902620643480310560 * y ^ 13 + 17163232423746522762225032287231581778666355339679691945252380503481748507992 * y ^ 12 + 2402509284988638194702798616277861907184994349994638867675254629147107567674080 * y ^ 11 + 294757125370112008170251986813297368625381460983206843389814042751076289976474992 * y ^ 10 + 31420737292161427998234892250143270993433990882128051656985311311235346998807846240 * y ^ 9 + 2877969744840183810222824081580185662234616879386053741049958700565584545551120440531 * y ^ 8 + 223245767812219316949902700164812737110510033708359524254679297479365586555235891760200 * y ^ 7 + 14385076864601401532723259464021206645279656965424463490289173400303625222302249387847020 * y ^ 6 + 749640504086092519301106461161093368411212876084702778141632500820919753502027885334701224 * y ^ 5 + 30384396284892734444128500263295409044875617505876189535484330434520062993261750221637338610 * y ^ 4 + 900559920900076147572233730822443013383062858017615684187421727777067501522594493327727946680 * y ^ 3 + 17464946274508155098156351852477035018210362913558747907213278204547843608851880025183014646700 * y ^ 2 + 171025474331121720863957098003005717296621448868097155133119532816329782260043466285430133516120 * y + 171874415790750965332317085781481986186237273181802811752282902541532053410946777191828115937199 := by
    have hx_eq : x = 339 + y := by omega
    rw [hx_eq]
    dsimp only [P40Z]
    ring
  have hpos : 0 < P40Z x - (x ^ 2 - 534) ^ 20 := by
    rw [heq]
    positivity
  omega

private lemma quad_and_lin_bounds {u v : ℤ} (hv : 339 ≤ v) (hvu : v < u)
    (hPeq : P40Z u = 25 * P40Z v) :
    M2_lo * (v * v - 534) < D2 * (u * u - 533) ∧
    D2 * (u * u - 534) < M2_hi * (v * v - 533) ∧
    A_lo * v ^ 2 - 49 * D1 < D1 * u * v ∧
    D1 * u < A_hi * v := by
  have hu_sand : 339 ≤ u := by omega
  have hM2_lo_pow : M2_lo ^ 20 < 25 * D2 ^ 20 := by dsimp [M2_lo, D2]; norm_num
  have hM2_hi_pow : 25 * D2 ^ 20 < M2_hi ^ 20 := by dsimp [M2_hi, D2]; norm_num
  have hv_lo_pos : 0 < v ^ 2 - 534 := by nlinarith
  have hv_hi_pos : 0 < v ^ 2 - 533 := by nlinarith
  have hu_lo_pos : 0 < u ^ 2 - 534 := by nlinarith
  have hu_hi_pos : 0 < u ^ 2 - 533 := by nlinarith
  have hD2_pos : 0 < D2 := by dsimp [D2]; norm_num
  have hM2_lo_pos : 0 < M2_lo := by dsimp [M2_lo]; norm_num
  have hM2_hi_pos : 0 < M2_hi := by dsimp [M2_hi]; norm_num
  have hquad_lo : M2_lo * (v ^ 2 - 534) < D2 * (u ^ 2 - 533) := by
    have hpow : (M2_lo * (v ^ 2 - 534)) ^ 20 < (D2 * (u ^ 2 - 533)) ^ 20 := by
      rw [mul_pow, mul_pow]
      have h1 : (v ^ 2 - 534) ^ 20 < P40Z v := pow20_lt_P40Z hv
      have h2 : P40Z u < (u ^ 2 - 533) ^ 20 := P40Z_lt_pow20 (by omega)
      have h3 : 25 * (v ^ 2 - 534) ^ 20 < (u ^ 2 - 533) ^ 20 := by linarith only [h1, h2, hPeq]
      have hD2_20_pos : 0 < D2 ^ 20 := pow_pos hD2_pos 20
      have hv_20_pos : 0 < (v ^ 2 - 534) ^ 20 := pow_pos hv_lo_pos 20
      calc M2_lo ^ 20 * (v ^ 2 - 534) ^ 20
          < (25 * D2 ^ 20) * (v ^ 2 - 534) ^ 20 := mul_lt_mul_of_pos_right hM2_lo_pow hv_20_pos
        _ = D2 ^ 20 * (25 * (v ^ 2 - 534) ^ 20) := by ring
        _ < D2 ^ 20 * (u ^ 2 - 533) ^ 20 := mul_lt_mul_of_pos_left h3 hD2_20_pos
    exact lt_of_pow_lt_pow_left₀ 20 (by positivity) hpow
  have hquad_hi : D2 * (u ^ 2 - 534) < M2_hi * (v ^ 2 - 533) := by
    have hpow : (D2 * (u ^ 2 - 534)) ^ 20 < (M2_hi * (v ^ 2 - 533)) ^ 20 := by
      rw [mul_pow, mul_pow]
      have h1 : (u ^ 2 - 534) ^ 20 < P40Z u := pow20_lt_P40Z hu_sand
      have h2 : P40Z v < (v ^ 2 - 533) ^ 20 := P40Z_lt_pow20 (by omega)
      have h3 : (u ^ 2 - 534) ^ 20 < 25 * (v ^ 2 - 533) ^ 20 := by linarith only [h1, h2, hPeq]
      have hD2_20_pos : 0 < D2 ^ 20 := pow_pos hD2_pos 20
      have hv_20_pos : 0 < (v ^ 2 - 533) ^ 20 := pow_pos hv_hi_pos 20
      calc D2 ^ 20 * (u ^ 2 - 534) ^ 20
          < D2 ^ 20 * (25 * (v ^ 2 - 533) ^ 20) := mul_lt_mul_of_pos_left h3 hD2_20_pos
        _ = (25 * D2 ^ 20) * (v ^ 2 - 533) ^ 20 := by ring
        _ < M2_hi ^ 20 * (v ^ 2 - 533) ^ 20 := mul_lt_mul_of_pos_right hM2_hi_pow hv_20_pos
    exact lt_of_pow_lt_pow_left₀ 20 (by positivity) hpow
  have hlin_hi : D1 * u < A_hi * v := by
    have hc_ineq : 534 * D2 < 533 * M2_hi := by dsimp [D2, M2_hi]; norm_num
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
  have hlin_lo : A_lo * v ^ 2 - 49 * D1 < D1 * u * v := by
    have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
    have hA_lo_pos : 0 < A_lo := by dsimp [A_lo]; norm_num
    have hc4 : 0 < D1 ^ 2 * M2_lo - D2 * A_lo ^ 2 := by dsimp [D1, M2_lo, D2, A_lo]; norm_num
    have hc2 : 0 < (D1 ^ 2 * (533 * D2 - 534 * M2_lo) + 98 * D1 * D2 * A_lo) * 339 ^ 2 - 2401 * D1 ^ 2 * D2 := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hc2_pos : 0 < D1 ^ 2 * (533 * D2 - 534 * M2_lo) + 98 * D1 * D2 * A_lo := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hv_sq_ge : 339 ^ 2 ≤ v ^ 2 := by nlinarith only [hv]
    have hv_sq_pos : 0 < v ^ 2 := by positivity
    have hpoly_pos : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
        (D1 ^ 2 * (533 * D2 - 534 * M2_lo) + 98 * D1 * D2 * A_lo) * v ^ 2 - 2401 * D1 ^ 2 * D2 := by
      have h1 : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 := by positivity
      have h2 : (D1 ^ 2 * (533 * D2 - 534 * M2_lo) + 98 * D1 * D2 * A_lo) * 339 ^ 2 ≤
          (D1 ^ 2 * (533 * D2 - 534 * M2_lo) + 98 * D1 * D2 * A_lo) * v ^ 2 :=
        mul_le_mul_of_nonneg_left hv_sq_ge (le_of_lt hc2_pos)
      linarith only [h1, h2, hc2]
    have hsq_le : D2 * (A_lo * v ^ 2 - 49 * D1) ^ 2 <
        D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 534) + 533 * D2) := by
      have hid : D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 534) + 533 * D2) -
          D2 * (A_lo * v ^ 2 - 49 * D1) ^ 2 =
          (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
          (D1 ^ 2 * (533 * D2 - 534 * M2_lo) + 98 * D1 * D2 * A_lo) * v ^ 2 - 2401 * D1 ^ 2 * D2 := by
        ring
      linarith only [hid, hpoly_pos]
    have hmul_u2 : M2_lo * (v ^ 2 - 534) + 533 * D2 < D2 * u ^ 2 := by linarith only [hquad_lo]
    have hsq_lt : D2 * (A_lo * v ^ 2 - 49 * D1) ^ 2 < D2 * (D1 * u * v) ^ 2 := by
      calc D2 * (A_lo * v ^ 2 - 49 * D1) ^ 2
          < D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 534) + 533 * D2) := hsq_le
        _ < D1 ^ 2 * v ^ 2 * (D2 * u ^ 2) := mul_lt_mul_of_pos_left hmul_u2 (by positivity)
        _ = D2 * (D1 * u * v) ^ 2 := by ring
    have hsq' : (A_lo * v ^ 2 - 49 * D1) ^ 2 < (D1 * u * v) ^ 2 :=
      lt_of_mul_lt_mul_left hsq_lt (le_of_lt hD2_pos)
    have hrhs_pos : 0 < D1 * u * v := by positivity
    nlinarith only [hsq', hrhs_pos]
  refine ⟨?_, ?_, hlin_lo, hlin_hi⟩
  · simpa [sq] using hquad_lo
  · simpa [sq] using hquad_hi

private lemma checkRangeA_sound {pk qk pk1 qk1 B A_lo_w : ℤ} {k : ℕ}
    (h : checkRangeA pk qk pk1 qk1 B A_lo_w k = true) :
    ∀ t < k, checkPair40 ((A_lo_w + (t : ℤ)) * qk + B * qk1) ((A_lo_w + (t : ℤ)) * pk + B * pk1) = true := by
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
    (hv_ge_lo : (11110 : ℤ) ≤ ((2 * n + 41 : ℕ) : ℤ))
    (hv_lo : qk ≤ ((2 * n + 41 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 41 : ℕ) : ℤ) ≤ qk1)
    (hmn : n < m)
    (hmid : P40 (2 * m + 41) = 25 * P40 (2 * n + 41)) : False := by
  simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hqk_pos, hqk_lt, hdet_pm, hdet_eq, herr_lo, herr_hi⟩, hRB⟩
  set u : ℤ := ((2 * m + 41 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 41 : ℕ) : ℤ)
  have hPeq : P40Z u = 25 * P40Z v := by
    have hzm : (P40 (2 * m + 41) : ℤ) = P40Z u := P40_cast (by omega)
    have hzn : (P40 (2 * n + 41) : ℤ) = P40Z v := P40_cast (by omega)
    have hmidz : (P40 (2 * m + 41) : ℤ) = 25 * (P40 (2 * n + 41) : ℤ) := by exact_mod_cast hmid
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
  dsimp only [checkPair40] at hpair
  have hcond1 : ¬ (v < 11110 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1) := by omega
  have hcond2 : ¬ ¬ (M2_lo * (v * v - 534) < D2 * (u * u - 533) ∧
      D2 * (u * u - 534) < M2_hi * (v * v - 533)) := not_not.mpr ⟨hquad_lo, hquad_hi⟩
  simp only [hcond1, hcond2, ↓reduceIte, decide_eq_true_eq] at hpair
  have hu_toNat : u.toNat = 2 * m + 41 := by dsimp [u]; omega
  have hv_toNat : v.toNat = 2 * n + 41 := by dsimp [v]; omega
  rw [hu_toNat, hv_toNat] at hpair
  exact hpair hmid

private lemma checkChain_sound {lo hi : ℤ} {ws : List (ℤ × ℤ × ℤ × ℤ × ℤ)} {m n : ℕ}
    (hc : checkChain lo ws hi = true)
    (hv_ge_lo : (11110 : ℤ) ≤ ((2 * n + 41 : ℕ) : ℤ))
    (hv_lo : lo ≤ ((2 * n + 41 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 41 : ℕ) : ℤ) < hi)
    (hmn : n < m)
    (hmid : P40 (2 * m + 41) = 25 * P40 (2 * n + 41)) : False := by
  induction ws generalizing lo with
  | nil =>
    simp only [checkChain, decide_eq_true_eq] at hc
    omega
  | cons w rest ih =>
    rcases w with ⟨pk, qk, pk1, qk1, det⟩
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hle : ((2 * n + 41 : ℕ) : ℤ) ≤ qk1
    · exact checkWindow_sound hc.1.2 hv_ge_lo (le_trans hc.1.1 hv_lo) hle hmn hmid
    · exact ih hc.2 (by omega)

/-! ## 3. Exact Square Completion, Modular Divisibility, and Level-1 Asymptotic Bound -/

private lemma P40Z_eq (x : ℤ) : P40Z x = Q40Z x ^ 2 + R40Z x := by
  dsimp only [P40Z, Q40Z, R40Z]
  ring

private lemma Q40Z_shift41 (y : ℤ) :
    Q40Z (41 + y) = y ^ 20 + 820 * y ^ 19 + 314060 * y ^ 18 + 74636400 * y ^ 17 + 12331623136 * y ^ 16 + 1504120069760 * y ^ 15 + 140362875304320 * y ^ 14 + 10248342685273600 * y ^ 13 + 593704663603041536 * y ^ 12 + 27512226241072768000 * y ^ 11 + 1023385191496802401280 * y ^ 10 + 30541125063089469337600 * y ^ 9 + 728016795173923259990016 * y ^ 8 + 13742000343993021499965440 * y ^ 7 + 202606164213788027950858240 * y ^ 6 + 2286094928196896789849702400 * y ^ 5 + 19157263224403861321533095936 * y ^ 4 + 113930851403527998902087188480 * y ^ 3 + 446861312055144747415214489600 * y ^ 2 + 1010703173697378513552670720000 * y + 953236944195898511395389440000 := by
  dsimp only [Q40Z]
  ring

private lemma negR40Z_shift41 (y : ℤ) :
    -R40Z (41 + y) = 2544024044437228182568960000000 * y ^ 18 + 1877489744794674398735892480000000 * y ^ 17 + 644491331415186308050368593920000000 * y ^ 16 + 136636849744376029853438600806400000000 * y ^ 15 + 20033274498486495630570547471974400000000 * y ^ 14 + 2155282930578772012841787725635911680000000 * y ^ 13 + 176173402368446623472262130938371112960000000 * y ^ 12 + 11176046654398315585653680681685667020800000000 * y ^ 11 + 557192016949875738418029238154949499551744000000 * y ^ 10 + 21968755422767761022291625922788141867991040000000 * y ^ 9 + 685714748186857303888267340984225553753047040000000 * y ^ 8 + 16879000751371426011124689189153858908900556800000000 * y ^ 7 + 324684812675509113086523769557636233318002327552000000 * y ^ 6 + 4805683687531610155365613508617055598084242800640000000 * y ^ 5 + 53415040603816325667090774720920893766026479534080000000 * y ^ 4 + 429204481101945811306666796261640993238945051443200000000 * y ^ 3 + 2341753050617641120365710110690520725413233524998144000000 * y ^ 2 + 7720885338275591622197358113592071705270231718952960000000 * y + 11552330568722390691431168522516881280427854764441600000000 := by
  dsimp only [R40Z]
  ring

private lemma Q40Z_pos {v : ℤ} (hv : 41 ≤ v) : 0 < Q40Z v := by
  set y := v - 41
  have hy0 : 0 ≤ y := by omega
  have hsh := Q40Z_shift41 y
  rw [show 41 + y = v by omega] at hsh
  rw [hsh]
  positivity

private lemma R40Z_lt_of_lt {v u : ℤ} (hv : 41 ≤ v) (hvu : v < u) : R40Z u < R40Z v := by
  set xlo := v - 41
  set xhi := u - 41
  have hx0 : 0 ≤ xlo := by omega
  have hlt : xlo < xhi := by omega
  have h1 := negR40Z_shift41 xlo
  have h2 := negR40Z_shift41 xhi
  rw [show 41 + xlo = v by omega] at h1
  rw [show 41 + xhi = u by omega] at h2
  have hneg : -R40Z v < -R40Z u := by
    rw [h1, h2]
    have hpow18 : xlo ^ 18 ≤ xhi ^ 18 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 18
    have hm18 : (2544024044437228182568960000000 : ℤ) * xlo ^ 18 ≤ (2544024044437228182568960000000 : ℤ) * xhi ^ 18 := by linarith only [hpow18]
    have hpow17 : xlo ^ 17 ≤ xhi ^ 17 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 17
    have hm17 : (1877489744794674398735892480000000 : ℤ) * xlo ^ 17 ≤ (1877489744794674398735892480000000 : ℤ) * xhi ^ 17 := by linarith only [hpow17]
    have hpow16 : xlo ^ 16 ≤ xhi ^ 16 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 16
    have hm16 : (644491331415186308050368593920000000 : ℤ) * xlo ^ 16 ≤ (644491331415186308050368593920000000 : ℤ) * xhi ^ 16 := by linarith only [hpow16]
    have hpow15 : xlo ^ 15 ≤ xhi ^ 15 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 15
    have hm15 : (136636849744376029853438600806400000000 : ℤ) * xlo ^ 15 ≤ (136636849744376029853438600806400000000 : ℤ) * xhi ^ 15 := by linarith only [hpow15]
    have hpow14 : xlo ^ 14 ≤ xhi ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 14
    have hm14 : (20033274498486495630570547471974400000000 : ℤ) * xlo ^ 14 ≤ (20033274498486495630570547471974400000000 : ℤ) * xhi ^ 14 := by linarith only [hpow14]
    have hpow13 : xlo ^ 13 ≤ xhi ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 13
    have hm13 : (2155282930578772012841787725635911680000000 : ℤ) * xlo ^ 13 ≤ (2155282930578772012841787725635911680000000 : ℤ) * xhi ^ 13 := by linarith only [hpow13]
    have hpow12 : xlo ^ 12 ≤ xhi ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 12
    have hm12 : (176173402368446623472262130938371112960000000 : ℤ) * xlo ^ 12 ≤ (176173402368446623472262130938371112960000000 : ℤ) * xhi ^ 12 := by linarith only [hpow12]
    have hpow11 : xlo ^ 11 ≤ xhi ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 11
    have hm11 : (11176046654398315585653680681685667020800000000 : ℤ) * xlo ^ 11 ≤ (11176046654398315585653680681685667020800000000 : ℤ) * xhi ^ 11 := by linarith only [hpow11]
    have hpow10 : xlo ^ 10 ≤ xhi ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 10
    have hm10 : (557192016949875738418029238154949499551744000000 : ℤ) * xlo ^ 10 ≤ (557192016949875738418029238154949499551744000000 : ℤ) * xhi ^ 10 := by linarith only [hpow10]
    have hpow9 : xlo ^ 9 ≤ xhi ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 9
    have hm9 : (21968755422767761022291625922788141867991040000000 : ℤ) * xlo ^ 9 ≤ (21968755422767761022291625922788141867991040000000 : ℤ) * xhi ^ 9 := by linarith only [hpow9]
    have hpow8 : xlo ^ 8 ≤ xhi ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 8
    have hm8 : (685714748186857303888267340984225553753047040000000 : ℤ) * xlo ^ 8 ≤ (685714748186857303888267340984225553753047040000000 : ℤ) * xhi ^ 8 := by linarith only [hpow8]
    have hpow7 : xlo ^ 7 ≤ xhi ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 7
    have hm7 : (16879000751371426011124689189153858908900556800000000 : ℤ) * xlo ^ 7 ≤ (16879000751371426011124689189153858908900556800000000 : ℤ) * xhi ^ 7 := by linarith only [hpow7]
    have hpow6 : xlo ^ 6 ≤ xhi ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 6
    have hm6 : (324684812675509113086523769557636233318002327552000000 : ℤ) * xlo ^ 6 ≤ (324684812675509113086523769557636233318002327552000000 : ℤ) * xhi ^ 6 := by linarith only [hpow6]
    have hpow5 : xlo ^ 5 ≤ xhi ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 5
    have hm5 : (4805683687531610155365613508617055598084242800640000000 : ℤ) * xlo ^ 5 ≤ (4805683687531610155365613508617055598084242800640000000 : ℤ) * xhi ^ 5 := by linarith only [hpow5]
    have hpow4 : xlo ^ 4 ≤ xhi ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 4
    have hm4 : (53415040603816325667090774720920893766026479534080000000 : ℤ) * xlo ^ 4 ≤ (53415040603816325667090774720920893766026479534080000000 : ℤ) * xhi ^ 4 := by linarith only [hpow4]
    have hpow3 : xlo ^ 3 ≤ xhi ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 3
    have hm3 : (429204481101945811306666796261640993238945051443200000000 : ℤ) * xlo ^ 3 ≤ (429204481101945811306666796261640993238945051443200000000 : ℤ) * xhi ^ 3 := by linarith only [hpow3]
    have hpow2 : xlo ^ 2 ≤ xhi ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 2
    have hm2 : (2341753050617641120365710110690520725413233524998144000000 : ℤ) * xlo ^ 2 ≤ (2341753050617641120365710110690520725413233524998144000000 : ℤ) * xhi ^ 2 := by linarith only [hpow2]
    have hlt1 : (7720885338275591622197358113592071705270231718952960000000 : ℤ) * xlo < (7720885338275591622197358113592071705270231718952960000000 : ℤ) * xhi := by linarith only [hlt]
    linarith only [hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]
  omega

private lemma negR40_s6_strictMono {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    negR40_s6 a < negR40_s6 b := by
  have hx0 : 0 ≤ a := ha
  dsimp only [negR40_s6]
  have hpow18 : a ^ 18 ≤ b ^ 18 := pow_le_pow_left₀ hx0 (le_of_lt hab) 18
  have hm18 : (2544024044437228182568960000000 : ℤ) * a ^ 18 ≤ (2544024044437228182568960000000 : ℤ) * b ^ 18 := by linarith only [hpow18]
  have hpow17 : a ^ 17 ≤ b ^ 17 := pow_le_pow_left₀ hx0 (le_of_lt hab) 17
  have hm17 : (11264938468768046392415354880000000 : ℤ) * a ^ 17 ≤ (11264938468768046392415354880000000 : ℤ) * b ^ 17 := by linarith only [hpow17]
  have hpow16 : a ^ 16 ≤ b ^ 16 := pow_le_pow_left₀ hx0 (le_of_lt hab) 16
  have hm16 : (23201687930946707089813269381120000000 : ℤ) * a ^ 16 ≤ (23201687930946707089813269381120000000 : ℤ) * b ^ 16 := by linarith only [hpow16]
  have hpow15 : a ^ 15 ≤ b ^ 15 := pow_le_pow_left₀ hx0 (le_of_lt hab) 15
  have hm15 : (29513559544785222448342737774182400000000 : ℤ) * a ^ 15 ≤ (29513559544785222448342737774182400000000 : ℤ) * b ^ 15 := by linarith only [hpow15]
  have hpow14 : a ^ 14 ≤ b ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hab) 14
  have hm14 : (25963123750038498337219429523678822400000000 : ℤ) * a ^ 14 ≤ (25963123750038498337219429523678822400000000 : ℤ) * b ^ 14 := by linarith only [hpow14]
  have hpow13 : a ^ 13 ≤ b ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hab) 13
  have hm13 : (16759480068180531171857741354544849223680000000 : ℤ) * a ^ 13 ≤ (16759480068180531171857741354544849223680000000 : ℤ) * b ^ 13 := by linarith only [hpow13]
  have hpow12 : a ^ 12 ≤ b ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hab) 12
  have hm12 : (8219546260902245664721861981060642646261760000000 : ℤ) * a ^ 12 ≤ (8219546260902245664721861981060642646261760000000 : ℤ) * b ^ 12 := by linarith only [hpow12]
  have hpow11 : a ^ 11 ≤ b ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hab) 11
  have hm11 : (3128577796245646871785548755308358883134668800000000 : ℤ) * a ^ 11 ≤ (3128577796245646871785548755308358883134668800000000 : ℤ) * b ^ 11 := by linarith only [hpow11]
  have hpow10 : a ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hab) 10
  have hm10 : (935868626741282488258736596872863658639102050304000000 : ℤ) * a ^ 10 ≤ (935868626741282488258736596872863658639102050304000000 : ℤ) * b ^ 10 := by linarith only [hpow10]
  have hpow9 : a ^ 9 ≤ b ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hab) 9
  have hm9 : (221394438649004974183304229395578366150485831843840000000 : ℤ) * a ^ 9 ≤ (221394438649004974183304229395578366150485831843840000000 : ℤ) * b ^ 9 := by linarith only [hpow9]
  have hpow8 : a ^ 8 ≤ b ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hab) 8
  have hm8 : (41462548649662194623793457375004195556929202856919040000000 : ℤ) * a ^ 8 ≤ (41462548649662194623793457375004195556929202856919040000000 : ℤ) * b ^ 8 := by linarith only [hpow8]
  have hpow7 : a ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hab) 7
  have hm7 : (6123651780819341319357860486740047143188494203800780800000000 : ℤ) * a ^ 7 ≤ (6123651780819341319357860486740047143188494203800780800000000 : ℤ) * b ^ 7 := by linarith only [hpow7]
  have hpow6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hab) 6
  have hm6 : (706768164999517137173771381217197086600202137422079721472000000 : ℤ) * a ^ 6 ≤ (706768164999517137173771381217197086600202137422079721472000000 : ℤ) * b ^ 6 := by linarith only [hpow6]
  have hpow5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hab) 5
  have hm5 : (62765564180532914567028498644163542485438171010209928970240000000 : ℤ) * a ^ 5 ≤ (62765564180532914567028498644163542485438171010209928970240000000 : ℤ) * b ^ 5 := by linarith only [hpow5]
  have hpow4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hab) 4
  have hm4 : (4185825007071965468419678137158013523315882472089830744391680000000 : ℤ) * a ^ 4 ≤ (4185825007071965468419678137158013523315882472089830744391680000000 : ℤ) * b ^ 4 := by linarith only [hpow4]
  have hpow3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hab) 3
  have hm3 : (201805502326868474772812934006251004866502699295332518540083200000000 : ℤ) * a ^ 3 ≤ (201805502326868474772812934006251004866502699295332518540083200000000 : ℤ) * b ^ 3 := by linarith only [hpow3]
  have hpow2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hab) 2
  have hm2 : (6606342731912739224715928607245858439926977217065230682411761664000000 : ℤ) * a ^ 2 ≤ (6606342731912739224715928607245858439926977217065230682411761664000000 : ℤ) * b ^ 2 := by linarith only [hpow2]
  have hlt1 : (130688796732846249215525027179220520865141317072762364720903618560000000 : ℤ) * a < (130688796732846249215525027179220520865141317072762364720903618560000000 : ℤ) * b := by linarith only [hab]
  linarith only [hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]

private lemma negR40_s6_eval (u : ℤ) : -6 ^ 18 * R40Z u = negR40_s6 (6 * u - 246) := by
  dsimp only [R40Z, negR40_s6]
  ring

private lemma Q40Z_pow27_odd (a : ℤ) : ∃ k : ℤ, Q40Z (2 * a + 1) = 134217728 * (2 * k + 1) := by
  set c := a / 4
  have ha_cases : 2 * a + 1 = 8 * c + 1 ∨ 2 * a + 1 = 8 * c + 3 ∨ 2 * a + 1 = 8 * c + 5 ∨ 2 * a + 1 = 8 * c + 7 := by omega
  rcases ha_cases with h | h | h | h
  · rw [h]
    refine ⟨4294967296 * c ^ 20 + 10737418240 * c ^ 19 - 344939560960 * c ^ 18 - 795240038400 * c ^ 17 + 11365657870336 * c ^ 16 + 23863324835840 * c ^ 15 - 199564323717120 * c ^ 14 - 375586213068800 * c ^ 13 + 2031096258953216 * c ^ 12 + 3356107142103040 * c ^ 11 - 12224950274068480 * c ^ 10 - 17239628415027200 * c ^ 9 + 42591748000613376 * c ^ 8 + 49204642046013440 * c ^ 7 - 80964591715187840 * c ^ 6 - 71779060982385600 * c ^ 5 + 66917034893295776 * c ^ 4 + 41168450240729440 * c ^ 3 - 163922736188984350 * c ^ 2 - 42316013077964375 * c - 3216001434459924063, ?_⟩
    dsimp only [Q40Z]; ring
  · rw [h]
    refine ⟨4294967296 * c ^ 20 + 32212254720 * c ^ 19 - 242934087680 * c ^ 18 - 2156207800320 * c ^ 17 + 4931259990016 * c ^ 16 + 58396036300800 * c ^ 15 - 37244381429760 * c ^ 14 - 828196745379840 * c ^ 13 - 80452652826624 * c ^ 12 + 6656054992404480 * c ^ 11 + 3014920870440960 * c ^ 10 - 30685919507343360 * c ^ 9 - 18607154844969984 * c ^ 8 + 78378018689525760 * c ^ 7 + 48948224658334080 * c ^ 6 - 102402781693836480 * c ^ 5 - 62822443737700704 * c ^ 4 + 46545520420074240 * c ^ 3 - 122657223940491350 * c ^ 2 - 114150225205201875 * c - 3236007243920092813, ?_⟩
    dsimp only [Q40Z]; ring
  · rw [h]
    refine ⟨4294967296 * c ^ 20 + 53687091200 * c ^ 19 - 38923141120 * c ^ 18 - 2828638617600 * c ^ 17 - 5986681094144 * c ^ 16 + 57248642498560 * c ^ 15 + 193318103285760 * c ^ 14 - 554024540569600 * c ^ 13 - 2547725603897344 * c ^ 12 + 2490867959889920 * c ^ 11 + 17318754026762240 * c ^ 10 - 2856970744576000 * c ^ 9 - 63210948447704064 * c ^ 8 - 14057650900920320 * c ^ 7 + 118642717202446720 * c ^ 6 + 43978661579083200 * c ^ 5 - 110651927159251744 * c ^ 4 - 55874931924079360 * c ^ 3 - 123022689276947350 * c ^ 2 - 172270371983145625 * c - 3271812668318864688, ?_⟩
    dsimp only [Q40Z]; ring
  · rw [h]
    refine ⟨4294967296 * c ^ 20 + 75161927680 * c ^ 19 + 267093278720 * c ^ 18 - 2353507860480 * c ^ 17 - 17486456029184 * c ^ 16 + 9640104427520 * c ^ 15 + 333231150858240 * c ^ 14 + 419652346839040 * c ^ 13 - 2901464557748224 * c ^ 12 - 6482524782755840 * c ^ 11 + 12092199608053760 * c ^ 10 + 39139766688655360 * c ^ 9 - 19968173782877184 * c ^ 8 - 113380993931161600 * c ^ 7 - 5619366158933120 * c ^ 6 + 151186911333286080 * c ^ 5 + 31142926881507296 * c ^ 4 - 107270883266257760 * c ^ 3 - 193314403685876350 * c ^ 2 - 249674483658333125 * c - 3323804362358358438, ?_⟩
    dsimp only [Q40Z]; ring

private lemma Q40Z_625_dvd (x : ℤ) : (625 : ℤ) ∣ Q40Z x := by
  set q := x / 5
  set r := x % 5
  have hx_eq : x = 5 * q + r := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr with h | h | h | h | h
  · refine ⟨152587890625 * q ^ 20 - 32531738281250 * q ^ 18 + 2844184814453125 * q ^ 16 - 132442796484375000 * q ^ 14 + 3573055052744531250 * q ^ 12 - 56975911001989687500 * q ^ 10 + 525669621091647641250 * q ^ 8 - 2642509897770360423000 * q ^ 6 + 5912866981890005803341 * q ^ 4 - 28858274822078059108322 * q ^ 2 - 1380117060302995081710695, ?_⟩
    rw [hx_eq, h]; dsimp only [Q40Z]; ring
  · refine ⟨152587890625 * q ^ 20 + 610351562500 * q ^ 19 - 31372070312500 * q ^ 18 - 115722656250000 * q ^ 17 + 2646273437500000 * q ^ 16 + 8889781250000000 * q ^ 15 - 118949606250000000 * q ^ 14 - 358186925000000000 * q ^ 13 + 3099206938100000000 * q ^ 12 + 8193620952400000000 * q ^ 11 - 47753712008080000000 * q ^ 10 - 107747677593920000000 * q ^ 9 + 425917480006133760000 * q ^ 8 + 787274272736215040000 * q ^ 7 - 2072693547908808704000 * q ^ 6 - 2940070337838514176000 * q ^ 5 + 4385474798767031975936 * q ^ 4 + 4316824887962311327744 * q ^ 3 - 27501671523536072605696 * q ^ 2 - 11359118266685330554880 * q - 1381262098489446127108096, ?_⟩
    rw [hx_eq, h]; dsimp only [Q40Z]; ring
  · refine ⟨152587890625 * q ^ 20 + 1220703125000 * q ^ 19 - 27893066406250 * q ^ 18 - 223095703125000 * q ^ 17 + 2066733642578125 * q ^ 16 + 16528070312500000 * q ^ 15 - 80358629296875000 * q ^ 14 - 642578911562500000 * q ^ 13 + 1774743138807031250 * q ^ 12 + 14190802973993750000 * q ^ 11 - 22546014288813437500 * q ^ 10 - 180257273924347750000 * q ^ 9 + 159115571249646191250 * q ^ 8 + 1272809315118707620000 * q ^ 7 - 580547812457761067000 * q ^ 6 - 4600481577907185991200 * q ^ 5 + 464980084180331164781 * q ^ 4 + 6368616622194856675400 * q ^ 3 - 24138014084289647517802 * q ^ 2 - 21728539234509247021000 * q - 1384593500012255248966495, ?_⟩
    rw [hx_eq, h]; dsimp only [Q40Z]; ring
  · refine ⟨152587890625 * q ^ 20 + 1831054687500 * q ^ 19 - 22094726562500 * q ^ 18 - 313769531250000 * q ^ 17 + 1148148437500000 * q ^ 16 + 21754218750000000 * q ^ 15 - 22199381250000000 * q ^ 14 - 789829965000000000 * q ^ 13 - 122761005900000000 * q ^ 12 + 16250134258800000000 * q ^ 11 + 11777034650160000000 * q ^ 10 - 191786996920896000000 * q ^ 9 - 186071548449699840000 * q ^ 8 + 1254048299032412160000 * q ^ 7 + 1253074551253352448000 * q ^ 6 - 4194417938179542220800 * q ^ 5 - 4117131672793953337344 * q ^ 4 + 4880651561999976628224 * q ^ 3 - 20578467400099945250816 * q ^ 2 - 30641967755461058887680 * q - 1389854528225589346697216, ?_⟩
    rw [hx_eq, h]; dsimp only [Q40Z]; ring
  · refine ⟨152587890625 * q ^ 20 + 2441406250000 * q ^ 19 - 13977050781250 * q ^ 18 - 379394531250000 * q ^ 17 - 38510498046875 * q ^ 16 + 23589265625000000 * q ^ 15 + 46766497265625000 * q ^ 14 - 756728890625000000 * q ^ 13 - 2175242232505468750 * q ^ 12 + 13475452646987500000 * q ^ 11 + 45381968355315312500 * q ^ 10 - 133609362535317500000 * q ^ 9 - 489064254470072958750 * q ^ 8 + 699928104510700040000 * q ^ 7 + 2677795955088526921000 * q ^ 6 - 1757925896470328328000 * q ^ 5 - 7236917744084928325939 * q ^ 4 + 175557148894084666000 * q ^ 3 - 18935660509067879874562 * q ^ 2 - 38450035762288338530000 * q - 1396774849209017224553095, ?_⟩
    rw [hx_eq, h]; dsimp only [Q40Z]; ring

private lemma Q40Z_diff_167772160000_dvd (a b : ℤ) :
    (167772160000 : ℤ) ∣ 5 * Q40Z (2 * b + 1) - Q40Z (2 * a + 1) := by
  obtain ⟨ka, hka⟩ := Q40Z_pow27_odd a
  obtain ⟨kb, hkb⟩ := Q40Z_pow27_odd b
  obtain ⟨q5a, hq5a⟩ := Q40Z_625_dvd (2 * a + 1)
  obtain ⟨q5b, hq5b⟩ := Q40Z_625_dvd (2 * b + 1)
  set Z := 5 * Q40Z (2 * b + 1) - Q40Z (2 * a + 1)
  have h2_28 : Z = 268435456 * (5 * kb - ka + 2) := by linarith only [hka, hkb]
  have h625 : Z = 625 * (5 * q5b - q5a) := by linarith only [hq5a, hq5b]
  refine ⟨196 * (5 * q5b - q5a) - 84181359 * (5 * kb - ka + 2), ?_⟩
  calc Z = (196 * 268435456 - 84181359 * 625) * Z := by ring
    _ = 196 * 268435456 * Z - 84181359 * 625 * Z := by ring
    _ = 196 * 268435456 * (625 * (5 * q5b - q5a)) - 84181359 * 625 * (268435456 * (5 * kb - ka + 2)) := by
        rw [← h625, ← h2_28]
    _ = 167772160000 * (196 * (5 * q5b - q5a) - 84181359 * (5 * kb - ka + 2)) := by ring

private lemma P40Z_prod_scaled6 (u : ℤ) :
    6 ^ 40 * P40Z u =
      ∏ j ∈ Finset.Icc (1 : ℕ) 20, ((6 * u) ^ 2 - 36 * (2 * (j : ℤ) - 1) ^ 2) := by
  have hIcc : Finset.Icc (1 : ℕ) 20 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  dsimp only [P40Z]
  ring

private lemma P40Z_hom76_gt {v : ℤ} (hv : 6032624295 ≤ v) :
    25 * 6 ^ 40 * P40Z v <
      ∏ j ∈ Finset.Icc (1 : ℕ) 20, ((7 * v) ^ 2 - 36 * (2 * (j : ℤ) - 1) ^ 2) := by
  set y := v - 6032624295
  have hy0 : 0 ≤ y := by omega
  have hprod : (∏ j ∈ Finset.Icc (1 : ℕ) 20, ((7 * v) ^ 2 - 36 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 6 ^ 40 * P40Z v = 6032618397437934634045463989809601 * y ^ 40 + 1455700812273922009118584007978921256674251800 * y ^ 39 + 171243073684310474043006291793030152236561004857256595260 * y ^ 38 + 13085238271006989322698145502980355728520569766304544842905455854600 * y ^ 37 + 730179518270750160009672406052869134408551550852033941655765562381478823337902 * y ^ 36 + 31715270651746971348375131408655014405712373059717743112041756262495689058112291820787240 * y ^ 35 + 1116070154828004035859611353079321479512126264466305447578585752472404918311720347341951349325323580 * y ^ 34 + 32702326521707739313358539379256142636167746601624670202892784040084998144337818602912966141163855886043257400 * y ^ 33 + 813783504096242429878848139346476352518517798257022727073731812224098309940416027639690704692861945445479457336573651133 * y ^ 32 + 17455111600644352320277052969403619657549077944306870590937517340538101826983061629968205045025714791734226905936797108473268519520 * y ^ 31 + 326430403973348717337359892934505776326939652976227474199558653355932689128334365559068664799258754002907856356448744169316393177704590045360 * y ^ 30 + 5370632688098967271068986010768124335314125969456160442079668933536469205622040420702216582152675374890347471208551554760887929208069553312158663956000 * y ^ 29 + 78297605648221885799788744239838846714640785155040340998570791089827132107729593638016091507711098795018975677071855901377550690335423909250294764025722838840104 * y ^ 28 + 1017347774312783997556230551779796614236501529703465844518482483477734299252577447671812162284058079781588592933511679662910275637877319011452161299698839607525859998347040 * y ^ 27 + 11836176878153849755832634383549916568889309982336003339435975914077121138043486032229606909617106043984895579132474076433431026421111528582345438263797266169694256189435616001103600 * y ^ 26 + 123765560871451492091848565465084714365569047495954480170654744548409588342003774793907284605073263021054897884506445797342430644294643406765271540449103196477707999119825704330168455494908000 * y ^ 25 + 1166611139683468187623643841317904450551298805501009972283100462799754950122281379262607388231530460350098721992558662374454356693050281396550681520658610511709396240673756649588018005335035595446261970 * y ^ 24 + 9935614170454770025513157857630125914639638170581417400211340559849119762180919193302116712994415017435097900031068514936608712106858020609766619228196222560816479686300596982905975587167154421095807097641467600 * y ^ 23 + 76587223938884971184332453339547242275077826439728124532556634790138553823747915573413752269301469136384091936689086696564847172397170067328274528466327010750941128977041819495363114720407375478023383542044070902846070600 * y ^ 22 + 534972781686689870674943996723871602802493259910701661684381646613776660314502234907231309663191134645204840376603612864059651880108099870759479764061738670563566515663950188441419975874948158828347901317688118182561039196612214000 * y ^ 21 + 3388654289965199194153774357141019708122182067247075676696417449253040980251686815661241999258865804973960765784066077595004746376644931260370253336650219242052608317321717048811027827698972866009027154520889273658287195883029908311099135444 * y ^ 20 + 19469026854285747859638284985625269346824716831678133357672103638623189383260086647348725323054048664398468979334273715334163936394120216610409826591536465725478153398978678410740049116010634257231244158117602195078112938204667643734404867870957239600 * y ^ 19 + 101433507437375495823857529819610120409156287424253003704004934074225097633010138769083254847308840841340629839528430550850793203365244364001278628730183756585486987743483812947744756648097102726757536482723457880970988684987647341902509601506173186470439452040 * y ^ 18 + 478886275795127950568943367714261276281351191041775105388979060896942297386564416562052765198828836193606332957395851115385978215650820248540832707803618044081304948147724998031565961403164389488926447306614616207093645354564994252439931934396015353182056788862583952400 * y ^ 17 + 2046333195515162836982877162209051092319473463761663518181190028152958453160116577351997126018087972142001082329282859367743864902204005924849276746475108420290934854968011163379223873106746097126555408953800836674885477595726757326406065300739346399555065288058277689333797858418 * y ^ 16 + 7900645984595044026340026116306357743602521725473419726591290077668484946204773666303623311517189478080643555614857567328716668853066446488084228339489823881663821707900239115619574981690773672326626358360152179744669503957234428649314178737092100830990663189767081845756893404753455604960 * y ^ 15 + 27497093603574379619838578062625234498455657928747946908712387160821212773294803064302313110450593336858055941661663211848221489750389902756624821756815749292153797683948986450055352953178304053659914182367784811787953279592298324543942071769506678160283809315787325742855175952736059628825502103920 * y ^ 14 + 86011662548420985272327889891749398020252597738526218864599397855251810500025950538236440117951208311997454887230977865668044401466931861087536318391333796704802605260727956084634009667926842531001257133979949467761313187649122887289760288743229055801938734625739353604187373329385474366858683086113771229600 * y ^ 13 + 240906735244939235574932013660616291928527900813489015859053792762530132120783472901732433394096316010327556504553270772284628184439689055901414106161821279378545425606200862322518781008411529374511546213684621334480448032093168356673677008761469367187285486936524184292158150108396329456841075073136272298217284969512 * y ^ 12 + 601365444359070288548482933179040778268624742088578023407066527461010378317931413920049799219545591811077521076129939205289652869018693596705665481148488289025069772979742931537648579967314071450674000364741638585765126059707665601256553105985514869123488941009028455741559304103545066718146603489520151599467983531998069848480 * y ^ 11 + 1330197656265132635883502661704260258198711205536001124808471183915290509943361752537944557112939853130833244253606028898227361574970919683597405092109101885638957749933545158147156305179442314363215220203356285826837662112630288801953080459180264943841252104713525439042034201227919466327634026056328840606915552736949360270514410273840 * y ^ 10 + 2588575063979709043721516755518626755889170157493958200938852363285246300335999637067310461006808705814026295858419203920859401321199824398658852300836697826568151628675095233960499816480617704384156754323728356705631382204010746488019737946598383555990342487713640132460511071091191233539902448744065503261754446113894704833605883514043775788000 * y ^ 9 + 4391972105736142134364155289874143409885156065475589897816664445755237767040729603517234574867483149229933683914047990395834112721507196926504534554840828447053080833603490142399465322662908956117274598605838820147663344373963559151317202547985463114283955649519474386419682972699449348491064864332977908754192812201804757345277326035778767099514229186541 * y ^ 8 + 6423058818915432647295799682996124825141019017034764254015978276205592572987166927803457958959347847426884226633837045930278056471392496494844226223260306039515679589231445356733794435244159118025694640504168152629538031238016344387350681269298778624239793634105757327231067121406035485136087156554248846633070205183134032660161821044509690490998532365624832908760 * y ^ 7 + 7977508963365373804395533809538224343696428793039761438767733610103670837066280446592549687717207000740242436432445131503906844844981570231289086165713557175918547722145573467560887734659245774580642300620514963080883608430983389335795836876447209529364997522170163775143353046947229442636416248759636233724933057617435912852220517956767847924069673478816653587869756094300 * y ^ 6 + 8250053894739123176868815897596226201538760292247220366819250159791988087450983170404039275047394293222742772725842589437309802261203484983539809188392722978818708802842047816703616668344085351157751661300271439917947460902906685171747344165457206335017433533323222783272467697807384791649012252543745627581370501936732560139669241701140416103450742896135548909239893393531551965000 * y ^ 5 + 6912427161175362040664774307494020601771960966190041301621804349851215815478125879922316840377445201793841696935320318849781386783273161329504410158979513987903397960366439603039005183122060543365599650980763562757826675076974660002575486552315401917088744182604175919802477961961682104035272111304932564011031681807560807959609815233111804295522314065849263713993275647737153701271672808750 * y ^ 4 + 4508116327559391286057757463108758163119405564028656019397736035787969017239340705008386723287224685030692750711593248154507883369160161182748519328982724565184002083429502591079497713737862587640105107028685528521317648909523200711975144880008711996694955716123255729732800721085162737165305474581407932356400525815406351907939048132468430800929926336638847664463261834907046411269036280277281025000 * y ^ 3 + 2147034638077970657021952981328067739139682250433917612756031244060021029272582817001378507395007752638262706447881087163281610983902390584088291500235084581714006400960980692743729386361158151091934268888493264666669058042699622135503385035109796914088557277662995773102379711619163642372742739686617409568621177212328922957297465824661548853815045613613116915621613541220996516628090376930371414785872937500 * y ^ 2 + 664218118967984500347115191428892130236178835262989938303328326899894125052966697364568397522367138699382516003700103170953179829045837537048970891413817193899183763713192546518963214301292734841433226602430796918759686718790694789902719875999032171798788552044971416049840882050757646014892027886943947019567660592798287017647059715558307405214501676256643434371304676540265858194858787942340634995695716350046875000 * y + 100174459041636589543099751493616837302669815039812369368981336056798680242417069656655906095057593419377029483366628021909886371889905529293913252317918091322450101299233571479352960993987741458442842807548114593956917893019021563876926971203766028041052957666900537597048676194987696989747613435284558062113106001417091796636930966738306178137973507491890347035162504942221720484104683418368759409566191915872654970244140625 := by
    have hIcc : Finset.Icc (1 : ℕ) 20 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20} := by decide
    rw [hIcc]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have hv_eq : v = 6032624295 + y := by omega
    rw [hv_eq]
    dsimp only [P40Z]
    ring
  have hpos : 0 < (∏ j ∈ Finset.Icc (1 : ℕ) 20, ((7 * v) ^ 2 - 36 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 6 ^ 40 * P40Z v := by
    rw [hprod]
    positivity
  omega

private lemma negR40_s6_upper76 {v : ℤ} (hv : 6032624295 ≤ v) :
    negR40_s6 (7 * v - 246) < 25 * 6 ^ 18 * (-R40Z v) := by
  set y := v - 6032624295
  have hy0 : 0 ≤ y := by omega
  have hdiff : 25 * 6 ^ 18 * (-R40Z v) - negR40_s6 (7 * v - 246) =
      2316550945538614134034723620403502120960000000 * y ^ 18 + 251547867263906378740948681549017442763771845017600000000 * y ^ 17 + 12898697090999252761307807999173372977503385489392580647976960000000 * y ^ 16 + 415002631706708895337265046611567108762925298461217365675617016820531200000000 * y ^ 15 + 9388331094460610208119805453062583144209774063163409042515766447168097542471680000000000 * y ^ 14 + 158581567899851647125706766574736604250886299773049673591502040350401288511689050606796800000000000 * y ^ 13 + 2072769875045647198330178287353492074512683013704251128522523866984958277241110914560410227544718049280000000 * y ^ 12 + 21435843267676260764581318255787251997364315625686639255491883737733387266371062565905541024450088588595639091200000000 * y ^ 11 + 177807284710544497192928339397410766548634454691806811568327556372833943128554298587477305662717843365841017934888654864384000000 * y ^ 10 + 1191827272858680852976497284189751763481896896314176062231742136520383627459996333034233345560352273446160826755028937540876684492800000000 * y ^ 9 + 6470861545521784934294926362072132087142903703078369835830661216930021195012064922330920255961930946357284875457137032920021681784330985144320000000 * y ^ 8 + 28390019322978885707368382915739040175578633447073219298486553713116930205534153510389043715873513527324268373287860054527927552466349793212487643955200000000 * y ^ 7 + 99905353510271094196739072292389878752453815135591246237876277618788882473427651045330786440562419901949195363410403072385158198672732112195664713908998218186752000000 * y ^ 6 + 278165290516903812692117783998425041932189411775803568165650676194974100873353910592344979965842609094073450837346971052690855458983079594206483846650940482477045621719040000000 * y ^ 5 + 599309531999288223693002636011428233134777283841590788371392888105215029854099109575569396147707916016988476512695051114310059761591962266281700949220400753202186020235357338992640000000 * y ^ 4 + 964109131457062935800833814271940324731682174272556492403132255192189253844947417937307188484854478500404288120420597668671354914880229557750121729755008239114709753119988440490705105715200000000 * y ^ 3 + 1090520281773604973763299572252847149269355805795120929545165112073419433668836517703251343186654203692776675966594369692483603399361733938553589517319020181149116030232179338587597007136552705327104000000 * y ^ 2 + 773964605413846464345127944699646718578114572401268752724811983583883248769083462169730005736115281934778612781731860648776611977453463478834175010016882522247880433831707154454605292830068764010937172623360000000 * y + 259390982338314368284832559843426160058192904523634621600675491302105546884851382544605874919469152819930512767850460198240945058245034066826449306934969955493886486676360559805060221160000781534117329220503443865600000000 := by
    have hv_eq : v = 6032624295 + y := by omega
    rw [hv_eq]
    dsimp only [R40Z, negR40_s6]
    ring
  have hpos : 0 < 25 * 6 ^ 18 * (-R40Z v) - negR40_s6 (7 * v - 246) := by
    rw [hdiff]
    positivity
  omega

private lemma thresh_40_pos {v : ℤ} (hv : 6032624295 ≤ v) :
    0 < 167772160000 * (10 * Q40Z v - 167772160000) + 24 * R40Z v := by
  set y := v - 6032624295
  have hy0 : 0 ≤ y := by omega
  have heq : 167772160000 * (10 * Q40Z v - 167772160000) + 24 * R40Z v =
      1677721600000 * y ^ 20 + 202421281688125440000000 * y ^ 19 + 11539693069433335867015954432000000 * y ^ 18 + 413267819922869561845240985676593233920000000 * y ^ 17 + 10425646961619907068935901743034270600092387482009600000 * y ^ 16 + 196885600128758039875969399323234440599746101157056282099712000000 * y ^ 15 + 2886860410691100444986064037282225019211559354310375802162417525325824000000 * y ^ 14 + 33636493465777106388257657545210755443120900048785053358031937309552921406341120000000 * y ^ 13 + 316081202737823224983974930037208466566301067094552345834390172756639817097193930370947481600000 * y ^ 12 + 2416848296309714642892299746771060185707308853782154694756513667348117377725606715596335020364529664000000 * y ^ 11 + 15100649812520126065543215511486472740417030413909608097387235987711156614696893969796352551053392192701726720000000 * y ^ 10 + 77103660412870094983848797299284211245887032185321187313526098005633304977220304336200959733720114168744047722627072000000000 * y ^ 9 + 320427997040963528971122761713805027846987749084307116925944577113348614524526906635242435715541043486958857569852256169903102361600000 * y ^ 8 + 1074433908801813786791738317954657426336546346524293302614713194732045923152426451559699991901371742584908072706912695316915561883370520576000000 * y ^ 7 + 2864660509406211674204684881476098950690109126381855665158737942173910721648814612799368846206915982203324377210701938964269318350539238136065556480000000 * y ^ 6 + 5935033333180914852250026578755477392163080722678072753280141780861596705081289149022098212763969413862630286107383495894929729311459570846091968595886080000000000 * y ^ 5 + 9214219999326521232154091869964017043956824784749130099765912830252347152738420455528104450487079593903044079395785033228534408764207754510556319237051216904591088025600000 * y ^ 4 + 10089546493730241839786212994569472113079117286839910175451865966500870049712458337707748226482906483222524431064902987960682291835644223822313541674062352206086812293354487808000000 * y ^ 3 + 6950797541502601799265790409730376775820242091736417129198448926213028236373394914919507809804693087239749508640870101138180778780826635454491480163662762422948379847231549432653676544000000 * y ^ 2 + 2266570280350111324545860459415903570009897266663198579852990142544944341235514211772621454240923055220660076413043194262013669262935631511581520350768590166841403625472899922119619487790530560000000 * y + 2278394625141644279463386932122133258717010889731515058320265000791952312612310221407881210339317647201794521694006131644041171903814720276499263292690441508501668782063892736948409536086016000000000 := by
    have hv_eq : v = 6032624295 + y := by omega
    rw [hv_eq]
    dsimp only [Q40Z, R40Z]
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

private lemma asymp40_excl {m n : ℕ} (hmn : n < m) (hv_ge : (6032624295 : ℤ) ≤ ((2 * n + 41 : ℕ) : ℤ))
    (hmid : P40 (2 * m + 41) = 25 * P40 (2 * n + 41)) : False := by
  set u : ℤ := ((2 * m + 41 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 41 : ℕ) : ℤ)
  have hv41 : 41 ≤ v := by omega
  have hvu : v < u := by omega
  have hPeq : P40Z u = 25 * P40Z v := by
    have hzm : (P40 (2 * m + 41) : ℤ) = P40Z u := P40_cast (by omega)
    have hzn : (P40 (2 * n + 41) : ℤ) = P40Z v := P40_cast (by omega)
    have hmidz : (P40 (2 * m + 41) : ℤ) = 25 * (P40 (2 * n + 41) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  have hu76 : 6 * u < 7 * v := by
    by_contra hge
    have h76 : 7 * v ≤ 6 * u := by omega
    have hprod_le : (∏ j ∈ Finset.Icc (1 : ℕ) 20, ((7 * v) ^ 2 - 36 * (2 * (j : ℤ) - 1) ^ 2)) ≤
        ∏ j ∈ Finset.Icc (1 : ℕ) 20, ((6 * u) ^ 2 - 36 * (2 * (j : ℤ) - 1) ^ 2) := by
      refine finset_prod_le_prod_int ?_ ?_
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have h2j : 2 * (j : ℤ) - 1 ≤ 39 := by omega
        have h1 : 0 ≤ 2 * (j : ℤ) - 1 := by omega
        have hsq : (2 * (j : ℤ) - 1) ^ 2 ≤ 1521 := by nlinarith
        nlinarith
      · intro j _
        have hsq : (7 * v) ^ 2 ≤ (6 * u) ^ 2 := by nlinarith
        omega
    have hgt := P40Z_hom76_gt hv_ge
    rw [← P40Z_prod_scaled6 u] at hprod_le
    linarith only [hPeq, hgt, hprod_le]
  have hR_bound : 25 * R40Z v < R40Z u := by
    have hs6_lt : negR40_s6 (6 * u - 246) < negR40_s6 (7 * v - 246) :=
      negR40_s6_strictMono (by omega) (by omega)
    have hup76 := negR40_s6_upper76 hv_ge
    rw [← negR40_s6_eval u] at hs6_lt
    linarith only [hs6_lt, hup76]
  have hQu_lt_5Qv : Q40Z u < 5 * Q40Z v := by
    have hsq_eq : Q40Z u ^ 2 + R40Z u = 25 * Q40Z v ^ 2 + 25 * R40Z v := by
      linarith only [P40Z_eq u, P40Z_eq v, hPeq]
    have hsq_lt : Q40Z u ^ 2 < (5 * Q40Z v) ^ 2 := by linarith only [hsq_eq, hR_bound]
    have hQv_pos := Q40Z_pos hv41
    nlinarith only [hsq_lt, hQv_pos]
  obtain ⟨d, hd⟩ := Q40Z_diff_167772160000_dvd ((m : ℤ) + 20) ((n : ℤ) + 20)
  have hu_eq : 2 * ((m : ℤ) + 20) + 1 = u := by dsimp [u]; ring
  have hv_eq : 2 * ((n : ℤ) + 20) + 1 = v := by dsimp [v]; ring
  rw [hu_eq, hv_eq] at hd
  have hd_pos : 1 ≤ d := by nlinarith only [hd, hQu_lt_5Qv]
  have hQu_le : Q40Z u ≤ 5 * Q40Z v - 167772160000 := by nlinarith only [hd, hd_pos]
  have hQu_nonneg : 0 ≤ Q40Z u := le_of_lt (Q40Z_pos (by omega))
  have hsq_le : Q40Z u ^ 2 ≤ (5 * Q40Z v - 167772160000) ^ 2 := by nlinarith only [hQu_le, hQu_nonneg]
  have hRu_lt : R40Z u < R40Z v := R40Z_lt_of_lt hv41 hvu
  have hsq_eq : Q40Z u ^ 2 + R40Z u = 25 * Q40Z v ^ 2 + 25 * R40Z v := by
    linarith only [P40Z_eq u, P40Z_eq v, hPeq]
  have hneg_t : 167772160000 * (10 * Q40Z v - 167772160000) + 24 * R40Z v < 0 := by
    linarith only [hsq_le, hRu_lt, hsq_eq]
  exact absurd (thresh_40_pos hv_ge) (not_lt.mpr (le_of_lt hneg_t))

/-! ## 4. Main Theorems -/

/-- No integers `m ≥ n + 40` satisfy `∏_{i=1}^{40} (m + i) = 25 * ∏_{i=1}^{40} (n + i)`. -/
theorem no_sol_twenty_five_forty_Icc :
    ¬ ∃ (m n : ℕ), m ≥ n + 40 ∧
      (∏ i ∈ Finset.Icc 1 40, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 40, (n + i)) := by
  rintro ⟨m, n, hmn, heq⟩
  have hmid : P40 (2 * m + 41) = 25 * P40 (2 * n + 41) := by
    have hm := prod40_midpoint m
    have hn := prod40_midpoint n
    have hmul : 2 ^ 40 * (∏ i ∈ Finset.Icc 1 40, (m + i)) =
        25 * (2 ^ 40 * (∏ i ∈ Finset.Icc 1 40, (n + i))) := by
      calc 2 ^ 40 * (∏ i ∈ Finset.Icc 1 40, (m + i))
          = 2 ^ 40 * (25 * (∏ i ∈ Finset.Icc 1 40, (n + i))) := by rw [heq]
        _ = 25 * (2 ^ 40 * (∏ i ∈ Finset.Icc 1 40, (n + i))) := by ring
    linarith only [hm, hn, hmul]
  by_cases hn_base : n < 5535
  · exact base40_excl n hn_base m hmid
  · by_cases hv_cut : ((2 * n + 41 : ℕ) : ℤ) < 6032624295
    · exact checkChain_sound cf_chain40_ok (by omega) (by omega) hv_cut (by omega) hmid
    · exact asymp40_excl (by omega) (by omega) hmid

/-- Official `Finset.range 40` formulation matching Erdős #686 (`N = 25`, `k = 40`). -/
theorem no_sol_twenty_five_forty :
    ¬ ∃ (m n : ℕ), m ≥ n + 40 ∧
      (∏ i ∈ Finset.range 40, (m + i + 1)) = 25 * (∏ i ∈ Finset.range 40, (n + i + 1)) := by
  rintro ⟨m, n, hmn, heq⟩
  rw [prod40_range_eq_Icc m, prod40_range_eq_Icc n] at heq
  exact no_sol_twenty_five_forty_Icc ⟨m, n, hmn, heq⟩

private lemma prod40_pos (n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 40, (n + i) := by
  apply Nat.pos_of_ne_zero
  intro h0
  obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.mp h0
  rw [Finset.mem_Icc] at hi
  omega

/-- Full unrestricted length-40 exclusion (`m, n : ℕ`, no disjointness assumption needed). -/
theorem length_forty (m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 40, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 40, (n + i)) := by
  intro heq
  by_cases hmn : m ≥ n + 40
  · exact no_sol_twenty_five_forty_Icc ⟨m, n, hmn, heq⟩
  · by_cases hn_base : n < 5535
    · have hmid : P40 (2 * m + 41) = 25 * P40 (2 * n + 41) := by
        have hm := prod40_midpoint m
        have hn := prod40_midpoint n
        have hmul : 2 ^ 40 * (∏ i ∈ Finset.Icc 1 40, (m + i)) =
            25 * (2 ^ 40 * (∏ i ∈ Finset.Icc 1 40, (n + i))) := by
          calc 2 ^ 40 * (∏ i ∈ Finset.Icc 1 40, (m + i))
              = 2 ^ 40 * (25 * (∏ i ∈ Finset.Icc 1 40, (n + i))) := by rw [heq]
            _ = 25 * (2 ^ 40 * (∏ i ∈ Finset.Icc 1 40, (n + i))) := by ring
        linarith only [hm, hn, hmul]
      exact base40_excl n hn_base m hmid
    · have h_pt : ∀ i ∈ Finset.Icc 1 40, 14 * (m + i) ≤ 15 * (n + i) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        omega
      have hprod : ∏ i ∈ Finset.Icc 1 40, (14 * (m + i)) ≤
          ∏ i ∈ Finset.Icc 1 40, (15 * (n + i)) := finset_prod_le_prod_nat h_pt
      have hcard : (Finset.Icc 1 40).card = 40 := by simp [Nat.card_Icc]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard,
          Finset.prod_mul_distrib, Finset.prod_const, hcard, heq] at hprod
      have hP : 0 < ∏ i ∈ Finset.Icc 1 40, (n + i) := prod40_pos n
      have hpow : 15 ^ 40 < 14 ^ 40 * 25 := by norm_num
      nlinarith

/-- Direct interface to the `k = 40` case of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem no_ratio_twenty_five_forty (m n : ℕ) :
    (25 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 40, (m + i)) / (∏ i ∈ Finset.Icc 1 40, (n + i)) := by
  intro h
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 40, (n + i) := prod40_pos n
  have hd : ((∏ i ∈ Finset.Icc 1 40, (n + i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hz := (eq_div_iff hd).mp h
  have hn : 25 * (∏ i ∈ Finset.Icc 1 40, (n + i)) = ∏ i ∈ Finset.Icc 1 40, (m + i) := by
    exact_mod_cast hz
  exact length_forty m n hn.symm

/-- Bridge theorem discharging the `k = 40` branch of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem erdos_686_variants_twenty_five_k40_bridge :
    ¬ ∃ (n : ℕ), ∃ m ≥ n + 40,
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 40, (m + i)) / (∏ i ∈ Finset.Icc 1 40, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  exact no_ratio_twenty_five_forty m n h

end Contribution.Erdos686FortyTwentyFive
