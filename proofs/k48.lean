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
# Unconditional Exclusion of k = 48 for Erdős Problem #686 (N = 25)

Proves via exact unscaled polynomial square-completion (`P_48(x) = Q_48(x)^2 + R_48(x)`, `S = 1`),
modular congruence (`110075314176 ∣ 5 * Q_48(2*b + 1) - Q_48(2*a + 1)` from `Q_48(2*a + 1) ≡ 0 [MOD 16777216]`
and `6561 ∣ Q_48(x)`), Level-1 Taylor-shift positivity above `v_0 = 68011215054410`,
an exact 24th-power sandwich (`(x^2 - 768)^24 < P_48(x) < (x^2 - 767)^24`)
feeding a 26-window continued-fraction lattice elimination across `842 ≤ v < 68011215054410`
(`decide +kernel`), and finite bracket verification over `0 ≤ n < 677` (`decide +kernel`),
that no integers `m, n : ℕ` satisfy `∏ i ∈ Finset.Icc 1 48, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 48, (n + i)`
(nor `Finset.range 48`, nor rational quotient `25`).
-/

namespace Contribution.Erdos686FortyEightTwentyFive

set_option maxRecDepth 20000

def P48 (x : ℕ) : ℕ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) * (x2 - 529) *
    (x2 - 625) * (x2 - 729) * (x2 - 841) * (x2 - 961) * (x2 - 1089) * (x2 - 1225) *
    (x2 - 1369) * (x2 - 1521) * (x2 - 1681) * (x2 - 1849) * (x2 - 2025) * (x2 - 2209)

def P48Z (x : ℤ) : ℤ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) * (x2 - 529) *
    (x2 - 625) * (x2 - 729) * (x2 - 841) * (x2 - 961) * (x2 - 1089) * (x2 - 1225) *
    (x2 - 1369) * (x2 - 1521) * (x2 - 1681) * (x2 - 1849) * (x2 - 2025) * (x2 - 2209)

def Q48Z (x : ℤ) : ℤ :=
  x ^ 24 - 9212 * x ^ 22 + 36069586 * x ^ 20 - 78661050860 * x ^ 18 + 105234679057375 * x ^ 16 - 89725534021655672 * x ^ 14 + 49103341430508592444 * x ^ 12 - 16968330681364013097272 * x ^ 10 + 3550584924715528323513295 * x ^ 8 - 421718856348935508314828940 * x ^ 6 + 15519417235955368201228338450 * x ^ 4 - 18892554725351544623103175381980 * x ^ 2 - 39554153606783933946694032765977295

def R48Z (x : ℤ) : ℤ :=
  -170129142707502715751130943636761477120 * x ^ 22 + 1201568934559157222624902784455675792588800 * x ^ 20 - 3553608360980161940009446772742973441374683136 * x ^ 18 + 5742899115109570634229779390189482774258362875904 * x ^ 16 - 5556193169339239146228137108239308442724415785926656 * x ^ 14 + 3318220494378103014459733428302821589712087598302756864 * x ^ 12 - 1218874996441206313181547333883514470417291401371483897856 * x ^ 10 + 265723059255124728835740374176331523263483913928511481446400 * x ^ 8 - 32801073095891063313164114775019549042587439729570855098777600 * x ^ 6 + 871128779843129384320145185961230750731955798825825371527577600 * x ^ 4 - 1494559763041847654635838789108168569468891818194559048585786163200 * x ^ 2 - 1564531066126839596308321858584972435525696042683419880572842305126400

def negR48_s5 (t : ℤ) : ℤ :=
  170129142707502715751130943636761477120 * t ^ 22 + 1467193726709503420637753257923430978682880 * t ^ 21 + 5962068967324530017096998631407678657533050880 * t ^ 20 + 15178940748871836625997308942659746967893468774400 * t ^ 19 + 27155144890584536661332074931472374526279928151801856 * t ^ 18 + 36291222725645556997267133340423142396991802769403805696 * t ^ 17 + 37601535872589889202544060638317323304315049556740319215616 * t ^ 16 + 30938631979186465521322867563424710478059116237694862324924416 * t ^ 15 + 20541257120004132057224670143741849659236495456285872793348734976 * t ^ 14 + 11121024802437004209334079960253232292549909280242925208579419930624 * t ^ 13 + 4941442581832721848248578545491131453531357478260696851967253072052224 * t ^ 12 + 1807722674688080758855514562010266275877659181370941274904271812070211584 * t ^ 11 + 544636858897224786289667552100941030723987743866182797892661310509709000704 * t ^ 10 + 134804997339339454725393160165069462263965798351578992092153590726947948724224 * t ^ 9 + 27264171635822492267011262231978054327464500662546601979340051611300934832881664 * t ^ 8 + 4466648711235782535472253063106907179753019905601226410138525767396141915118239744 * t ^ 7 + 585177481397844100404807590976832865785285145183018829613172891291168818353609375744 * t ^ 6 + 60185305246253019209742516624666344994595257965883148968702512992580102588531824656384 * t ^ 5 + 4731551634234297200070461151438995313748831162959060840922700605400432813928666516946944 * t ^ 4 + 273200295795915647153243881276687595945712449155390009416092681880537839151617468667002880 * t ^ 3 + 10865327518411022386944116941033984463413550673367357737317424104332032750674509807893872640 * t ^ 2 + 264560415872361099916618863017970302397909247879632564458002878932903986264959124423625932800 * t + 2958777835728944546968346142155118911439984312372134892792319002332001136930599319077755289600

def D2 : ℤ := 1000000000000000000000000000000000000
def M2_lo : ℤ := 1143529836082920309226787816255078897
def M2_hi : ℤ := 1143529836082920309226787816255078898
def D1 : ℤ := 1000000000000000000000000000000000000
def A_lo : ℤ := 1069359544813118647663009907675054541
def A_hi : ℤ := 1069359544813118647663009907675054542

private lemma mul_lt_mul_nat {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hd : 0 < d) :
    a * c < b * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt hcd))
    (Nat.mul_lt_mul_of_pos_right hab hd)

private lemma P48_strictMono {a b : ℕ} (ha : 47 ≤ a) (hab : a < b) : P48 a < P48 b := by
  have hb : 47 ≤ b := by omega
  have hab2 : a * a < b * b := mul_lt_mul_nat hab hab (by omega)
  have ha2 : 2209 ≤ a * a := Nat.mul_le_mul ha ha
  dsimp only [P48]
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
  exact mul_lt_mul_nat p22 (by omega : a * a - 2209 < b * b - 2209) (by omega)

private lemma P48_mono {a b : ℕ} (ha : 47 ≤ a) (hab : a ≤ b) : P48 a ≤ P48 b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P48_strictMono ha hlt)

private lemma P48_cast {x : ℕ} (hx : 47 ≤ x) : (P48 x : ℤ) = P48Z (x : ℤ) := by
  have h2209 : 2209 ≤ x * x := Nat.mul_le_mul hx hx
  dsimp only [P48, P48Z]
  zify [show 1 ≤ x * x by omega, show 9 ≤ x * x by omega, show 25 ≤ x * x by omega, show 49 ≤ x * x by omega, show 81 ≤ x * x by omega, show 121 ≤ x * x by omega, show 169 ≤ x * x by omega, show 225 ≤ x * x by omega, show 289 ≤ x * x by omega, show 361 ≤ x * x by omega, show 441 ≤ x * x by omega, show 529 ≤ x * x by omega, show 625 ≤ x * x by omega, show 729 ≤ x * x by omega, show 841 ≤ x * x by omega, show 961 ≤ x * x by omega, show 1089 ≤ x * x by omega, show 1225 ≤ x * x by omega, show 1369 ≤ x * x by omega, show 1521 ≤ x * x by omega, show 1681 ≤ x * x by omega, show 1849 ≤ x * x by omega, show 2025 ≤ x * x by omega, h2209]

private lemma prod48_midpoint (m : ℕ) :
    2 ^ 48 * (∏ i ∈ Finset.Icc 1 48, (m + i)) = P48 (2 * m + 49) := by
  have hIcc : Finset.Icc 1 48 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  zify
  rw [P48_cast (by omega)]
  dsimp only [P48Z]
  push_cast
  ring

private lemma prod48_range_eq_Icc (m : ℕ) :
    (∏ i ∈ Finset.range 48, (m + i + 1)) = ∏ i ∈ Finset.Icc 1 48, (m + i) := by
  have hIcc : Finset.Icc 1 48 = (Finset.range 48).image (· + 1) := by decide
  rw [hIcc, Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-! ## 1. Finite Bracket Verification for 0 ≤ n < 677 -/

def advanceBracket48 (rhs u : ℕ) : ℕ → ℕ
  | 0 => u
  | fuel + 1 => if P48 u < rhs then advanceBracket48 rhs (u + 2) fuel else u

def findBracket48 (v : ℕ) : ℕ :=
  let rhs := 25 * P48 v
  let u0 := if v < 250 then v + 2 else 2 * ((v * 10693595448) / 20000000000) - 1
  advanceBracket48 rhs u0 40

def check48_v (v : ℕ) : Bool :=
  let rhs := 25 * P48 v
  if rhs < P48 (v + 96) then true
  else
    let u := findBracket48 v
    decide (u ≥ 49 ∧ u % 2 = 1 ∧ P48 (u - 2) < rhs ∧ rhs < P48 u)

def stepBase48 (n : ℕ) : Bool := check48_v (2 * n + 49)

def checkBlock (stepFn : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepFn (start + k) && checkBlock stepFn start k

theorem base48_ok : checkBlock stepBase48 0 677 = true := by
  decide +kernel

private lemma check48_v_sound {v : ℕ} (hv : 49 ≤ v) (hc : check48_v v = true) :
    ∀ m : ℕ, v + 96 ≤ 2 * m + 49 → P48 (2 * m + 49) ≠ 25 * P48 v := by
  intro m hdisj heq
  dsimp only [check48_v] at hc
  split_ifs at hc with hlt
  · have hpm : P48 (v + 96) ≤ P48 (2 * m + 49) := P48_mono (by omega) hdisj
    omega
  · simp only [decide_eq_true_eq] at hc
    rcases hc with ⟨hu49, hu_odd, hlo, hhi⟩
    set u := findBracket48 v
    set x := 2 * m + 49
    by_cases hxu : x < u
    · have hle : x ≤ u - 2 := by omega
      have hpm : P48 x ≤ P48 (u - 2) := P48_mono (by omega) hle
      omega
    · have hge : u ≤ x := by omega
      have hpm : P48 u ≤ P48 x := P48_mono (by omega) hge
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

private lemma base48_excl : ∀ n < 677, ∀ m : ℕ, m ≥ n + 48 → P48 (2 * m + 49) ≠ 25 * P48 (2 * n + 49) := by
  intro n hn m hmn
  have hcell := checkBlock_sound base48_ok n hn
  simp only [Nat.zero_add, stepBase48] at hcell
  exact check48_v_sound (by omega) hcell m (by omega)

/-! ## 2. Exact 24th-Power Sandwich & Continued-Fraction Lattice Exclusion (842 ≤ v < 68011215054410) -/

def checkPair48 (v u : ℤ) : Bool :=
  if v < 842 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1 then true
  else if ¬ (M2_lo * (v * v - 768) < D2 * (u * u - 767) ∧
             D2 * (u * u - 768) < M2_hi * (v * v - 767)) then true
  else decide (P48 u.toNat ≠ 25 * P48 v.toNat)

def checkRangeA (pk qk pk1 qk1 B A_lo_w : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let A := A_lo_w + (k : ℤ)
    checkPair48 (A * qk + B * qk1) (A * pk + B * pk1) && checkRangeA pk qk pk1 qk1 B A_lo_w k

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
  checkRangeB pk qk pk1 qk1 det 55

def checkChain (lo : ℤ) : List (ℤ × ℤ × ℤ × ℤ × ℤ) → ℤ → Bool
  | [], hi => decide (hi ≤ lo)
  | (pk, qk, pk1, qk1, det) :: rest, hi =>
    decide (qk ≤ lo) && checkWindow pk qk pk1 qk1 det && checkChain qk1 rest hi

def cfWindows48 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (185, 173, 1218, 1139, -1),
  (1218, 1139, 1403, 1312, 1),
  (1403, 1312, 2621, 2451, -1),
  (2621, 2451, 4024, 3763, 1),
  (4024, 3763, 30789, 28792, -1),
  (30789, 28792, 65602, 61347, 1),
  (65602, 61347, 227595, 212833, -1),
  (227595, 212833, 748387, 699846, 1),
  (748387, 699846, 975982, 912679, -1),
  (975982, 912679, 1724369, 1612525, 1),
  (1724369, 1612525, 4424720, 4137729, -1),
  (4424720, 4137729, 23847969, 22301170, 1),
  (23847969, 22301170, 28272689, 26438899, -1),
  (28272689, 26438899, 52120658, 48740069, 1),
  (52120658, 48740069, 184634663, 172659106, -1),
  (184634663, 172659106, 236755321, 221399175, 1),
  (236755321, 221399175, 421389984, 394058281, -1),
  (421389984, 394058281, 1922315257, 1797632299, 1),
  (1922315257, 1797632299, 25411488325, 23763278168, -1),
  (25411488325, 23763278168, 256037198507, 239430413979, 1),
  (256037198507, 239430413979, 1049560282353, 981484934084, -1),
  (1049560282353, 981484934084, 1305597480860, 1220915348063, 1),
  (1305597480860, 1220915348063, 2355157763213, 2202400282147, -1),
  (2355157763213, 2202400282147, 8371070770499, 7828116194504, 1),
  (8371070770499, 7828116194504, 10726228533712, 10030516476651, -1),
  (10726228533712, 10030516476651, 72728441972771, 68011215054410, 1)
]

theorem cf_chain48_ok : checkChain 842 cfWindows48 68011215054410 = true := by
  decide +kernel

private lemma P48Z_lt_pow24 {x : ℤ} (hx : 49 ≤ x) : P48Z x < (x ^ 2 - 767) ^ 24 := by
  set y := x - 49
  have hy0 : 0 ≤ y := by omega
  have heq : (x ^ 2 - 767) ^ 24 - P48Z x =
      16 * y ^ 46 + 36064 * y ^ 45 + 45128208 * y ^ 44 + 40147238208 * y ^ 43 + 27152054237440 * y ^ 42 + 14370736525622400 * y ^ 41 + 6086758414702038304 * y ^ 40 + 2105426086119695006976 * y ^ 39 + 605563298482680228268032 * y ^ 38 + 147074149513277683869000192 * y ^ 37 + 30554999914453115597648131840 * y ^ 36 + 5488617667225758827980426521600 * y ^ 35 + 860098360301563507088787016278016 * y ^ 34 + 118453692323681265438888047737862144 * y ^ 33 + 14425521005100345619701853460429369088 * y ^ 32 + 1561395685730651920641047283606941196288 * y ^ 31 + 150845354669763285327468590415865501122560 * y ^ 30 + 13052936088658273268442351037972530416762880 * y ^ 29 + 1014584063486853107330279521832315463402807296 * y ^ 28 + 71003495760972235200156779663106377863278919680 * y ^ 27 + 4482098294948173817623028254714429678970822983680 * y ^ 26 + 255565432470664416740486111466004385391082488004608 * y ^ 25 + 13175835381310050949829064565660833331892655642755072 * y ^ 24 + 614588499977275878535383350535326139653926407244480512 * y ^ 23 + 25944317136253553724236228191188527180865514926878228480 * y ^ 22 + 991113972654624546122076233644779438649744780472474664960 * y ^ 21 + 34249332188335219405175465493951315673811563816388521230336 * y ^ 20 + 1069795265443305162017649762845713429280421723687153776984064 * y ^ 19 + 30170720904297279342562641518014283997375946296749627726102528 * y ^ 18 + 767109636677680487174612756996057848572079483370343635031687168 * y ^ 17 + 17550360242967393418997431955058122592989840968070497105295114240 * y ^ 16 + 360447447031027763487211607783865915127454867027345648811869470720 * y ^ 15 + 6626279478460844823476833870815465541629339218417452372264174485504 * y ^ 14 + 108655783918242998297996439715916127712851393135848449537482619355136 * y ^ 13 + 1582582357572038897869823474233058606743643871015726469572545444052992 * y ^ 12 + 20371026714440681708468828508681510198442865175317290408179284576305152 * y ^ 11 + 230321894212839769996741956004446230422114417088249891400451484968550400 * y ^ 10 + 2270347883389634589098932079886820233307778553785309143211202304467271680 * y ^ 9 + 19332271363952019664777006640235432010250339981226708353727945313427128320 * y ^ 8 + 140566106563579070561574421158435900982273311045350307657046079012195008512 * y ^ 7 + 859858446872391171797570651133302232694181975486103979689230718612531052544 * y ^ 6 + 4338758929762263334459976944444830518987342383898806019510215644065279508480 * y ^ 5 + 17574516278259241115073273817802456485836667037842245135940979768947076235264 * y ^ 4 + 54916253139672223609338464140076292760446380380980038582529214986774955163648 * y ^ 3 + 124242129361804873210643445377927867069020284654230054408149980571904791019520 * y ^ 2 + 181111134232620095940952251572616636006541871709267236371329920695237248811008 * y + 127740665614113387732058754896468400337513439668677917799476621998311379828736 := by
    have hx_eq : x = 49 + y := by omega
    rw [hx_eq]
    dsimp only [P48Z]
    ring
  have hpos : 0 < (x ^ 2 - 767) ^ 24 - P48Z x := by
    rw [heq]
    positivity
  omega

private lemma pow24_lt_P48Z {x : ℤ} (hx : 842 ≤ x) : (x ^ 2 - 768) ^ 24 < P48Z x := by
  set y := x - 842
  have hy0 : 0 ≤ y := by omega
  have heq : P48Z x - (x ^ 2 - 768) ^ 24 =
      8 * y ^ 46 + 309856 * y ^ 45 + 5864430612 * y ^ 44 + 72278770851936 * y ^ 43 + 652289332276881112 * y ^ 42 + 4595200301309389072224 * y ^ 41 + 26307570937800537432713666 * y ^ 40 + 125816865299819158008654278432 * y ^ 39 + 512807485493912505370604612447544 * y ^ 38 + 1808305542663567993790649426429221920 * y ^ 37 + 5581804343526372311808552019195830050180 * y ^ 36 + 15222911255560585649025728872441634481125280 * y ^ 35 + 36956915156989063087960086349443866125442376008 * y ^ 34 + 80357067865273503194192399845642122466918378574496 * y ^ 33 + 157277248581894328227214981751035828037482622228698287 * y ^ 32 + 278242036864330794428075429359310841360707003331271033536 * y ^ 31 + 446458589014951860067848885931350951072585884544267653753872 * y ^ 30 + 651571738411973092900367270403481272917778768197730388702574784 * y ^ 29 + 866878931108661174102416932982607927725734613337605677034256607144 * y ^ 28 + 1053323415914285620289169239770726464677594104234734636284381294357440 * y ^ 27 + 1170534650221635857270802173098266879666940353858545304997332951229114608 * y ^ 26 + 1190895684472945518501824046118736056958575924757978651537092540565902042560 * y ^ 25 + 1110002515708026014641171753892501020582848134093323636638313187520404310686108 * y ^ 24 + 948160609656780070882888468902041180294215507766795497170974878992612203991011904 * y ^ 23 + 742251047058647200372047631164970050106810189070475054291957914530459270560161153008 * y ^ 22 + 532341501938715990166605820914498627538685590578996516084782565003877092187842905275456 * y ^ 21 + 349553103861156563700942251420469720755748959754084031012526582349296738745874319267736744 * y ^ 20 + 209931885242394606144081920961837289441943148386419278164397844243964919183003500674943139648 * y ^ 19 + 115154475855976895089385100543173676243829866061674698308894065517922308658764628165624105568016 * y ^ 18 + 57588487989669747556834680747943397233670042850293148384172925472237922989507051745104297830180160 * y ^ 17 + 26197386905365626695481868360202424086842393024607109888857107469795166044183240683747419279691823215 * y ^ 16 + 10810224463960560624443224693008073079470648980285804531554416827409071185844484260240075359977664504160 * y ^ 15 + 4032626114082565830270083440408529477189534855053632092931442129473954926949241635674072918430041278112712 * y ^ 14 + 1354333599004197579649832494295392687974369760595640406153687402837756343916694729621436679880681625609192544 * y ^ 13 + 407451017904937010774860466460489834084832447884218706023804237926751217381187933139695834183192735835603752708 * y ^ 12 + 109142555449363476231869900294220667318784263831585050459537855087128854638155059045557002870227556893879631845344 * y ^ 11 + 25836997803654022083428321476373612186303692473812483220774179576697387508678653745317943922025701791716070136424888 * y ^ 10 + 5355534509323591755130673249026498341469067008513867738417905023980685374123433642318306695771564778889910126937705696 * y ^ 9 + 960766045857033509768977580767051898312445665969472052465445720689171204635679847827905637989834133899823274717686353090 * y ^ 8 + 146952383223834189757802508224345111590558029091355749881084779083018614007751135538468374352660604119485155240252840254624 * y ^ 7 + 18786989800268710950577496108599971408548871811047870340211675461584503059574097316623291889930680698876590608038411957766744 * y ^ 6 + 1953344821150025212197981848013110577352719074792180467254696830206745532398494916656715033583459549969600851846366949761988000 * y ^ 5 + 158721021999390532344527798133432119870899526107025430374839353659801684254035119010888053648610336849590829244225052140806571476 * y ^ 4 + 9462762332119794626226291272195690036701876239060093981381781214650520468562397058989753097893808172105414102181215468339454187296 * y ^ 3 + 369087288581791936024549663615492776389457152794130095411145053003036895679054676482621696110272793073283457820796424038616209049640 * y ^ 2 + 7156844241009132766399976119273886455570588477165062311009591601177408566056351494545942754390749689465821851254001385052368304686624 * y + 6678275413266209251004032755950583042636172705215211081476131543522682259309694090630401356451076241022580841419876810007265490815169 := by
    have hx_eq : x = 842 + y := by omega
    rw [hx_eq]
    dsimp only [P48Z]
    ring
  have hpos : 0 < P48Z x - (x ^ 2 - 768) ^ 24 := by
    rw [heq]
    positivity
  omega

private lemma quad_and_lin_bounds {u v : ℤ} (hv : 842 ≤ v) (hvu : v < u)
    (hPeq : P48Z u = 25 * P48Z v) :
    M2_lo * (v * v - 768) < D2 * (u * u - 767) ∧
    D2 * (u * u - 768) < M2_hi * (v * v - 767) ∧
    A_lo * v ^ 2 - 54 * D1 < D1 * u * v ∧
    D1 * u < A_hi * v := by
  have hu_lo_bnd : 842 ≤ u := by omega
  have hM2_lo_pow : M2_lo ^ 24 < 25 * D2 ^ 24 := by dsimp [M2_lo, D2]; norm_num
  have hM2_hi_pow : 25 * D2 ^ 24 < M2_hi ^ 24 := by dsimp [M2_hi, D2]; norm_num
  have hv_lo_pos : 0 < v ^ 2 - 768 := by nlinarith
  have hv_hi_pos : 0 < v ^ 2 - 767 := by nlinarith
  have hu_lo_pos : 0 < u ^ 2 - 768 := by nlinarith
  have hu_hi_pos : 0 < u ^ 2 - 767 := by nlinarith
  have hD2_pos : 0 < D2 := by dsimp [D2]; norm_num
  have hM2_lo_pos : 0 < M2_lo := by dsimp [M2_lo]; norm_num
  have hM2_hi_pos : 0 < M2_hi := by dsimp [M2_hi]; norm_num
  have hquad_lo : M2_lo * (v ^ 2 - 768) < D2 * (u ^ 2 - 767) := by
    have hpow : (M2_lo * (v ^ 2 - 768)) ^ 24 < (D2 * (u ^ 2 - 767)) ^ 24 := by
      rw [mul_pow, mul_pow]
      have h1 : (v ^ 2 - 768) ^ 24 < P48Z v := pow24_lt_P48Z hv
      have h2 : P48Z u < (u ^ 2 - 767) ^ 24 := P48Z_lt_pow24 (by omega)
      have h3 : 25 * (v ^ 2 - 768) ^ 24 < (u ^ 2 - 767) ^ 24 := by linarith only [h1, h2, hPeq]
      have hD2_r_pos : 0 < D2 ^ 24 := pow_pos hD2_pos 24
      have hv_r_pos : 0 < (v ^ 2 - 768) ^ 24 := pow_pos hv_lo_pos 24
      calc M2_lo ^ 24 * (v ^ 2 - 768) ^ 24
          < (25 * D2 ^ 24) * (v ^ 2 - 768) ^ 24 := mul_lt_mul_of_pos_right hM2_lo_pow hv_r_pos
        _ = D2 ^ 24 * (25 * (v ^ 2 - 768) ^ 24) := by ring
        _ < D2 ^ 24 * (u ^ 2 - 767) ^ 24 := mul_lt_mul_of_pos_left h3 hD2_r_pos
    exact lt_of_pow_lt_pow_left₀ 24 (mul_nonneg (le_of_lt hD2_pos) (le_of_lt hu_hi_pos)) hpow
  have hquad_hi : D2 * (u ^ 2 - 768) < M2_hi * (v ^ 2 - 767) := by
    have hpow : (D2 * (u ^ 2 - 768)) ^ 24 < (M2_hi * (v ^ 2 - 767)) ^ 24 := by
      rw [mul_pow, mul_pow]
      have h1 : (u ^ 2 - 768) ^ 24 < P48Z u := pow24_lt_P48Z hu_lo_bnd
      have h2 : P48Z v < (v ^ 2 - 767) ^ 24 := P48Z_lt_pow24 (by omega)
      have h3 : (u ^ 2 - 768) ^ 24 < 25 * (v ^ 2 - 767) ^ 24 := by linarith only [h1, h2, hPeq]
      have hD2_r_pos : 0 < D2 ^ 24 := pow_pos hD2_pos 24
      have hv_r_pos : 0 < (v ^ 2 - 767) ^ 24 := pow_pos hv_hi_pos 24
      calc D2 ^ 24 * (u ^ 2 - 768) ^ 24
          < D2 ^ 24 * (25 * (v ^ 2 - 767) ^ 24) := mul_lt_mul_of_pos_left h3 hD2_r_pos
        _ = (25 * D2 ^ 24) * (v ^ 2 - 767) ^ 24 := by ring
        _ < M2_hi ^ 24 * (v ^ 2 - 767) ^ 24 := mul_lt_mul_of_pos_right hM2_hi_pow hv_r_pos
    exact lt_of_pow_lt_pow_left₀ 24 (mul_nonneg (le_of_lt hM2_hi_pos) (le_of_lt hv_hi_pos)) hpow
  have hlin_hi : D1 * u < A_hi * v := by
    have hc_cmp : 768 * D2 < 767 * M2_hi := by dsimp [D2, M2_hi]; norm_num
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
  have hlin_lo : A_lo * v ^ 2 - 54 * D1 < D1 * u * v := by
    have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
    have hA_lo_pos : 0 < A_lo := by dsimp [A_lo]; norm_num
    have hc4 : 0 < D1 ^ 2 * M2_lo - D2 * A_lo ^ 2 := by dsimp [D1, M2_lo, D2, A_lo]; norm_num
    have hc2 : 0 < (D1 ^ 2 * (767 * D2 - 768 * M2_lo) + 108 * D1 * D2 * A_lo) * 842 ^ 2 - 2916 * D1 ^ 2 * D2 := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hc2_pos : 0 < D1 ^ 2 * (767 * D2 - 768 * M2_lo) + 108 * D1 * D2 * A_lo := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hv_sq_ge : 842 ^ 2 ≤ v ^ 2 := by nlinarith only [hv]
    have hv_sq_pos : 0 < v ^ 2 := by positivity
    have hpoly_pos : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
        (D1 ^ 2 * (767 * D2 - 768 * M2_lo) + 108 * D1 * D2 * A_lo) * v ^ 2 - 2916 * D1 ^ 2 * D2 := by
      have hv4_pos : 0 < v ^ 4 := by positivity
      have h1 : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 := mul_pos hc4 hv4_pos
      have h2 : (D1 ^ 2 * (767 * D2 - 768 * M2_lo) + 108 * D1 * D2 * A_lo) * 842 ^ 2 ≤
          (D1 ^ 2 * (767 * D2 - 768 * M2_lo) + 108 * D1 * D2 * A_lo) * v ^ 2 :=
        mul_le_mul_of_nonneg_left hv_sq_ge (le_of_lt hc2_pos)
      linarith only [h1, h2, hc2]
    have hsq_le : D2 * (A_lo * v ^ 2 - 54 * D1) ^ 2 <
        D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 768) + 767 * D2) := by
      have hid : D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 768) + 767 * D2) -
          D2 * (A_lo * v ^ 2 - 54 * D1) ^ 2 =
          (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
          (D1 ^ 2 * (767 * D2 - 768 * M2_lo) + 108 * D1 * D2 * A_lo) * v ^ 2 - 2916 * D1 ^ 2 * D2 := by
        ring
      linarith only [hid, hpoly_pos]
    have hmul_u2 : M2_lo * (v ^ 2 - 768) + 767 * D2 < D2 * u ^ 2 := by linarith only [hquad_lo]
    have hD1v_sq_pos : 0 < D1 ^ 2 * v ^ 2 := mul_pos (pow_pos hD1_pos 2) hv_sq_pos
    have hsq_lt : D2 * (A_lo * v ^ 2 - 54 * D1) ^ 2 < D2 * (D1 * u * v) ^ 2 := by
      calc D2 * (A_lo * v ^ 2 - 54 * D1) ^ 2
          < D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 768) + 767 * D2) := hsq_le
        _ < D1 ^ 2 * v ^ 2 * (D2 * u ^ 2) := mul_lt_mul_of_pos_left hmul_u2 hD1v_sq_pos
        _ = D2 * (D1 * u * v) ^ 2 := by ring
    have hsq' : (A_lo * v ^ 2 - 54 * D1) ^ 2 < (D1 * u * v) ^ 2 :=
      lt_of_mul_lt_mul_left hsq_lt (le_of_lt hD2_pos)
    have hrhs_pos : 0 < D1 * u * v := mul_pos (mul_pos hD1_pos (by omega)) (by omega)
    nlinarith only [hsq', hrhs_pos]
  refine ⟨?_, ?_, hlin_lo, hlin_hi⟩
  · simpa [sq] using hquad_lo
  · simpa [sq] using hquad_hi

private lemma checkRangeA_sound {pk qk pk1 qk1 B A_lo_w : ℤ} {k : ℕ}
    (h : checkRangeA pk qk pk1 qk1 B A_lo_w k = true) :
    ∀ t < k, checkPair48 ((A_lo_w + (t : ℤ)) * qk + B * qk1) ((A_lo_w + (t : ℤ)) * pk + B * pk1) = true := by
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
    (hv_ge : (842 : ℤ) ≤ ((2 * n + 49 : ℕ) : ℤ))
    (hv_lo : qk ≤ ((2 * n + 49 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 49 : ℕ) : ℤ) ≤ qk1)
    (hmn : n < m)
    (hmid : P48 (2 * m + 49) = 25 * P48 (2 * n + 49)) : False := by
  simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hqk_pos, hqk_lt, hdet_pm, hdet_eq, herr_lo, herr_hi⟩, hRB⟩
  set u : ℤ := ((2 * m + 49 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 49 : ℕ) : ℤ)
  have hPeq : P48Z u = 25 * P48Z v := by
    have hzm : (P48 (2 * m + 49) : ℤ) = P48Z u := P48_cast (by omega)
    have hzn : (P48 (2 * n + 49) : ℤ) = P48Z v := P48_cast (by omega)
    have hmidz : (P48 (2 * m + 49) : ℤ) = 25 * (P48 (2 * n + 49) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  obtain ⟨hquad_lo, hquad_hi, hlin_lo, hlin_hi⟩ :=
    quad_and_lin_bounds (by omega) (by omega) hPeq
  set b : ℤ := qk * u - pk * v
  have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
  have hv_pos : 0 < v := by omega
  have hb_lo : -54 ≤ b := by
    have hmul : qk * (A_lo * v ^ 2 - 54 * D1) < qk * (D1 * u * v) :=
      mul_lt_mul_of_pos_left hlin_lo hqk_pos
    have h1 : (qk * A_lo - D1 * pk) * v ^ 2 - 54 * D1 * qk < (D1 * v) * b := by
      have hrhs : (D1 * v) * b = qk * (D1 * u * v) - D1 * pk * v ^ 2 := by dsimp [b]; ring
      have hlhs : (qk * A_lo - D1 * pk) * v ^ 2 - 54 * D1 * qk =
          qk * (A_lo * v ^ 2 - 54 * D1) - D1 * pk * v ^ 2 := by ring
      linarith only [hmul, hrhs, hlhs]
    have h2 : -(D1 * v) < (qk * A_lo - D1 * pk) * v ^ 2 := by
      by_cases hneg : qk * A_lo - D1 * pk < 0
      · have hle : (qk * A_lo - D1 * pk) * qk1 ≤ (qk * A_lo - D1 * pk) * v := by
          nlinarith only [hneg, hv_hi]
        have hlt : -D1 < (qk * A_lo - D1 * pk) * v := lt_of_lt_of_le herr_lo hle
        nlinarith only [hlt, hv_pos]
      · have hnn : 0 ≤ (qk * A_lo - D1 * pk) * v ^ 2 := by nlinarith only [hneg, hv_pos]
        nlinarith only [hnn, hD1_pos, hv_pos]
    have h3 : -54 * (D1 * v) ≤ -54 * D1 * qk := by nlinarith only [hv_lo, hD1_pos]
    have h4 : (D1 * v) * (-55) < (D1 * v) * b := by linarith only [h1, h2, h3]
    have h5 : -55 < b := lt_of_mul_lt_mul_left h4 (mul_nonneg (le_of_lt hD1_pos) (le_of_lt hv_pos))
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
  have hj_lt : j < 55 := by omega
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
  dsimp only [checkPair48] at hpair
  have hcond1 : ¬ (v < 842 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1) := by omega
  have hcond2 : ¬ ¬ (M2_lo * (v * v - 768) < D2 * (u * u - 767) ∧
      D2 * (u * u - 768) < M2_hi * (v * v - 767)) := not_not.mpr ⟨hquad_lo, hquad_hi⟩
  simp only [hcond1, hcond2, ↓reduceIte, decide_eq_true_eq] at hpair
  have hu_toNat : u.toNat = 2 * m + 49 := by dsimp [u]; omega
  have hv_toNat : v.toNat = 2 * n + 49 := by dsimp [v]; omega
  rw [hu_toNat, hv_toNat] at hpair
  exact hpair hmid

private lemma checkChain_sound {lo hi : ℤ} {ws : List (ℤ × ℤ × ℤ × ℤ × ℤ)} {m n : ℕ}
    (hc : checkChain lo ws hi = true)
    (hv_ge : (842 : ℤ) ≤ ((2 * n + 49 : ℕ) : ℤ))
    (hv_lo : lo ≤ ((2 * n + 49 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 49 : ℕ) : ℤ) < hi)
    (hmn : n < m)
    (hmid : P48 (2 * m + 49) = 25 * P48 (2 * n + 49)) : False := by
  induction ws generalizing lo with
  | nil =>
    simp only [checkChain, decide_eq_true_eq] at hc
    omega
  | cons w rest ih =>
    rcases w with ⟨pk, qk, pk1, qk1, det⟩
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hle : ((2 * n + 49 : ℕ) : ℤ) ≤ qk1
    · exact checkWindow_sound hc.1.2 hv_ge (le_trans hc.1.1 hv_lo) hle hmn hmid
    · exact ih hc.2 (by omega)

/-! ## 3. Exact Square Completion, Modular Divisibility, and Level-1 Asymptotic Bound -/

private lemma P48Z_eq (x : ℤ) : P48Z x = Q48Z x ^ 2 + R48Z x := by
  dsimp only [P48Z, Q48Z, R48Z]
  ring

private lemma Q48Z_shift49 (y : ℤ) :
    Q48Z (49 + y) = y ^ 24 + 1176 * y ^ 23 + 653464 * y ^ 22 + 228191040 * y ^ 21 + 56183584240 * y ^ 20 + 10372650992256 * y ^ 19 + 1490892203562496 * y ^ 18 + 170978653238636544 * y ^ 17 + 15906905170803162880 * y ^ 16 + 1214131569153996810240 * y ^ 15 + 76591648824478746671104 * y ^ 14 + 4010587422666041962020864 * y ^ 13 + 174623373340763414443134976 * y ^ 12 + 6318328066752816844232294400 * y ^ 11 + 189426893717777689373600972800 * y ^ 10 + 4680474817067335471533651394560 * y ^ 9 + 94536843374129861776906088611840 * y ^ 8 + 1542930045937744711006802757550080 * y ^ 7 + 20024665699332649681082013607526400 * y ^ 6 + 202122288820279582713776052161740800 * y ^ 5 + 1537597009120545571286831410031099904 * y ^ 4 + 8415470475196384267112173753570689024 * y ^ 3 + 30776227009346487115078205387839635456 * y ^ 2 + 65758281091930102853208273989129994240 * y + 59450025393305186051648546592962641920 := by
  dsimp only [Q48Z]
  ring

private lemma negR48Z_shift49 (y : ℤ) :
    -R48Z (49 + y) = 170129142707502715751130943636761477120 * y ^ 22 + 183399215838687927579719157240428872335360 * y ^ 21 + 93157327614445781517140603615744979023953920 * y ^ 20 + 29646368650140305910150994028632318296666931200 * y ^ 19 + 6629674045552865395833026106316497687080060583936 * y ^ 18 + 1107520224781663726723240153211155468658197105999872 * y ^ 17 + 143438476076468998727966539910573285310039709307633664 * y ^ 16 + 14752689351647598992024835378372531165151174658629828608 * y ^ 15 + 1224354333877809766365568050369134525015145269410960244736 * y ^ 14 + 82858091610945792565748691262701394353433767558954098884608 * y ^ 13 + 4602077027627007894449474798041518268670288359989129800318976 * y ^ 12 + 210446616947660310991983227665799934868428295172162036749565952 * y ^ 11 + 7925509400916413670197180939444530387467060701836930790052593664 * y ^ 10 + 245208861705285843937223326365837169330854155035156494872632885248 * y ^ 9 + 6199154912752076658537421788418681518911512435476334298832637526016 * y ^ 8 + 126949791798431946730041007160335402083803157484033659163132079112192 * y ^ 7 + 2078968042688146412916721285231008898312002291614742083017023657345024 * y ^ 6 + 26727644651393331547303285511259549609251021869253128290778726224887808 * y ^ 5 + 262653878326485190623532714551069140104734909333342776134462315551522816 * y ^ 4 + 1895707867043930677461743015110082171870934172576359032336789380572119040 * y ^ 3 + 9424169360182212118237744924645671720277824671772313438777010731761008640 * y ^ 2 + 28683697764248243426679419833645503893955003280874924279477515438365081600 * y + 40098916967491007994750178553671736580337049416651775974353142186141286400 := by
  dsimp only [R48Z]
  ring

private lemma Q48Z_pos {v : ℤ} (hv : 49 ≤ v) : 0 < Q48Z v := by
  set y := v - 49
  have hy0 : 0 ≤ y := by omega
  have hsh := Q48Z_shift49 y
  rw [show 49 + y = v by omega] at hsh
  rw [hsh]
  positivity

private lemma R48Z_lt_of_lt {v u : ℤ} (hv : 49 ≤ v) (hvu : v < u) : R48Z u < R48Z v := by
  set xlo := v - 49
  set xhi := u - 49
  have hx0 : 0 ≤ xlo := by omega
  have hlt : xlo < xhi := by omega
  have h1 := negR48Z_shift49 xlo
  have h2 := negR48Z_shift49 xhi
  rw [show 49 + xlo = v by omega] at h1
  rw [show 49 + xhi = u by omega] at h2
  have hneg : -R48Z v < -R48Z u := by
    rw [h1, h2]
    have hpow22 : xlo ^ 22 ≤ xhi ^ 22 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 22
    have hm22 : (170129142707502715751130943636761477120 : ℤ) * xlo ^ 22 ≤ (170129142707502715751130943636761477120 : ℤ) * xhi ^ 22 := by linarith only [hpow22]
    have hpow21 : xlo ^ 21 ≤ xhi ^ 21 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 21
    have hm21 : (183399215838687927579719157240428872335360 : ℤ) * xlo ^ 21 ≤ (183399215838687927579719157240428872335360 : ℤ) * xhi ^ 21 := by linarith only [hpow21]
    have hpow20 : xlo ^ 20 ≤ xhi ^ 20 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 20
    have hm20 : (93157327614445781517140603615744979023953920 : ℤ) * xlo ^ 20 ≤ (93157327614445781517140603615744979023953920 : ℤ) * xhi ^ 20 := by linarith only [hpow20]
    have hpow19 : xlo ^ 19 ≤ xhi ^ 19 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 19
    have hm19 : (29646368650140305910150994028632318296666931200 : ℤ) * xlo ^ 19 ≤ (29646368650140305910150994028632318296666931200 : ℤ) * xhi ^ 19 := by linarith only [hpow19]
    have hpow18 : xlo ^ 18 ≤ xhi ^ 18 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 18
    have hm18 : (6629674045552865395833026106316497687080060583936 : ℤ) * xlo ^ 18 ≤ (6629674045552865395833026106316497687080060583936 : ℤ) * xhi ^ 18 := by linarith only [hpow18]
    have hpow17 : xlo ^ 17 ≤ xhi ^ 17 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 17
    have hm17 : (1107520224781663726723240153211155468658197105999872 : ℤ) * xlo ^ 17 ≤ (1107520224781663726723240153211155468658197105999872 : ℤ) * xhi ^ 17 := by linarith only [hpow17]
    have hpow16 : xlo ^ 16 ≤ xhi ^ 16 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 16
    have hm16 : (143438476076468998727966539910573285310039709307633664 : ℤ) * xlo ^ 16 ≤ (143438476076468998727966539910573285310039709307633664 : ℤ) * xhi ^ 16 := by linarith only [hpow16]
    have hpow15 : xlo ^ 15 ≤ xhi ^ 15 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 15
    have hm15 : (14752689351647598992024835378372531165151174658629828608 : ℤ) * xlo ^ 15 ≤ (14752689351647598992024835378372531165151174658629828608 : ℤ) * xhi ^ 15 := by linarith only [hpow15]
    have hpow14 : xlo ^ 14 ≤ xhi ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 14
    have hm14 : (1224354333877809766365568050369134525015145269410960244736 : ℤ) * xlo ^ 14 ≤ (1224354333877809766365568050369134525015145269410960244736 : ℤ) * xhi ^ 14 := by linarith only [hpow14]
    have hpow13 : xlo ^ 13 ≤ xhi ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 13
    have hm13 : (82858091610945792565748691262701394353433767558954098884608 : ℤ) * xlo ^ 13 ≤ (82858091610945792565748691262701394353433767558954098884608 : ℤ) * xhi ^ 13 := by linarith only [hpow13]
    have hpow12 : xlo ^ 12 ≤ xhi ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 12
    have hm12 : (4602077027627007894449474798041518268670288359989129800318976 : ℤ) * xlo ^ 12 ≤ (4602077027627007894449474798041518268670288359989129800318976 : ℤ) * xhi ^ 12 := by linarith only [hpow12]
    have hpow11 : xlo ^ 11 ≤ xhi ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 11
    have hm11 : (210446616947660310991983227665799934868428295172162036749565952 : ℤ) * xlo ^ 11 ≤ (210446616947660310991983227665799934868428295172162036749565952 : ℤ) * xhi ^ 11 := by linarith only [hpow11]
    have hpow10 : xlo ^ 10 ≤ xhi ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 10
    have hm10 : (7925509400916413670197180939444530387467060701836930790052593664 : ℤ) * xlo ^ 10 ≤ (7925509400916413670197180939444530387467060701836930790052593664 : ℤ) * xhi ^ 10 := by linarith only [hpow10]
    have hpow9 : xlo ^ 9 ≤ xhi ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 9
    have hm9 : (245208861705285843937223326365837169330854155035156494872632885248 : ℤ) * xlo ^ 9 ≤ (245208861705285843937223326365837169330854155035156494872632885248 : ℤ) * xhi ^ 9 := by linarith only [hpow9]
    have hpow8 : xlo ^ 8 ≤ xhi ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 8
    have hm8 : (6199154912752076658537421788418681518911512435476334298832637526016 : ℤ) * xlo ^ 8 ≤ (6199154912752076658537421788418681518911512435476334298832637526016 : ℤ) * xhi ^ 8 := by linarith only [hpow8]
    have hpow7 : xlo ^ 7 ≤ xhi ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 7
    have hm7 : (126949791798431946730041007160335402083803157484033659163132079112192 : ℤ) * xlo ^ 7 ≤ (126949791798431946730041007160335402083803157484033659163132079112192 : ℤ) * xhi ^ 7 := by linarith only [hpow7]
    have hpow6 : xlo ^ 6 ≤ xhi ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 6
    have hm6 : (2078968042688146412916721285231008898312002291614742083017023657345024 : ℤ) * xlo ^ 6 ≤ (2078968042688146412916721285231008898312002291614742083017023657345024 : ℤ) * xhi ^ 6 := by linarith only [hpow6]
    have hpow5 : xlo ^ 5 ≤ xhi ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 5
    have hm5 : (26727644651393331547303285511259549609251021869253128290778726224887808 : ℤ) * xlo ^ 5 ≤ (26727644651393331547303285511259549609251021869253128290778726224887808 : ℤ) * xhi ^ 5 := by linarith only [hpow5]
    have hpow4 : xlo ^ 4 ≤ xhi ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 4
    have hm4 : (262653878326485190623532714551069140104734909333342776134462315551522816 : ℤ) * xlo ^ 4 ≤ (262653878326485190623532714551069140104734909333342776134462315551522816 : ℤ) * xhi ^ 4 := by linarith only [hpow4]
    have hpow3 : xlo ^ 3 ≤ xhi ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 3
    have hm3 : (1895707867043930677461743015110082171870934172576359032336789380572119040 : ℤ) * xlo ^ 3 ≤ (1895707867043930677461743015110082171870934172576359032336789380572119040 : ℤ) * xhi ^ 3 := by linarith only [hpow3]
    have hpow2 : xlo ^ 2 ≤ xhi ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 2
    have hm2 : (9424169360182212118237744924645671720277824671772313438777010731761008640 : ℤ) * xlo ^ 2 ≤ (9424169360182212118237744924645671720277824671772313438777010731761008640 : ℤ) * xhi ^ 2 := by linarith only [hpow2]
    have hlt1 : (28683697764248243426679419833645503893955003280874924279477515438365081600 : ℤ) * xlo < (28683697764248243426679419833645503893955003280874924279477515438365081600 : ℤ) * xhi := by linarith only [hlt]
    linarith only [hm22, hm21, hm20, hm19, hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]
  omega

private lemma negR48_s5_strictMono {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    negR48_s5 a < negR48_s5 b := by
  have hx0 : 0 ≤ a := ha
  dsimp only [negR48_s5]
  have hpow22 : a ^ 22 ≤ b ^ 22 := pow_le_pow_left₀ hx0 (le_of_lt hab) 22
  have hm22 : (170129142707502715751130943636761477120 : ℤ) * a ^ 22 ≤ (170129142707502715751130943636761477120 : ℤ) * b ^ 22 := by linarith only [hpow22]
  have hpow21 : a ^ 21 ≤ b ^ 21 := pow_le_pow_left₀ hx0 (le_of_lt hab) 21
  have hm21 : (1467193726709503420637753257923430978682880 : ℤ) * a ^ 21 ≤ (1467193726709503420637753257923430978682880 : ℤ) * b ^ 21 := by linarith only [hpow21]
  have hpow20 : a ^ 20 ≤ b ^ 20 := pow_le_pow_left₀ hx0 (le_of_lt hab) 20
  have hm20 : (5962068967324530017096998631407678657533050880 : ℤ) * a ^ 20 ≤ (5962068967324530017096998631407678657533050880 : ℤ) * b ^ 20 := by linarith only [hpow20]
  have hpow19 : a ^ 19 ≤ b ^ 19 := pow_le_pow_left₀ hx0 (le_of_lt hab) 19
  have hm19 : (15178940748871836625997308942659746967893468774400 : ℤ) * a ^ 19 ≤ (15178940748871836625997308942659746967893468774400 : ℤ) * b ^ 19 := by linarith only [hpow19]
  have hpow18 : a ^ 18 ≤ b ^ 18 := pow_le_pow_left₀ hx0 (le_of_lt hab) 18
  have hm18 : (27155144890584536661332074931472374526279928151801856 : ℤ) * a ^ 18 ≤ (27155144890584536661332074931472374526279928151801856 : ℤ) * b ^ 18 := by linarith only [hpow18]
  have hpow17 : a ^ 17 ≤ b ^ 17 := pow_le_pow_left₀ hx0 (le_of_lt hab) 17
  have hm17 : (36291222725645556997267133340423142396991802769403805696 : ℤ) * a ^ 17 ≤ (36291222725645556997267133340423142396991802769403805696 : ℤ) * b ^ 17 := by linarith only [hpow17]
  have hpow16 : a ^ 16 ≤ b ^ 16 := pow_le_pow_left₀ hx0 (le_of_lt hab) 16
  have hm16 : (37601535872589889202544060638317323304315049556740319215616 : ℤ) * a ^ 16 ≤ (37601535872589889202544060638317323304315049556740319215616 : ℤ) * b ^ 16 := by linarith only [hpow16]
  have hpow15 : a ^ 15 ≤ b ^ 15 := pow_le_pow_left₀ hx0 (le_of_lt hab) 15
  have hm15 : (30938631979186465521322867563424710478059116237694862324924416 : ℤ) * a ^ 15 ≤ (30938631979186465521322867563424710478059116237694862324924416 : ℤ) * b ^ 15 := by linarith only [hpow15]
  have hpow14 : a ^ 14 ≤ b ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hab) 14
  have hm14 : (20541257120004132057224670143741849659236495456285872793348734976 : ℤ) * a ^ 14 ≤ (20541257120004132057224670143741849659236495456285872793348734976 : ℤ) * b ^ 14 := by linarith only [hpow14]
  have hpow13 : a ^ 13 ≤ b ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hab) 13
  have hm13 : (11121024802437004209334079960253232292549909280242925208579419930624 : ℤ) * a ^ 13 ≤ (11121024802437004209334079960253232292549909280242925208579419930624 : ℤ) * b ^ 13 := by linarith only [hpow13]
  have hpow12 : a ^ 12 ≤ b ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hab) 12
  have hm12 : (4941442581832721848248578545491131453531357478260696851967253072052224 : ℤ) * a ^ 12 ≤ (4941442581832721848248578545491131453531357478260696851967253072052224 : ℤ) * b ^ 12 := by linarith only [hpow12]
  have hpow11 : a ^ 11 ≤ b ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hab) 11
  have hm11 : (1807722674688080758855514562010266275877659181370941274904271812070211584 : ℤ) * a ^ 11 ≤ (1807722674688080758855514562010266275877659181370941274904271812070211584 : ℤ) * b ^ 11 := by linarith only [hpow11]
  have hpow10 : a ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hab) 10
  have hm10 : (544636858897224786289667552100941030723987743866182797892661310509709000704 : ℤ) * a ^ 10 ≤ (544636858897224786289667552100941030723987743866182797892661310509709000704 : ℤ) * b ^ 10 := by linarith only [hpow10]
  have hpow9 : a ^ 9 ≤ b ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hab) 9
  have hm9 : (134804997339339454725393160165069462263965798351578992092153590726947948724224 : ℤ) * a ^ 9 ≤ (134804997339339454725393160165069462263965798351578992092153590726947948724224 : ℤ) * b ^ 9 := by linarith only [hpow9]
  have hpow8 : a ^ 8 ≤ b ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hab) 8
  have hm8 : (27264171635822492267011262231978054327464500662546601979340051611300934832881664 : ℤ) * a ^ 8 ≤ (27264171635822492267011262231978054327464500662546601979340051611300934832881664 : ℤ) * b ^ 8 := by linarith only [hpow8]
  have hpow7 : a ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hab) 7
  have hm7 : (4466648711235782535472253063106907179753019905601226410138525767396141915118239744 : ℤ) * a ^ 7 ≤ (4466648711235782535472253063106907179753019905601226410138525767396141915118239744 : ℤ) * b ^ 7 := by linarith only [hpow7]
  have hpow6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hab) 6
  have hm6 : (585177481397844100404807590976832865785285145183018829613172891291168818353609375744 : ℤ) * a ^ 6 ≤ (585177481397844100404807590976832865785285145183018829613172891291168818353609375744 : ℤ) * b ^ 6 := by linarith only [hpow6]
  have hpow5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hab) 5
  have hm5 : (60185305246253019209742516624666344994595257965883148968702512992580102588531824656384 : ℤ) * a ^ 5 ≤ (60185305246253019209742516624666344994595257965883148968702512992580102588531824656384 : ℤ) * b ^ 5 := by linarith only [hpow5]
  have hpow4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hab) 4
  have hm4 : (4731551634234297200070461151438995313748831162959060840922700605400432813928666516946944 : ℤ) * a ^ 4 ≤ (4731551634234297200070461151438995313748831162959060840922700605400432813928666516946944 : ℤ) * b ^ 4 := by linarith only [hpow4]
  have hpow3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hab) 3
  have hm3 : (273200295795915647153243881276687595945712449155390009416092681880537839151617468667002880 : ℤ) * a ^ 3 ≤ (273200295795915647153243881276687595945712449155390009416092681880537839151617468667002880 : ℤ) * b ^ 3 := by linarith only [hpow3]
  have hpow2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hab) 2
  have hm2 : (10865327518411022386944116941033984463413550673367357737317424104332032750674509807893872640 : ℤ) * a ^ 2 ≤ (10865327518411022386944116941033984463413550673367357737317424104332032750674509807893872640 : ℤ) * b ^ 2 := by linarith only [hpow2]
  have hlt1 : (264560415872361099916618863017970302397909247879632564458002878932903986264959124423625932800 : ℤ) * a < (264560415872361099916618863017970302397909247879632564458002878932903986264959124423625932800 : ℤ) * b := by linarith only [hab]
  linarith only [hm22, hm21, hm20, hm19, hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]

private lemma negR48_s5_eval (u : ℤ) : -8 ^ 22 * R48Z u = negR48_s5 (8 * u - 392) := by
  dsimp only [R48Z, negR48_s5]
  ring

private lemma Q48Z_2adic (a : ℤ) : ∃ m : ℤ, Q48Z (2 * a + 1) = 16777216 * m + 0 := by
  refine ⟨a ^ 24 + 12 * a ^ 23 - 2234 * a ^ 22 - 25080 * a ^ 21 + 2122015 * a ^ 20 + 22101492 * a ^ 19 - 1123048136 * a ^ 18 - 10742358048 * a ^ 17 + 364740659455 * a ^ 16 + 3164306836980 * a ^ 15 - 75524101793954 * a ^ 14 - 584910757998168 * a ^ 13 + 10041110650489681 * a ^ 12 + 67997701489601100 * a ^ 11 - 843291389318138300 * a ^ 10 - 4854095524650811920 * a ^ 9 + 42893190051519659440 * a ^ 8 + 201469900708961175360 * a ^ 7 - 1242907428806394926400 * a ^ 6 - 4455027944500659321600 * a ^ 5 + 9001384928263064623104 * a ^ 4 + 25672959872760274956288 * a ^ 3 - 4483620011507360207118336 * a ^ 2 - 4497234089292679411630080 * a - 2358736459033324734993530880, ?_⟩
  dsimp only [Q48Z]
  ring

private lemma Q48Z_6561_dvd (x : ℤ) : (6561 : ℤ) ∣ Q48Z x := by
  set q := x / 3
  set r := x % 3
  have hx_eq : x = 3 * q + r := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with h | h | h
  · refine ⟨43046721 * q ^ 24 - 44060710428 * q ^ 22 + 19168856853426 * q ^ 20 - 4644856392232140 * q ^ 18 + 690444729295437375 * q ^ 16 - 65409914301786984888 * q ^ 14 + 3977370655871195987964 * q ^ 12 - 152714976132276117875448 * q ^ 10 + 3550584924715528323513295 * q ^ 8 - 46857650705437278701647660 * q ^ 6 + 191597743653769977792942450 * q ^ 4 - 25915712929151638714819170620 * q ^ 2 - 6028677580671229072808113514095, ?_⟩
    rw [hx_eq, h]; dsimp only [Q48Z]; ring
  · refine ⟨43046721 * q ^ 24 + 344373768 * q ^ 23 - 42740610984 * q ^ 22 - 319884966720 * q ^ 21 + 18043612377840 * q ^ 20 + 125286816106368 * q ^ 19 - 4244151640490496 * q ^ 18 - 27064554682724352 * q ^ 17 + 612624247471169280 * q ^ 16 + 3543213594867333120 * q ^ 15 - 56378439892779485184 * q ^ 14 - 291089027468400279552 * q ^ 13 + 3331399527176864403456 * q ^ 12 + 15040003606275929702400 * q ^ 11 - 124348375103295401164800 * q ^ 10 - 477177006455273414983680 * q ^ 9 + 2811048103216392401059840 * q ^ 8 + 8802354275241653058928640 * q ^ 7 - 36202302779669287954022400 * q ^ 6 - 86508062628383765718630400 * q ^ 5 + 116526372870844089509085184 * q ^ 4 + 221564194004440148745388032 * q ^ 3 - 25796523112133562340407771136 * q ^ 2 - 17249901170239270623610142720 * q - 6031554802663807388679961313280, ?_⟩
    rw [hx_eq, h]; dsimp only [Q48Z]; ring
  · refine ⟨43046721 * q ^ 24 + 688747536 * q ^ 23 - 38780312652 * q ^ 22 - 620408474928 * q ^ 21 + 14735644055874 * q ^ 20 + 235720961660016 * q ^ 19 - 3089309274791964 * q ^ 18 - 49415386869822672 * q ^ 17 + 392652421201536687 * q ^ 16 + 6280419045514041504 * q ^ 15 - 31329073571221077912 * q ^ 14 - 501084225259976850912 * q ^ 13 + 1572645870367918994844 * q ^ 12 + 25152967441098400379616 * q ^ 11 - 48501297233929481695128 * q ^ 10 - 775622273550794114901408 * q ^ 9 + 868282549069980357722287 * q ^ 8 + 13908477214472701718596176 * q ^ 7 - 8692364644943316586948636 * q ^ 6 - 133404073448995802047763952 * q ^ 5 - 74431879117207245854961342 * q ^ 4 + 258386008604162377867370928 * q ^ 3 - 25535158818702765359989027916 * q ^ 2 - 34362605145238462362828948624 * q - 6040161806621328602695033820863, ?_⟩
    rw [hx_eq, h]; dsimp only [Q48Z]; ring

private lemma Q48Z_diff_110075314176_dvd (a b : ℤ) :
    (110075314176 : ℤ) ∣ 5 * Q48Z (2 * b + 1) - Q48Z (2 * a + 1) := by
  obtain ⟨ka, hka⟩ := Q48Z_2adic a
  obtain ⟨kb, hkb⟩ := Q48Z_2adic b
  obtain ⟨q6561a, hq6561a⟩ := Q48Z_6561_dvd (2 * a + 1)
  obtain ⟨q6561b, hq6561b⟩ := Q48Z_6561_dvd (2 * b + 1)
  set Z := 5 * Q48Z (2 * b + 1) - Q48Z (2 * a + 1)
  have h_16777216 : Z = 16777216 * (5 * kb - ka + 0) := by linarith only [hka, hkb]
  have h_6561 : Z = 6561 * (5 * q6561b - q6561a) := by linarith only [hq6561a, hq6561b]
  refine ⟨(-1385) * (5 * q6561b - q6561a) + (3541601) * (5 * kb - ka + 0), ?_⟩
  calc Z = ((-1385) * 16777216 + (3541601) * 6561) * Z := by ring
    _ = (-1385) * 16777216 * Z + (3541601) * 6561 * Z := by ring
    _ = (-1385) * 16777216 * (6561 * (5 * q6561b - q6561a)) + (3541601) * 6561 * (16777216 * (5 * kb - ka + 0)) := by
        rw [← h_6561, ← h_16777216]
    _ = 110075314176 * ((-1385) * (5 * q6561b - q6561a) + (3541601) * (5 * kb - ka + 0)) := by ring

private lemma P48Z_prod_scaled5 (u : ℤ) :
    8 ^ 48 * P48Z u =
      ∏ j ∈ Finset.Icc (1 : ℕ) 24, ((8 * u) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2) := by
  have hIcc : Finset.Icc (1 : ℕ) 24 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  dsimp only [P48Z]
  ring

private lemma P48Z_hom65_gt {v : ℤ} (hv : 68011215054410 ≤ v) :
    25 * 8 ^ 48 * P48Z v <
      ∏ j ∈ Finset.Icc (1 : ℕ) 24, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2) := by
  set y := v - 68011215054410
  have hy0 : 0 ≤ y := by omega
  have hprod : (∏ j ∈ Finset.Icc (1 : ℕ) 24, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 8 ^ 48 * P48Z v = 5805166811172676779936435805722325193240705921 * y ^ 48 + 18951189524226645542480158344624996537924571723638279559757280 * y ^ 47 + 30288995517322917537192164377500602302040258536180791791159439945638003249824 * y ^ 46 + 31586534614630877698917396370121387850213153253868483552105986614455318306757634397095424640 * y ^ 45 + 24167684233116293818520726435749435534684076847635990648596971198461163365509053973530519650125585941554496 * y ^ 44 + 14464327413760805486562286400038506431193312260519537284530313693256964807240779327177556247499992917880637157889246563840 * y ^ 43 + 7050111456875236444901197571499402955901018599112359526785860610626894763052333402574711336158234435280913693513723854064181628823975424 * y ^ 42 + 2876919878706608990391555653627222825961262701907149520393492521869358050785270037904765473895663067867970367460549748676758279747143395464035808225280 * y ^ 41 + 1002771934895739372405258038081630410470072205569931295630785099507483106862100970524051164380206601975653155305073211641728341077622417621203731080504496233750053376 * y ^ 40 + 303109945398759795636872219233851390223151289615025415068281481554458488069826422864400645181093897572068263518766495297685632723627042254100280288943391422312858804751292496486400 * y ^ 39 + 80398015158417548761891403783412223118120774921989451364446060912211692735966162595119596635655437640138031375865821190502576653249853847456037879822281379960150047180471570907649076366285266944 * y ^ 38 + 18889339505245485180793108405062555739623379616124275201432590306930116307809854122259918140418854535356165481086271574366294596750025836848138901068194767020517259961753467692558866399309968353790794318315520 * y ^ 37 + 3961118038258290955579475727604319691339222182829608349586794658241277863926761152150304632978491574924341019943380531901007968729181139059939592687840425363631298697737061629907952792169837591411777451676777037265784815616 * y ^ 36 + 746032017477841710020597839571804917112507400430957495739331384155060138381565617609698828733057752392212095005696994770637774419124541576995540330654258186798333335133169793054718207254353694484902115149550530528335468466878462021468160 * y ^ 35 + 126846359945402130867869749361286782090190579090986246111035875394174044364362085733501429499698567885786586970218340950677453382508370766185440608150599818350976461732410078905174343101233195470020265324070677175264163998205548073259450015268425826304 * y ^ 34 + 19554476814262577531362219650021096443091654497402971478677508355361643047512358715972029484851689338996439517086992218935716630698918607124080676697677686904140980125328321418186013853007867055558968335092422152873621706825189698613256870007902368859864076855541760 * y ^ 33 + 2742967688775778015207573402522506583727564703102380396907072256608242898499222398130314970531194096456967682186871656478869029548052954060289254193909774733609210336220264381312197316067078051540046270142732049212456216017320455215690762132094754555895895356783215022156647694336 * y ^ 32 + 351157770105651571446297633881099983123642302009088987856148129435757174228978957400440458369694226349499895685402936472313259723994663316355637398277483492273599169609285627913531324727782363122044261046745343074092010155439137713149716060830066612148756009012455065825484261589034181926584320 * y ^ 31 + 41131259180064367576515878730137255836540614703947866620057425945644652341242920693892035180961578012151658376292938924172259259709032563349466239083085612104274327841521288567540532240425770873275718260444899909774675123411876795306014091915643994462423170698205989035035079210671914423145955558859193974784 * y ^ 30 + 4416926705611631414325398656050191330376220494544366478993736164821159748739089453063360908039731953971561723933654659984132524719835097666477782013610269866565755824020215869191310943265204101819515036070037700849505112606705292276212712223356877519063149396796292869905921359306895109404689379155301072195204796330803200 * y ^ 29 + 435580800479633061375513045654300901878751770720461970540840612852635719600675507457649337470857828073737549197005927485278160449145032400018095280448751075352089206004559785086671379414828280702683725057701183400248558950866917827927789529099642614267326102428051026053065552115902188039263695697857160150052750713083793766963325435904 * y ^ 28 + 39499172659989838149886728989137872446893915014909261110788724806430301238259837333578418972624316993016470341366514303076191610588092283223646454711001027177403795771545069594929974221733148010778005534615578663550985059257913047141613600082037439689607196377430977834815045242121557108339571329424795554994903500486909062550972970213046937892945920 * y ^ 27 + 3296929164033895483897467193844275047125065992687034882391851772826787287923022021661552240838952291833490626470062122883020303020873343087536870360776306343189804490474637690559898838415531380601798399287924418327738719159111274715201774633306068862816157844038348841785605110674265196415695847137493171636857018409694529316627296876832026400985472487372122750976 * y ^ 26 + 253475309489169637839437473813472366741388145572059577380879487734488101711405998003677424319480664320001313482049640359392334171471278828972506810041897356360958576066280895528054100008382748805759357217393039077967363545198130432997245018233153596463640710785332918971756947795335315294881301492308983522470783567051650207417264212968078711322842894897902509870530447970140160 * y ^ 25 + 17957462275678174999870662945209076638346296141876748610605886770028824074246279804734869267648298175437141476861981934160840563060076911376434255117646922947315904567226601271304520652864678618258082569104918965259143561946418221054310545820337720420340358580838239712148879830420939985924691835760667236466336848637079443471260053940443597566617658288411666506815219624820603643879336443904 * y ^ 24 + 1172456475516099027017738929736291757114366935009289013455456044999606502191673084711172027101802119343653872396310658613523724648587998659443184137422357015715688868937377909927465778026696408300107371066584560225837660954830928343667217891777106639785456422249936751127124628655237871420868238109404686984394864869063696717662587186517785970153286984992176296607733682649758326828513054676276359840399360 * y ^ 23 + 70539398402307810983629979134440436967143263264609441531931075839848467140674352291350453986639126368604458491579422021076048951505074043990709069573758813832217987613847193295572967932443837588251264739942199808889922476040238588730697016477041683205687037977959870756203987013695648470616522591032001239251685767529647014557770940710649793260714854678963811061015600080634011035620853625606816854452263583315107250176 * y ^ 22 + 3909049788150272493083145490835038356644279710453334338264687632812671625916624564873078507547516129771265396478225631929041375389068044852731201676279975024903017173525485911500773463154599993273610762032087543955627189031160698372460440800402661513032256822119190563692623620255201361575707766647059345447728552909818038489264190121184472573095910083633750582404721479247209418330718318686138554801606993540753886959726818251243520 * y ^ 21 + 199394419350213025356690095764226336072265177928090146448329532416990400314693079078507049367567277325948547538927756972835412755510337781142271923089874844914566472947415111830142193278332672221168172068907619749300582850052575143256288045647025908400980391559637820710064963429919523278490106803675589558714310278137843358445192889302854908111011955532802599271674584288131042184764718161836164275923968421873362100364125264339760906438206029824 * y ^ 20 + 9352452920742447393227166530119760496568371709314015220151731123814301249513995137864267756924186202069520985805273569151158168382661108419059026509985955688880114293785529488982962032347783804068496773507827844509566447612193566807246387740295735568624690810043945489775100004333241894812813293428411895126264219064028557323041761327583525614199198147744411440950234923513434321921357061701523493548987758425164831525491094435060060328112067410516599688396800 * y ^ 19 + 402845401689944358046220623514903847651806625167831492788386380586499869501440974148562961372115585365100129028659998396180646495068818616853061025046528485605202939464369776087104275823100142219109792563473825629769794881549707467342503252421934983474561177907269278632514436492203612696576676661204387269358972769373222601833203117337299807395129373198123998119226952440193611223865507713654188750245552406381616498283191706871830402973267181228442119884474692187881209856 * y ^ 18 + 15908519176266766865265499964437796086568654132180417769930764804471909032382748015038229121009877328631636302272273006796190846612774792770018905372471161759034567245890405882818916451804603566386982398109766868371691978567480074129402960348929498475192064198863042727943136608962809322918856258208753109097407305192703912387230335780992719102842494614126680341449194308207443017768962113443372219638062496261972562204957955958161186098731774958333309936646082817083493354028110478049280 * y ^ 17 + 574790038162588644348596404683810808231270948229996761427033699611854415629949267380193598359548038147809158869174051361334342790167602731067731697081801814852440163965007442372232876586668166872269536084655970238893631384047717663290993656793237200645144456621564132885143399767472843374907464863548854924402044872258467031022681965483293147823010651766870346778329459897639668013185235267946432995197096740446632782285151070119470566889375584148711395679248532822505841440934154028441548418013200384 * y ^ 16 + 18953778858961622896376906552744235580997489475503671915373675170545154673075278334151659365897627069030137304849514307997523199266338274622622787020623625595014828566726153824001084707304600007245895234759208851276470854232612636055901962592559349441601863527580685049253274076852404552685896926555421839199699826211788101469797509223156672860446045915866860058277874833765879680053085905872166608199212765382215576604636039115099220144404902655570855703926068533322738361433401718516833236823821121845770363863040 * y ^ 15 + 568707145619368552619344543556161326296711452335172564714462338797903837538063154307610044467678571180344030826482270308311313437296956240654967996428331979345381451531373166266608950267714153139346196859278176810707228633966693990785565825637343255576324059654619135334410036322936612734072170623603315945568260700410721016813993663298876510150849681202402360334017495245049801043654061593679411564009111576784237520280825132075489783110976453043628380687504710366710937139565570243292817734681959900066519175176738004529053696 * y ^ 14 + 15471385593479415435833157713366055961912391191352161433183192092741231317765429700422767625538928943728723798159586637778254895354882979283898181201762908115481679679289229728477252455480267538985678520773851319899893041329942631087518221492984239071837076869349167863520576813072104159795932642470395136334358896281987323061250580290584940777930692620656306693495758068404010308641309235030608962209535139051954239122621798235639159822426585432787353368902015888396873943394963375845499800918918183154574649333246507182032971358371095511040 * y ^ 13 + 379971125728938326346827009232875372759516667817867135998153862925671464158057873248753483341042709533151347933759617212910839967653455450414876671210351774959971115532823975576489782377729427101007202249777105025973972911546778829095733522347248780140744293951845399907485734128864030120796218011267437557368314780389129400510654914297088312743128767332129064629858100206859895403334123904682900041774558278545224614154104326928344360474330096270897231471221847510143405831296846588858181852697923494351626387965328831284339289214486889318216368195108864 * y ^ 12 + 8381285820459595195402945329685138124631624706886751215969276315948394986848425196156756315694406621432172930442521243354795816529549690212481695270211272439356503953507658088687239050738565119303624247366580533153676317474218127221541258186447848675679019205723013349147898639922700527084080417361862729446726947345106907995650822875068129110042476525907041289970234134832460037493530666675014631689674950840485940474708079309848263959245129720888643293859983597916049391906108419690852997661127065096993177570020877355043695437669341401723762092012286604831757434880 * y ^ 11 + 165006204106455304750683044225917168987551895092624487155751884757740375473071645720905694004080321034462985511187150373216180860714214252517926041593390365304852582938770150351443495279789417206415502029500506755050929258079822713660039051833202405849351052072857415806331064530607981110221649302667266770385284092533734135628497616624920915312122703649489553950358657549112655561274132729407951072913901841811750843539043564742903641198798855695928938118590888545711015922605814456743029503587611353876299062514201354400759017552795891897782665832847231144907802893028189605462016 * y ^ 10 + 2877505751998974919159348176857002108235931491423041391071690256797230827897753461092419545082341020880493774342747333128363214840530919061936190630321021448556295960501088200366916255018729543514858874060833460662970048633713118674581739429013297957920849147474756585771884194721661164184792156337197768543455678602950481140653758067008737179234314795582804055240214013447851292303843824328679631743360196688096238047157112954456701401627153645598409041692457649520275569760907214136319729500532100021866434236800291904409699298456173578853987224999045929005953586423839471369691791072270745600 * y ^ 9 + 44033099066888411468884106861131911054609964860323487962818856630686891535728316467301430670302476193944596489902991244098222674162642597236221924080125122377754064183177107727226435936696337830494807216000436942436735512800643965717332710891275170327140520472911173871426590825294365361901576092121683981955030352213428633085617076580838028242815017323251915426741175387571008816158667303651081770659839188591822584412018141915591762886883507701250554873813901900605639941812726706881078029007480718548643278129487776559512671401910827238114029273747791002014355096550131251050224235639962379647973326848000 * y ^ 8 + 584340403931763522663051891540755980804789351436774915566261536126211376758500729067234287111530319937445389139104930594264299771819230895970984376517526202437724687568813553950277489035094720650553225012278288095573894980647350464993505297383594712326386794179913903704214113151497462335404694902951141769386492173566820462952256187084497169213679215080330021766812071384865085564398882254738788889965085025666379830161697275530856691664279629192154517536554731289426158263335693049936978501185350176829109659894114367230236142142623514720314831170550406791810981396292434764521434424204123278258214905010479274393600000 * y ^ 7 + 6623616812797329274486907264950531424945596704314855428442951874328150427823390581872298362619009288582427040866219400008405645650141761619364692823542066380476449486798240624505473789317018481582202585011710081440684841673366411603769275133046897814988373763774212459182886040238272410218599827072296137248773591044278660909538170987499659153401918195846338591854028270506441836223019452965207114373271115021432414757791910325896628211720254619223224069698459862800839330977870285200585918870889123412709174983315858768000935640656408238305049784861196846758710456258910954620132985478748851342396798340029309390212672067710484480000 * y ^ 6 + 62857706161836963278682655683523415660183291460980819713599761290045068050183259252791923287805234066377766495430142963467960876936737739245504808788176548325665250606854397787400646773095689967007365757865078562090557636254938354092992940796936449641997204114125266688789184231601238214594859380848021855843633523278467173746357674260185281835799021711483941708963239605875324545196581231673077680438656749115952962520268020474016822070793645492937105397554734296844804781054645876662346490389590618006345395696973641264657196782512748572934392070919498590707896060743312722351065636755831268575127954446601794946656158633837339425191755776000000 * y ^ 5 + 485798746772682533722629509620378793894109199513690752906593693014969167022604426688614177689034391559582595235258904179959672803689740587856765434246896618718270208331935717096558332687733334996248695819174603196989087036001799644801227468844715965409632399270617112276428333201695124958376010098435625471169224742883139249012491432736306667648390895120214187803937377041868477257694084178872817564251563778583970880043548266785774508658692738754935256225767953889183696681782749613782107718671910552211416957933572534109946673215808284528003509840942687069026026440138309656035767334397141250034731556877033712954618788667437867507763019696853819064320000000 * y ^ 4 + 2936867825770646910191658546795590954984304551513465878878739481679236063371254174627481637209180612868752370861505299854536810985851608250258972680291050734039986275295741859759296523305064929689591508076346334930990316539425102591504708419299197720658326918410979166587887880462111945584349292831626562679050897257528092888231063354063784272068723372566549350844352136706960299677668074139102129967541837095792786866063898127205596926186766591474557340130771334527540186469599772804247041272687501033897219141315617274353921603671859341857963766960006949276212310946415660385285991101851706336028171334608290101850088509635999064693119736037455225921096634073088000000000 * y ^ 3 + 13026518431621629528150747037718748138617391086369746792647486498466656433240053586520084203196320953262775180762646572335138274703063211240183788188014574810636015880304418343083813639769408045685782555075567604495639106323540115643626194900491607686798236294376019345414870507491159672838805951547948979999430341061360914603340062501688654918973378587487193285715378922780138632419595221423331740472386397361455765476744137161907234772767399098155850949569827899822945109680368710108558683086440580523395651520485245247259936796856645585468678233709091034308369595080287687070762540731284595236958335121199830775145582180899693076126479168744254445279132290528346922081163673600000000 * y ^ 2 + 37699972189925715419316670681543549948934012923287687708396087729769003147941183978150230899559796467528566819198371338256880164756037228467960462909934403727310894265566950624844947216719488878332828934563309954990854785529990424236231253052846022742590148851678312839777769910404802352605918329370237827772218010866930923659198890786702169292611709903293057841318726784838077881780162797962095027988598615316367581869770923224741961215930766816215950099462598646434095069362764794844199437032364165541539300595792932352155675691418196006000615896987381694176254959240888316916872986264354982589768337088893829074948873093921432348050349089644406771387070336414534260301532914323952762880000000000 * y + 53417102419881544838871231065109301899822774477998049833465445068616719035631801433672024825846631123596443262702373189875783523906880478260792525519451224446979249911483221922762833908846147394561928414958222729719998194799490435407080490949864467193197152561958673637658119308137848401165064397098982890488553739355688743414852912408353486989167532846295342053713344471878769959107490884257424598988349732012413227346258019647514794406422481737340637872682492256092719642453145602173982846387633749568107973791529545929437328838054003006904422104701088669706166108172157245718955463865324281324418096009295246447844080514809808405421525320539557420744076855307807628717430485321483179659521687552000000000000 := by
    have hIcc : Finset.Icc (1 : ℕ) 24 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} := by decide
    rw [hIcc]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have hv_eq : v = 68011215054410 + y := by omega
    rw [hv_eq]
    dsimp only [P48Z]
    ring
  have hpos : 0 < (∏ j ∈ Finset.Icc (1 : ℕ) 24, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 8 ^ 48 * P48Z v := by
    rw [hprod]
    positivity
  omega

private lemma negR48_s5_upper65 {v : ℤ} (hv : 68011215054410 ≤ v) :
    negR48_s5 (9 * v - 392) < 25 * 8 ^ 22 * (-R48Z v) := by
  set y := v - 68011215054410
  have hy0 : 0 ≤ y := by omega
  have hdiff : 25 * 8 ^ 22 * (-R48Z v) - negR48_s5 (9 * v - 392) =
      146294646148699437055835173593387435072785954397574429409280 * y ^ 22 + 218892886091616243780550406052664118845499923788126103068235575145896345600 * y ^ 21 + 156315297073502531847710794957516295378720680931643399707137011900738943077121241854771200 * y ^ 20 + 70874621903733112068721858114584624104791263533705889791755977850305097053637943488312010029337149440000 * y ^ 19 + 22896278472925253285208513988520380386390867901274892335120683927588865442049938388808028942388474806536851172647501824 * y ^ 18 + 5605933389003999330557887961582782883715708826829938371360233217396917410634852149197386414206873684304296219456116606388336192389120 * y ^ 17 + 1080254633684037331740719165467723580195589429534500783890621032370915732810686361740628721221806407797120129190661318855457645402707039356574498816 * y ^ 16 + 167930126182875336356097926910077253932570062468396443691792772729285253244718201773752725220661899385099309918483445174537674274702662354347914131446166412328960 * y ^ 15 + 21414622361133266221354010744636276846146480736829939933351748938586983915140129227520238576094397472414708121351694829543149378085344531337776718192192688921880527524272799744 * y ^ 14 + 2265564757107573934914231766245131394364149824846032759063034446128035275795317057941495481759715422012371379883124591512233542248720671425325630869095218598109980806271478787447741543874560 * y ^ 13 + 200308955489935977685092182536031722783489848832876550802125662976303418798466612313310337595930644591050438089689912983333884670565179261286700869202328463671196287103717354458271307043237755258683785216 * y ^ 12 + 14861733217254846963036460527491460007179222292682401381450017200125835770603637946982607871904171253783615878605599473066102370648159966973009523012767894770325985585099560352739620133482074385917273828033596982558720 * y ^ 11 + 926534156093322343367172076720700932676143357181453965435572554178322889123795286630233752055760873638041082272346620606711884652172953991439559266460419365874755423411153889511352227952477664685515880853787465785999532010487414784 * y ^ 10 + 48472856727168637993912481965254613626076755649861687151409837359016985995492423898855196910295234402053402743932255064266890531523410210373786748549246244320065047108196733020353307238416478092524752061978236683501628921955321381086774584934400 * y ^ 9 + 2119305782039831173534111549715129398837587316643786705167880936377066169726078398783330947584792992804172904375371431274101420836298701299180808022980622709862709476290311183931498883810005202190776485035877917972097778476444884817474215430847663770802585600 * y ^ 8 + 76872832697794946190782916293067914015142462478330841529162797193497143253168369546900914895193258465036894806794974072363922893324937550106264213739033994021453978264457444856603505940660103365708666061712710847647721942119413126924310870933143725703220293338878967808000 * y ^ 7 + 2287343955947493160542033263954818928397209350153852897447723397983037857898856508204229313109757409687200622007376180386301763812823376354142494520402791819226824901985058097528371449350993324889073441702037566214372265750518989622866478236749924601497285469251209612464342056724070400 * y ^ 6 + 54905308832241130833796525874226539717447013503315526602521794297170510899997639600891776552374192844982217402486718905368703945705536419858060065577100138649404624043208066166644770572433115215790623830900865552234483718965332736828223981669466928469790203157563882918929875425838359283062800384000 * y ^ 5 + 1037271324060652315150751165470440347849352784193345334812507035566488155842870586742577579907910871337733880126036014749284908138623515931227699799989541983553786654456032505477218764257990860520555664028684844578422150247276109788001743183979966052081447377042488266035865111975153287626658949048863998502502400 * y ^ 4 + 14851806966412974818548542522690305800599545884643331232436812162250010461369233835110947826019604330072951608312508791908556851003310321590390163072599321169247942632024343547525611053026834206407897817747743162705887847928176128294817601049941590699968419343360549278100000399355678439559644767550213253753695701708046336000 * y ^ 3 + 151513415630894613932463107396787900866514256208013732149978221996076687117322583160328257918475980369488163059711053450304665282799358242518481395113152426340082614348252519529384738583764963700331821707628985432012977691600053901541071776458331912137491255033622151299524479350999655581439118336739591829031831417595753108677602364620800 * y ^ 2 + 981391570866759921426639822011319466988897420265387678968334674050533641644718712607002556744201004016289844537740464110941104625691624824692308929700131830798738067241034039173870760095010536172612339846753149047891534524214278010708754024974301697354069081002865392708184018181659903381236895471440078621293085706089893898972817286126483072352256000 * y + 3033892417218384579108668340704322794448690099250942729729085200465667404615194493667590702422709280111000727303883227815715355128136409677421387020629890576552327985931838155688288286462468605006682144745550824105560920800495385049268212403512460661526489895348512749928236297885361446532683211953512063829242190806559489508583454038883591167290041576708269670400 := by
    have hv_eq : v = 68011215054410 + y := by omega
    rw [hv_eq]
    dsimp only [R48Z, negR48_s5]
    ring
  have hpos : 0 < 25 * 8 ^ 22 * (-R48Z v) - negR48_s5 (9 * v - 392) := by
    rw [hdiff]
    positivity
  omega

private lemma thresh_48_pos {v : ℤ} (hv : 68011215054410 ≤ v) :
    0 < 110075314176 * (10 * Q48Z v - 110075314176) + 24 * R48Z v := by
  set y := v - 68011215054410
  have hy0 : 0 ≤ y := by omega
  have heq : 110075314176 * (10 * Q48Z v - 110075314176) + 24 * R48Z v =
      1100753141760 * y ^ 24 + 1796725407505363604235878400 * y ^ 23 + 1401187898536071797199095655463976435712000 * y ^ 22 + 694768054880620480962339810156954320233910075821916160000 * y ^ 21 + 245891714426442507441813328440831819812582971431689962322993758139842560 * y ^ 20 + 66102329729188682396329755696428551801796047987143010222834706996591170118108577792000 * y ^ 19 + 14023370044568841155391093833922539990450479000069342487048201380929345285188491819740024159533531136 * y ^ 18 + 2407787347060230984632923878997848982300082910161422267198612262047368304614404700884149006775524625353507791175680 * y ^ 17 + 340445148047850337642339755608547053860195451553176108640305836924196689265655287390897610165798534860007320294759430108789866496 * y ^ 16 + 40121279423993858979739568102997252422486478676299431621966869887911735890533042671754213034964050292797621321333917229678707299451062200565760 * y ^ 15 + 3973508558671881052033892974862368561387372308386218326924807113740253215682206235906557321256739950336662817308210617724899994215727913850517633565548609536 * y ^ 14 + 332449065070298684545433877042482815389380772281821920327693312888311323890562250580071390944666505072002776089427769849861134692298779798508012233507988054171655486832640 * y ^ 13 + 23562679488874084848793008809887563499644074999822106741114327435991932073986372166849777099043033879626716373476400828148934203122358545103054163514801255379680188521266796374341451776 * y ^ 12 + 1415440951922910840162368096009947904907745549620647347959149846146006086733819602111801633780106274269314693309749938867038781554223381779930402086363718737689927252846653326925582911030222043217920 * y ^ 11 + 71943222241867372735972461179587128720980966853094406075488615504493167913292900155630298063340319223125410537821706643054985898734214485592181142521674996448131714280767447692647371459232655782518464636398862336 * y ^ 10 + 3081579615296427849655296717368453241873734014414872721342773618309753953816884426078000195819853842827828384350580749345579311652150228109232057792876457165590640258565715498137056218057957601857653925485216803963595757977600 * y ^ 9 + 110496103581466939375363693723137600996263280194689556854102622396644324490830130682903568439598066675795109476027297296841813235104787559431034498825791594539141740219928352286499560649694738434931075861455006311749222803700235396500684800 * y ^ 8 + 3284043289844245800647014331000512749270600112452057928737978858003337184122849573137964523870258666687547026895486108693525603074653515844837794372812685489819250315676041167643717521202671056089586741855441555247285187736256580381685808735404949504000 * y ^ 7 + 79765688097134488239339087913674232752090632971599618723798396476326845124722595296413687532743194339628270480877346191033749850525664390781486936805798048886963600554937947454184629123985455406181223301348801032283393363413076433236423030221524094195144330523443200 * y ^ 6 + 1551839050835180448176225611638395343407165381271055215610212126991859074042386793120191236628981752882805279020543866435157700835155798374473834884280046696285096292434147792895412856149618760783099190154039439227586819529443091744588701708817833198650277438889087855778332672000 * y ^ 5 + 23490579349796690069533520518348240509942877757069292569821605071137273702285240455522241351187455973972560466330297102175175525042286899528236979148756559216192691370911253513339523269311970247176834867014839096809812904301598966493659491214664259101053699253339826882939438350227843999334400 * y ^ 4 + 264831442495535998953994015071945058256752611347893507472652902167619874445853810581663572635963486741756800975426379097024344204004496802831141634162206501039874987835721170878718275387445965579341853549116166658039316738770358188839593854655070805478380343362322591133294257261000954831901906557730816000 * y ^ 3 + 2071682403310948084915752953784013908751951761964092541898923917724968791245880811173577583616529283616891892680639239573215473621903531077427814283462010904655332523495342831569145298657016137705589429410744379439801594568251718490364938396370443368281222458944939844667597855799455456012077029621477489079650510438400 * y ^ 2 + 9870164554758185847284269150717442575838929483183863333120543126571004856928369140527774652592270230981554569106674219919615419504217523323738113244081731707305651893745672494267735514496757581679652071827071782743517979017118834061653243218893207478489644140971707701065142380833356273853450598296898842015792907977823761727488000 * y + 20913722999364166355296319459752578768885670960942833984227686525609037364466087674375826999673710185142817421167847110797961989655111340946245992634368914049819098306975291354440335189279499942163926934153300649325879670931593761298686205948030344320888776700472602845901737847485829108759029948275516086436407397985334889012211674500221108224 := by
    have hv_eq : v = 68011215054410 + y := by omega
    rw [hv_eq]
    dsimp only [Q48Z, R48Z]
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

private lemma asymp48_excl {m n : ℕ} (hmn : n < m) (hv_ge : (68011215054410 : ℤ) ≤ ((2 * n + 49 : ℕ) : ℤ))
    (hmid : P48 (2 * m + 49) = 25 * P48 (2 * n + 49)) : False := by
  set u : ℤ := ((2 * m + 49 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 49 : ℕ) : ℤ)
  have hv49 : 49 ≤ v := by omega
  have hvu : v < u := by omega
  have hPeq : P48Z u = 25 * P48Z v := by
    have hzm : (P48 (2 * m + 49) : ℤ) = P48Z u := P48_cast (by omega)
    have hzn : (P48 (2 * n + 49) : ℤ) = P48Z v := P48_cast (by omega)
    have hmidz : (P48 (2 * m + 49) : ℤ) = 25 * (P48 (2 * n + 49) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  have hu65 : 8 * u < 9 * v := by
    by_contra hge
    have h65 : 9 * v ≤ 8 * u := by omega
    have hprod_le : (∏ j ∈ Finset.Icc (1 : ℕ) 24, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2)) ≤
        ∏ j ∈ Finset.Icc (1 : ℕ) 24, ((8 * u) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2) := by
      refine finset_prod_le_prod_int ?_ ?_
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have h2j : 2 * (j : ℤ) - 1 ≤ 47 := by omega
        have h1 : 0 ≤ 2 * (j : ℤ) - 1 := by omega
        have hsq : (2 * (j : ℤ) - 1) ^ 2 ≤ 2209 := by nlinarith
        nlinarith
      · intro j _
        have hsq : (9 * v) ^ 2 ≤ (8 * u) ^ 2 := by nlinarith
        omega
    have hgt := P48Z_hom65_gt hv_ge
    rw [← P48Z_prod_scaled5 u] at hprod_le
    linarith only [hPeq, hgt, hprod_le]
  have hR_bound : 25 * R48Z v < R48Z u := by
    have hs5_lt : negR48_s5 (8 * u - 392) < negR48_s5 (9 * v - 392) :=
      negR48_s5_strictMono (by omega) (by omega)
    have hup65 := negR48_s5_upper65 hv_ge
    rw [← negR48_s5_eval u] at hs5_lt
    linarith only [hs5_lt, hup65]
  have hQu_lt_5Qv : Q48Z u < 5 * Q48Z v := by
    have hsq_eq : Q48Z u ^ 2 + R48Z u = 25 * Q48Z v ^ 2 + 25 * R48Z v := by
      linarith only [P48Z_eq u, P48Z_eq v, hPeq]
    have hsq_lt : Q48Z u ^ 2 < (5 * Q48Z v) ^ 2 := by linarith only [hsq_eq, hR_bound]
    have hQv_pos := Q48Z_pos hv49
    nlinarith only [hsq_lt, hQv_pos]
  obtain ⟨d, hd⟩ := Q48Z_diff_110075314176_dvd ((m : ℤ) + 24) ((n : ℤ) + 24)
  have hu_eq : 2 * ((m : ℤ) + 24) + 1 = u := by dsimp [u]; ring
  have hv_eq : 2 * ((n : ℤ) + 24) + 1 = v := by dsimp [v]; ring
  rw [hu_eq, hv_eq] at hd
  have hd_pos : 1 ≤ d := by nlinarith only [hd, hQu_lt_5Qv]
  have hQu_le : Q48Z u ≤ 5 * Q48Z v - 110075314176 := by nlinarith only [hd, hd_pos]
  have hQu_nonneg : 0 ≤ Q48Z u := le_of_lt (Q48Z_pos (by omega))
  have hsq_le : Q48Z u ^ 2 ≤ (5 * Q48Z v - 110075314176) ^ 2 := by nlinarith only [hQu_le, hQu_nonneg]
  have hRu_lt : R48Z u < R48Z v := R48Z_lt_of_lt hv49 hvu
  have hsq_eq : Q48Z u ^ 2 + R48Z u = 25 * Q48Z v ^ 2 + 25 * R48Z v := by
    linarith only [P48Z_eq u, P48Z_eq v, hPeq]
  have hneg_t : 110075314176 * (10 * Q48Z v - 110075314176) + 24 * R48Z v < 0 := by
    linarith only [hsq_le, hRu_lt, hsq_eq]
  exact absurd (thresh_48_pos hv_ge) (not_lt.mpr (le_of_lt hneg_t))

/-! ## 4. Main Theorems -/

/-- No integers `m ≥ n + 48` satisfy `∏_{i=1}^{48} (m + i) = 25 * ∏_{i=1}^{48} (n + i)`. -/
theorem no_sol_twenty_five_forty_eight_Icc :
    ¬ ∃ (m n : ℕ), m ≥ n + 48 ∧
      (∏ i ∈ Finset.Icc 1 48, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 48, (n + i)) := by
  rintro ⟨m, n, hmn, heq⟩
  have hmid : P48 (2 * m + 49) = 25 * P48 (2 * n + 49) := by
    have hm := prod48_midpoint m
    have hn := prod48_midpoint n
    have hmul : 2 ^ 48 * (∏ i ∈ Finset.Icc 1 48, (m + i)) =
        25 * (2 ^ 48 * (∏ i ∈ Finset.Icc 1 48, (n + i))) := by
      calc 2 ^ 48 * (∏ i ∈ Finset.Icc 1 48, (m + i))
          = 2 ^ 48 * (25 * (∏ i ∈ Finset.Icc 1 48, (n + i))) := by rw [heq]
        _ = 25 * (2 ^ 48 * (∏ i ∈ Finset.Icc 1 48, (n + i))) := by ring
    linarith only [hm, hn, hmul]
  by_cases hn_base : n < 677
  · exact base48_excl n hn_base m hmn hmid
  · by_cases hv_cut : ((2 * n + 49 : ℕ) : ℤ) < 68011215054410
    · exact checkChain_sound cf_chain48_ok (by omega) (by omega) hv_cut (by omega) hmid
    · exact asymp48_excl (by omega) (by omega) hmid

/-- Official `Finset.range 48` formulation matching Erdős #686 (`N = 25`, `k = 48`). -/
theorem no_sol_twenty_five_forty_eight :
    ¬ ∃ (m n : ℕ), m ≥ n + 48 ∧
      (∏ i ∈ Finset.range 48, (m + i + 1)) = 25 * (∏ i ∈ Finset.range 48, (n + i + 1)) := by
  rintro ⟨m, n, hmn, heq⟩
  rw [prod48_range_eq_Icc m, prod48_range_eq_Icc n] at heq
  exact no_sol_twenty_five_forty_eight_Icc ⟨m, n, hmn, heq⟩

private lemma prod48_pos (n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 48, (n + i) := by
  apply Nat.pos_of_ne_zero
  intro h0
  obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.mp h0
  rw [Finset.mem_Icc] at hi
  omega

/-- Bridge theorem discharging the disjoint `k = 48` branch of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem erdos_686_variants_twenty_five_k48_bridge :
    ¬ ∃ (n : ℕ), ∃ m ≥ n + 48,
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 48, (m + i)) / (∏ i ∈ Finset.Icc 1 48, (n + i)) := by
  rintro ⟨n, m, hmn, h⟩
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 48, (n + i) := prod48_pos n
  have hd : ((∏ i ∈ Finset.Icc 1 48, (n + i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hz := (eq_div_iff hd).mp h
  have hn : 25 * (∏ i ∈ Finset.Icc 1 48, (n + i)) = ∏ i ∈ Finset.Icc 1 48, (m + i) := by
    exact_mod_cast hz
  exact no_sol_twenty_five_forty_eight_Icc ⟨m, n, hmn, hn.symm⟩

end Contribution.Erdos686FortyEightTwentyFive
