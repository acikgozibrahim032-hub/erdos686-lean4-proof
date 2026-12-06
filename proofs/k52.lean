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
# Unconditional Exclusion of k = 52 for Erdős Problem #686 (N = 25)

Proves via exact unscaled polynomial square-completion (`P_52(x) = Q_52(x)^2 + R_52(x)`, `S = 1`),
modular congruence (`11075584 ∣ 5 * Q_52(2*b + 1) - Q_52(2*a + 1)` from `Q_52(2*a + 1) ≡ 0 [MOD 65536]`
and `169 ∣ Q_52(x)`), Level-1 Taylor-shift positivity above `v_0 = 1470994536986573439`,
an exact 26th-power sandwich (`(x^2 - 902)^26 < P_52(x) < (x^2 - 901)^26`)
feeding a 28-window continued-fraction lattice elimination across `571 ≤ v < 1470994536986573439`
(`decide +kernel`), and finite bracket verification over `0 ≤ n < 798` (`decide +kernel`),
that no integers `m, n : ℕ` satisfy `∏ i ∈ Finset.Icc 1 52, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 52, (n + i)`
(nor `Finset.range 52`, nor rational quotient `25`).
-/

namespace Contribution.Erdos686FiftyTwoTwentyFive

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

def P52 (x : ℕ) : ℕ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) * (x2 - 529) *
    (x2 - 625) * (x2 - 729) * (x2 - 841) * (x2 - 961) * (x2 - 1089) * (x2 - 1225) *
    (x2 - 1369) * (x2 - 1521) * (x2 - 1681) * (x2 - 1849) * (x2 - 2025) * (x2 - 2209) *
    (x2 - 2401) * (x2 - 2601)

def P52Z (x : ℤ) : ℤ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) * (x2 - 529) *
    (x2 - 625) * (x2 - 729) * (x2 - 841) * (x2 - 961) * (x2 - 1089) * (x2 - 1225) *
    (x2 - 1369) * (x2 - 1521) * (x2 - 1681) * (x2 - 1849) * (x2 - 2025) * (x2 - 2209) *
    (x2 - 2401) * (x2 - 2601)

def Q52Z (x : ℤ) : ℤ :=
  x ^ 26 - 11713 * x ^ 24 + 59103798 * x ^ 22 - 168837530446 * x ^ 20 + 301869527883235 * x ^ 18 - 352765303341725547 * x ^ 16 + 273361178777884978116 * x ^ 14 - 139691507189168133889716 * x ^ 12 + 45953550627455232636480567 * x ^ 10 - 9304032562183584440503529735 * x ^ 8 + 1046557702317891048673467092390 * x ^ 6 - 115263611051859576681355816070430 * x ^ 4 - 137495845262631738176372260519120315 * x ^ 2 - 352236080655793330243665819775207598765

def R52Z (x : ℤ) : ℤ :=
  -1787103125498446686690265305118171779563520 * x ^ 24 + 16400642270310401520424706544701371956832763904 * x ^ 22 - 64032518842106006975916893422229337208766687084544 * x ^ 20 + 139330956531882845223003502669406219473723258345881600 * x ^ 18 - 186079005392892368414169529185232596570051766461068738560 * x ^ 16 + 158441072564091576528083573109096376661651639186682470727680 * x ^ 14 - 86625474993414938729918056398605130496299149972939661725138944 * x ^ 12 + 29902052302134403492019587779861437960841755988520736017989238784 * x ^ 10 - 6273436083563754050434520308211530763406699819584728192965443584000 * x ^ 8 + 705410076391615340588684088151696709156651324341832989426438819020800 * x ^ 6 - 100102964562661708692073677178041486663023346891401187554969841270784000 * x ^ 4 - 96862006155568909788758435396909194587970724639041241642538315758711603200 * x ^ 2 - 124070256506872785882558671163945330314483203774692497767099131928553626009600

def negR52_s5 (t : ℤ) : ℤ :=
  1787103125498446686690265305118171779563520 * t ^ 24 + 18185561405072193483760139744882516028838379520 * t ^ 23 + 87623156305832149729507260177186260351378641649664 * t ^ 22 + 265922232520109332742626983371241571221050986176970752 * t ^ 21 + 570410284522432751167965454432217700321680300585263300608 * t ^ 20 + 919909637294889345288700814828131987627974319668400415047680 * t ^ 19 + 1158350472955748052131608568028982841180458033156081457760829440 * t ^ 18 + 1167494620642042436823472233643107772741103255892228855363916529664 * t ^ 17 + 957936730607885757170790731448521048409323677336545138813208606277632 * t ^ 16 + 647341491934484956322804042936904628486840170218111360785327167612387328 * t ^ 15 + 363103128563666082844675258121215739079980350980022057769945836976991109120 * t ^ 14 + 169871365460114689789758075268960654485864010803919368146829720099280377610240 * t ^ 13 + 66438520656324316482557191880510538339704984033429973489513299190463910209650688 * t ^ 12 + 21725879273286265057568599366635447029084086382664086819780584258630615183931736064 * t ^ 11 + 5927931931825661546838905059662683254551284330953024141366714074306241212731732525056 * t ^ 10 + 1343784702341260487628539066418765885467696846056882189623780967740322351129373987307520 * t ^ 9 + 251356163376763730340692167543523609157923319463282457829388475228756076328695376201646080 * t ^ 8 + 38414095279693840009306863843048645615494510711243570523753456491922779036571276130633383936 * t ^ 7 + 4730778805241889390411942958928061566660571900629358813154705533173127008525961840633795575808 * t ^ 6 + 460529322017961859650131374052220349161753742976996805138591910171508072069528594870405255135232 * t ^ 5 + 34482466198349312837947798524966147715596219106177581389637008627327421721609111475039884604866560 * t ^ 4 + 1907126550520609610212812899807991869769347442542761113493482675853619746729578854615396489122283520 * t ^ 3 + 73035029887143068085834120114630887136644080788740317313871755812109961011436158116846836469777563648 * t ^ 2 + 1720821049150794978681916215522646501329498791751358955058606530760692853334092618251546431181285228544 * t + 18709030531677704840607179600445182225160891546840635797932646639910244955607026271073653750911022923776

def D2 : ℤ := 10000000000000000000000000000000000000000000000
def M2_lo : ℤ := 11317927911527866326057822776429797901798669636
def M2_hi : ℤ := 11317927911527866326057822776429797901798669637
def D1 : ℤ := 10000000000000000000000000000000000000000000000
def A_lo : ℤ := 10638575050977394089992481115088140904046126098
def A_hi : ℤ := 10638575050977394089992481115088140904046126100

private lemma mul_lt_mul_nat {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hd : 0 < d) :
    a * c < b * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt hcd))
    (Nat.mul_lt_mul_of_pos_right hab hd)

private lemma P52_strictMono {a b : ℕ} (ha : 51 ≤ a) (hab : a < b) : P52 a < P52 b := by
  have hb : 51 ≤ b := by omega
  have hab2 : a * a < b * b := mul_lt_mul_nat hab hab (by omega)
  have ha2 : 2601 ≤ a * a := Nat.mul_le_mul ha ha
  dsimp only [P52]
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
  exact mul_lt_mul_nat p24 (by omega : a * a - 2601 < b * b - 2601) (by omega)

private lemma P52_mono {a b : ℕ} (ha : 51 ≤ a) (hab : a ≤ b) : P52 a ≤ P52 b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P52_strictMono ha hlt)

private lemma P52_cast {x : ℕ} (hx : 51 ≤ x) : (P52 x : ℤ) = P52Z (x : ℤ) := by
  have h2601 : 2601 ≤ x * x := Nat.mul_le_mul hx hx
  dsimp only [P52, P52Z]
  zify [show 1 ≤ x * x by omega, show 9 ≤ x * x by omega, show 25 ≤ x * x by omega, show 49 ≤ x * x by omega, show 81 ≤ x * x by omega, show 121 ≤ x * x by omega, show 169 ≤ x * x by omega, show 225 ≤ x * x by omega, show 289 ≤ x * x by omega, show 361 ≤ x * x by omega, show 441 ≤ x * x by omega, show 529 ≤ x * x by omega, show 625 ≤ x * x by omega, show 729 ≤ x * x by omega, show 841 ≤ x * x by omega, show 961 ≤ x * x by omega, show 1089 ≤ x * x by omega, show 1225 ≤ x * x by omega, show 1369 ≤ x * x by omega, show 1521 ≤ x * x by omega, show 1681 ≤ x * x by omega, show 1849 ≤ x * x by omega, show 2025 ≤ x * x by omega, show 2209 ≤ x * x by omega, show 2401 ≤ x * x by omega, h2601]

private lemma prod52_midpoint (m : ℕ) :
    2 ^ 52 * (∏ i ∈ Finset.Icc 1 52, (m + i)) = P52 (2 * m + 53) := by
  have hIcc : Finset.Icc 1 52 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  zify
  rw [P52_cast (by omega)]
  dsimp only [P52Z]
  push_cast
  ring

private lemma prod52_range_eq_Icc (m : ℕ) :
    (∏ i ∈ Finset.range 52, (m + i + 1)) = ∏ i ∈ Finset.Icc 1 52, (m + i) := by
  have hIcc : Finset.Icc 1 52 = (Finset.range 52).image (· + 1) := by decide
  rw [hIcc, Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-! ## 1. Finite Bracket Verification for 0 ≤ n < 798 -/

def advanceBracket52 (rhs u : ℕ) : ℕ → ℕ
  | 0 => u
  | fuel + 1 => if P52 u < rhs then advanceBracket52 rhs (u + 2) fuel else u

def findBracket52 (v : ℕ) : ℕ :=
  let rhs := 25 * P52 v
  let u0 := if v < 250 then v + 2 else 2 * ((v * 10638575050) / 20000000000) - 1
  advanceBracket52 rhs u0 40

def check52_v (v : ℕ) : Bool :=
  let rhs := 25 * P52 v
  let u := findBracket52 v
  decide (u ≥ 53 ∧ u % 2 = 1 ∧ P52 (u - 2) < rhs ∧ rhs < P52 u)

def stepBase52 (n : ℕ) : Bool := check52_v (2 * n + 53)

def checkBlock (stepFn : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepFn (start + k) && checkBlock stepFn start k

theorem base52_ok : checkBlock stepBase52 0 798 = true := by
  decide +kernel

private lemma check52_v_sound {v : ℕ} (hc : check52_v v = true) :
    ∀ m : ℕ, P52 (2 * m + 53) ≠ 25 * P52 v := by
  simp only [check52_v, decide_eq_true_eq] at hc
  rcases hc with ⟨hu53, hu_odd, hlo, hhi⟩
  intro m heq
  set u := findBracket52 v
  set x := 2 * m + 53
  by_cases hxu : x < u
  · have hle : x ≤ u - 2 := by omega
    have hpm : P52 x ≤ P52 (u - 2) := P52_mono (by omega) hle
    omega
  · have hge : u ≤ x := by omega
    have hpm : P52 u ≤ P52 x := P52_mono (by omega) hge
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

private lemma base52_excl : ∀ n < 798, ∀ m : ℕ, P52 (2 * m + 53) ≠ 25 * P52 (2 * n + 53) := by
  intro n hn m
  have hcell := checkBlock_sound base52_ok n hn
  simp only [Nat.zero_add, stepBase52] at hcell
  exact check52_v_sound hcell m

/-! ## 2. Exact 26th-Power Sandwich & Continued-Fraction Lattice Exclusion (571 ≤ v < 1470994536986573439) -/

def checkPair52 (v u : ℤ) : Bool :=
  if v < 571 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1 then true
  else if ¬ (M2_lo * (v * v - 902) < D2 * (u * u - 901) ∧
             D2 * (u * u - 902) < M2_hi * (v * v - 901)) then true
  else decide (P52 u.toNat ≠ 25 * P52 v.toNat)

def checkRangeA (pk qk pk1 qk1 B A_lo_w : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let A := A_lo_w + (k : ℤ)
    checkPair52 (A * qk + B * qk1) (A * pk + B * pk1) && checkRangeA pk qk pk1 qk1 B A_lo_w k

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
  checkRangeB pk qk pk1 qk1 det 59

def checkChain (lo : ℤ) : List (ℤ × ℤ × ℤ × ℤ × ℤ) → ℤ → Bool
  | [], hi => decide (hi ≤ lo)
  | (pk, qk, pk1, qk1, det) :: rest, hi =>
    decide (qk ≤ lo) && checkWindow pk qk pk1 qk1 det && checkChain qk1 rest hi

def cfWindows52 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (50, 47, 783, 736, 1),
  (783, 736, 833, 783, -1),
  (833, 783, 2449, 2302, 1),
  (2449, 2302, 44915, 42219, -1),
  (44915, 42219, 137194, 128959, 1),
  (137194, 128959, 10471659, 9843103, -1),
  (10471659, 9843103, 10608853, 9972062, 1),
  (10608853, 9972062, 31689365, 29787227, -1),
  (31689365, 29787227, 42298218, 39759289, 1),
  (42298218, 39759289, 158584019, 149065094, -1),
  (158584019, 149065094, 200882237, 188824383, 1),
  (200882237, 188824383, 560348493, 526713860, -1),
  (560348493, 526713860, 761230730, 715538243, 1),
  (761230730, 715538243, 82773267333, 77804844104, -1),
  (82773267333, 77804844104, 249081032729, 234130070555, 1),
  (249081032729, 234130070555, 331854300062, 311934914659, -1),
  (331854300062, 311934914659, 580935332791, 546064985214, 1),
  (580935332791, 546064985214, 2074660298435, 1950129870301, -1),
  (2074660298435, 1950129870301, 8879576526531, 8346584466418, 1),
  (8879576526531, 8346584466418, 28713389878028, 26989883269555, -1),
  (28713389878028, 26989883269555, 95019746160615, 89316234275083, 1),
  (95019746160615, 89316234275083, 313772628359873, 294938586094804, -1),
  (313772628359873, 294938586094804, 408792374520488, 384254820369887, 1),
  (408792374520488, 384254820369887, 2766526875482801, 2600467508314126, -1),
  (2766526875482801, 2600467508314126, 3175319250003289, 2984722328684013, 1),
  (3175319250003289, 2984722328684013, 171058447125657118, 160790750928566815, -1),
  (171058447125657118, 160790750928566815, 174233766375660407, 163775473257250828, 1),
  (174233766375660407, 163775473257250828, 1564928578130940374, 1470994536986573439, -1)
]

theorem cf_chain52_ok : checkChain 571 cfWindows52 1470994536986573439 = true := by
  decide +kernel

private lemma P52Z_lt_pow26 {x : ℤ} (hx : 53 ≤ x) : P52Z x < (x ^ 2 - 901) ^ 26 := by
  set y := x - 53
  have hy0 : 0 ≤ y := by omega
  have heq : (x ^ 2 - 901) ^ 26 - P52Z x =
      8433360 * y ^ 48 + 21454467840 * y ^ 47 + 26542055304960 * y ^ 46 + 21278121649674240 * y ^ 45 + 12427971380239534080 * y ^ 44 + 5637513755971130542080 * y ^ 43 + 2067458219204905464637440 * y ^ 42 + 630061740916514341429862400 * y ^ 41 + 162768482448694545305767096320 * y ^ 40 + 36183741831063362182865692753920 * y ^ 39 + 7002762257674795595118783967887360 * y ^ 38 + 1190829793611737465566672861355704320 * y ^ 37 + 179262481718344745775262479379620495360 * y ^ 36 + 24034145076185129227822879380039735705600 * y ^ 35 + 2884298017240061572032156442106875557969920 * y ^ 34 + 311114616460446685813223409872002647615078400 * y ^ 33 + 30266174851935633246614390239379444846991245312 * y ^ 32 + 2663061592340334785474505060447985024808488271872 * y ^ 31 + 212422740216490420666555575522503780303591331332096 * y ^ 30 + 15389888899457861970043208089475068338206798774272000 * y ^ 29 + 1014225489568420343318887460608946756563054906038026240 * y ^ 28 + 60869025071526713483216234131708765849314646999271735296 * y ^ 27 + 3329510314699168620913837155419438139654561074637550125056 * y ^ 26 + 166079688807282002484028045611629165976858128610585579880448 * y ^ 25 + 7556344088187491055142022309533781287894347892285530198507520 * y ^ 24 + 313583837796750071165385704415689258038642427463866660075601920 * y ^ 23 + 11866216645834582253292195514429501535535877081061693985327677440 * y ^ 22 + 409202970740681435744590864976749410909469276560079886699127111680 * y ^ 21 + 12848798162137777526598618409085935446447372875796898415997846814720 * y ^ 20 + 366931565405906292619589084696835019122179141787827088771298025799680 * y ^ 19 + 9516379630936268153899226914236261493389715783096740312069729566064640 * y ^ 18 + 223737900761877004432047884978386306936543654394049236398129320065761280 * y ^ 17 + 4758183560032239038650858045397133679710693675070693352131924323666493440 * y ^ 16 + 91294375228345798403029644531618424334134128321499616259681858640832102400 * y ^ 15 + 1575441944827970459361899687995825286801105676009286434011547772275004538880 * y ^ 14 + 24362469890747095125877141529432046611333418534054017301948508904744602828800 * y ^ 13 + 336130606417959296209632946771436145604139368132677792253299330226814843879424 * y ^ 12 + 4116302979240034273010788562725338368497631195711458760548978009449783512530944 * y ^ 11 + 44464392517749773200454927919321763311899797702602920640691356998353846001467392 * y ^ 10 + 420475399072670311522402675728654455137841583611310916371222212179032225821491200 * y ^ 9 + 3448697299218942082508350429376604689152884139021253489618983132207137625944883200 * y ^ 8 + 24249307020091149408208895569173481445850389096422390832515148254761099011901358080 * y ^ 7 + 144008235503027799299310131523692432128449564042459497250018519088173411211495342080 * y ^ 6 + 708167781830857273313996441352968569942097249368126654793944988586237194704823255040 * y ^ 5 + 2806110085595912170758745348907821109939837883416967660824853763143606298060888473600 * y ^ 4 + 8609549378805763135592062934184187575435501042794257715557121624517689355443739033600 * y ^ 3 + 19194352244327872634699395411060621943239914278468853598707830215571479562662830931968 * y ^ 2 + 27668792251434830869705851544468293983542334735055845000406307112061233080099990929408 * y + 19362684318883927272498346924279672908212760094415907710875584670098887230075378335744 := by
    have hx_eq : x = 53 + y := by omega
    rw [hx_eq]
    dsimp only [P52Z]
    ring
  have hpos : 0 < (x ^ 2 - 901) ^ 26 - P52Z x := by
    rw [heq]
    positivity
  omega

private lemma pow26_lt_P52Z {x : ℤ} (hx : 571 ≤ x) : (x ^ 2 - 902) ^ 26 < P52Z x := by
  set y := x - 571
  have hy0 : 0 ≤ y := by omega
  have heq : P52Z x - (x ^ 2 - 902) ^ 26 =
      26 * y ^ 50 + 742300 * y ^ 49 + 10375386515 * y ^ 48 + 94624729911920 * y ^ 47 + 633202615411474680 * y ^ 46 + 3314727030500614777360 * y ^ 45 + 14133173842036524060576570 * y ^ 44 + 50458444644416786271525128040 * y ^ 43 + 153905861726530426166964308564540 * y ^ 42 + 407194141866451497522530921979041080 * y ^ 41 + 945614368038326545638534440480839193690 * y ^ 40 + 1945764921157581148618398495491017695941360 * y ^ 39 + 3574810563822308058651845840376375339411058200 * y ^ 38 + 5901080552060453963851786722919943413158110876560 * y ^ 37 + 8798116156892992332906787130378810245379887956811005 * y ^ 36 + 11899186074922916993205892046981627476738157418841764060 * y ^ 35 + 14652018551484659692306131204667030963640487018933403075650 * y ^ 34 + 16476216397319002486861183017173998240343488608596880254779700 * y ^ 33 + 16963162494257997765515065694300822197557928379018664088626425553 * y ^ 32 + 16023840652873347595858167391295945977985072518947227783386262897376 * y ^ 31 + 13912087183774446549220030095595903735727958464934637065817392320166640 * y ^ 30 + 11117083902138690353872487789597575497558272257294641330887724222506189600 * y ^ 29 + 8185293645588575433554526457778503129828069443419554423251466365634398916060 * y ^ 28 + 5557365227056693594025120590829681539934052470703282062719178642698771755351088 * y ^ 27 + 3481152142783665096444382962075029115637562396050129347063509686639246598954064456 * y ^ 26 + 2012382813253266581149392376677033340780182656627516915896906330237882372836718679952 * y ^ 25 + 1073579199472300763808645895176212463839125709902445209851756489838167998736373633841980 * y ^ 24 + 528425868116476224466656796680788515398530002750256000741883989227924545343636862535678560 * y ^ 23 + 239848617385264612244701266485892810956294128884965317803596680799455137454182314981016705520 * y ^ 22 + 100311762708504339417952274409387215760259605689314129711460177093062920578412676019394546401440 * y ^ 21 + 38615445007577926062716365176868878573290534419413215813709213233539025368827799453069182837354825 * y ^ 20 + 13663524928575165337045169102499321697794898454377327996762070540827267791419470194782945388527391740 * y ^ 19 + 4436155424339766343483442503169372178932284606503171743981164019469018241419807477858547206066485650050 * y ^ 18 + 1318794928385422595751003838167654347128777200855736055871778767110098978025722665827011214672130741595860 * y ^ 17 + 358072066166944753227444457852374027288034584537471040276470827740659261029902037030027136527396241691690085 * y ^ 16 + 88524818823704124218640298203789207986011874202816972227536922175285906551045332192053502355542227593043900720 * y ^ 15 + 19855656034412227559287381294172858673191350148412121624952472031440530439623753370476630077362366166806709928600 * y ^ 14 + 4022955234987785002581650446519246382451130191046610155369070956277564918543448838307722384832409920081117624622800 * y ^ 13 + 732473410164863838172967071715929367171426218062016128392805909834872794600462444738756498239736589463233199371549386 * y ^ 12 + 119097751439904738525461065552945386193283678637532775391682134944018771892979281518456852153207823694510000686624519912 * y ^ 11 + 17162008401220136648276583090089659991392475817781337909334195710205998334972487881682130118696250857327035368158733323580 * y ^ 10 + 2171204469299174820731092353687534847163870995009898139595906639958938035623531326605665443501809766890653898197427681148600 * y ^ 9 + 238328999419117187992526062063013623023203692088819542578769878001241062992945568831414196227409851804769901823022766923391050 * y ^ 8 + 22357420913009914698463343895455065232185540538107157909941972598873799570519144650032194588295324697699559745632357275918885040 * y ^ 7 + 1756891110840838012051599467198791615638818551304236407924504155389117382380036746257438873174717836986460006040075341713037401080 * y ^ 6 + 112509314156436292825327358735675272348698804837247254230051045889752170827529220475720075213202674919734215629334596017554596663760 * y ^ 5 + 5640810182350684401980991740133776682490963446760722313039410812982323392361449040312735796062402598772689285802594283537432707987675 * y ^ 4 + 207787253473615939973095379226581198718284372573475836916548716139262873597282328160221914161484075485158353769678509891235019538958500 * y ^ 3 + 5009268162241325532972821766372075580294528958036302997784091982147238273691805643442914998246633178854944432901808707993338735090693726 * y ^ 2 + 59779835215658221126772697234258915552641358345352384937045301454321761398971559279004857720595614194926732194381028762072499986591167692 * y + 22179934981097174007091792618259345792906430509083187810228522843309216121938886720639820564539105230856488443274220162415162257236483639 := by
    have hx_eq : x = 571 + y := by omega
    rw [hx_eq]
    dsimp only [P52Z]
    ring
  have hpos : 0 < P52Z x - (x ^ 2 - 902) ^ 26 := by
    rw [heq]
    positivity
  omega

private lemma quad_and_lin_bounds {u v : ℤ} (hv : 571 ≤ v) (hvu : v < u)
    (hPeq : P52Z u = 25 * P52Z v) :
    M2_lo * (v * v - 902) < D2 * (u * u - 901) ∧
    D2 * (u * u - 902) < M2_hi * (v * v - 901) ∧
    A_lo * v ^ 2 - 58 * D1 < D1 * u * v ∧
    D1 * u < A_hi * v := by
  have hu_lo_bnd : 571 ≤ u := by omega
  have hM2_lo_pow : M2_lo ^ 26 < 25 * D2 ^ 26 := by dsimp [M2_lo, D2]; norm_num
  have hM2_hi_pow : 25 * D2 ^ 26 < M2_hi ^ 26 := by dsimp [M2_hi, D2]; norm_num
  have hv_lo_pos : 0 < v ^ 2 - 902 := by nlinarith
  have hv_hi_pos : 0 < v ^ 2 - 901 := by nlinarith
  have hu_lo_pos : 0 < u ^ 2 - 902 := by nlinarith
  have hu_hi_pos : 0 < u ^ 2 - 901 := by nlinarith
  have hD2_pos : 0 < D2 := by dsimp [D2]; norm_num
  have hM2_lo_pos : 0 < M2_lo := by dsimp [M2_lo]; norm_num
  have hM2_hi_pos : 0 < M2_hi := by dsimp [M2_hi]; norm_num
  have hquad_lo : M2_lo * (v ^ 2 - 902) < D2 * (u ^ 2 - 901) := by
    have hpow : (M2_lo * (v ^ 2 - 902)) ^ 26 < (D2 * (u ^ 2 - 901)) ^ 26 := by
      rw [mul_pow, mul_pow]
      have h1 : (v ^ 2 - 902) ^ 26 < P52Z v := pow26_lt_P52Z hv
      have h2 : P52Z u < (u ^ 2 - 901) ^ 26 := P52Z_lt_pow26 (by omega)
      have h3 : 25 * (v ^ 2 - 902) ^ 26 < (u ^ 2 - 901) ^ 26 := by linarith only [h1, h2, hPeq]
      have hD2_r_pos : 0 < D2 ^ 26 := pow_pos hD2_pos 26
      have hv_r_pos : 0 < (v ^ 2 - 902) ^ 26 := pow_pos hv_lo_pos 26
      calc M2_lo ^ 26 * (v ^ 2 - 902) ^ 26
          < (25 * D2 ^ 26) * (v ^ 2 - 902) ^ 26 := mul_lt_mul_of_pos_right hM2_lo_pow hv_r_pos
        _ = D2 ^ 26 * (25 * (v ^ 2 - 902) ^ 26) := by ring
        _ < D2 ^ 26 * (u ^ 2 - 901) ^ 26 := mul_lt_mul_of_pos_left h3 hD2_r_pos
    exact lt_of_pow_lt_pow_left₀ 26 (mul_nonneg (le_of_lt hD2_pos) (le_of_lt hu_hi_pos)) hpow
  have hquad_hi : D2 * (u ^ 2 - 902) < M2_hi * (v ^ 2 - 901) := by
    have hpow : (D2 * (u ^ 2 - 902)) ^ 26 < (M2_hi * (v ^ 2 - 901)) ^ 26 := by
      rw [mul_pow, mul_pow]
      have h1 : (u ^ 2 - 902) ^ 26 < P52Z u := pow26_lt_P52Z hu_lo_bnd
      have h2 : P52Z v < (v ^ 2 - 901) ^ 26 := P52Z_lt_pow26 (by omega)
      have h3 : (u ^ 2 - 902) ^ 26 < 25 * (v ^ 2 - 901) ^ 26 := by linarith only [h1, h2, hPeq]
      have hD2_r_pos : 0 < D2 ^ 26 := pow_pos hD2_pos 26
      have hv_r_pos : 0 < (v ^ 2 - 901) ^ 26 := pow_pos hv_hi_pos 26
      calc D2 ^ 26 * (u ^ 2 - 902) ^ 26
          < D2 ^ 26 * (25 * (v ^ 2 - 901) ^ 26) := mul_lt_mul_of_pos_left h3 hD2_r_pos
        _ = (25 * D2 ^ 26) * (v ^ 2 - 901) ^ 26 := by ring
        _ < M2_hi ^ 26 * (v ^ 2 - 901) ^ 26 := mul_lt_mul_of_pos_right hM2_hi_pow hv_r_pos
    exact lt_of_pow_lt_pow_left₀ 26 (mul_nonneg (le_of_lt hM2_hi_pos) (le_of_lt hv_hi_pos)) hpow
  have hlin_hi : D1 * u < A_hi * v := by
    have hc_cmp : 902 * D2 < 901 * M2_hi := by dsimp [D2, M2_hi]; norm_num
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
  have hlin_lo : A_lo * v ^ 2 - 58 * D1 < D1 * u * v := by
    have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
    have hA_lo_pos : 0 < A_lo := by dsimp [A_lo]; norm_num
    have hc4 : 0 < D1 ^ 2 * M2_lo - D2 * A_lo ^ 2 := by dsimp [D1, M2_lo, D2, A_lo]; norm_num
    have hc2 : 0 < (D1 ^ 2 * (901 * D2 - 902 * M2_lo) + 116 * D1 * D2 * A_lo) * 571 ^ 2 - 3364 * D1 ^ 2 * D2 := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hc2_pos : 0 < D1 ^ 2 * (901 * D2 - 902 * M2_lo) + 116 * D1 * D2 * A_lo := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hv_sq_ge : 571 ^ 2 ≤ v ^ 2 := by nlinarith only [hv]
    have hv_sq_pos : 0 < v ^ 2 := by positivity
    have hpoly_pos : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
        (D1 ^ 2 * (901 * D2 - 902 * M2_lo) + 116 * D1 * D2 * A_lo) * v ^ 2 - 3364 * D1 ^ 2 * D2 := by
      have hv4_pos : 0 < v ^ 4 := by positivity
      have h1 : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 := mul_pos hc4 hv4_pos
      have h2 : (D1 ^ 2 * (901 * D2 - 902 * M2_lo) + 116 * D1 * D2 * A_lo) * 571 ^ 2 ≤
          (D1 ^ 2 * (901 * D2 - 902 * M2_lo) + 116 * D1 * D2 * A_lo) * v ^ 2 :=
        mul_le_mul_of_nonneg_left hv_sq_ge (le_of_lt hc2_pos)
      linarith only [h1, h2, hc2]
    have hsq_le : D2 * (A_lo * v ^ 2 - 58 * D1) ^ 2 <
        D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 902) + 901 * D2) := by
      have hid : D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 902) + 901 * D2) -
          D2 * (A_lo * v ^ 2 - 58 * D1) ^ 2 =
          (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
          (D1 ^ 2 * (901 * D2 - 902 * M2_lo) + 116 * D1 * D2 * A_lo) * v ^ 2 - 3364 * D1 ^ 2 * D2 := by
        ring
      linarith only [hid, hpoly_pos]
    have hmul_u2 : M2_lo * (v ^ 2 - 902) + 901 * D2 < D2 * u ^ 2 := by linarith only [hquad_lo]
    have hD1v_sq_pos : 0 < D1 ^ 2 * v ^ 2 := mul_pos (pow_pos hD1_pos 2) hv_sq_pos
    have hsq_lt : D2 * (A_lo * v ^ 2 - 58 * D1) ^ 2 < D2 * (D1 * u * v) ^ 2 := by
      calc D2 * (A_lo * v ^ 2 - 58 * D1) ^ 2
          < D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 902) + 901 * D2) := hsq_le
        _ < D1 ^ 2 * v ^ 2 * (D2 * u ^ 2) := mul_lt_mul_of_pos_left hmul_u2 hD1v_sq_pos
        _ = D2 * (D1 * u * v) ^ 2 := by ring
    have hsq' : (A_lo * v ^ 2 - 58 * D1) ^ 2 < (D1 * u * v) ^ 2 :=
      lt_of_mul_lt_mul_left hsq_lt (le_of_lt hD2_pos)
    have hrhs_pos : 0 < D1 * u * v := mul_pos (mul_pos hD1_pos (by omega)) (by omega)
    nlinarith only [hsq', hrhs_pos]
  refine ⟨?_, ?_, hlin_lo, hlin_hi⟩
  · simpa [sq] using hquad_lo
  · simpa [sq] using hquad_hi

private lemma checkRangeA_sound {pk qk pk1 qk1 B A_lo_w : ℤ} {k : ℕ}
    (h : checkRangeA pk qk pk1 qk1 B A_lo_w k = true) :
    ∀ t < k, checkPair52 ((A_lo_w + (t : ℤ)) * qk + B * qk1) ((A_lo_w + (t : ℤ)) * pk + B * pk1) = true := by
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
    (hv_ge : (571 : ℤ) ≤ ((2 * n + 53 : ℕ) : ℤ))
    (hv_lo : qk ≤ ((2 * n + 53 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 53 : ℕ) : ℤ) ≤ qk1)
    (hmn : n < m)
    (hmid : P52 (2 * m + 53) = 25 * P52 (2 * n + 53)) : False := by
  simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hqk_pos, hqk_lt, hdet_pm, hdet_eq, herr_lo, herr_hi⟩, hRB⟩
  set u : ℤ := ((2 * m + 53 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 53 : ℕ) : ℤ)
  have hPeq : P52Z u = 25 * P52Z v := by
    have hzm : (P52 (2 * m + 53) : ℤ) = P52Z u := P52_cast (by omega)
    have hzn : (P52 (2 * n + 53) : ℤ) = P52Z v := P52_cast (by omega)
    have hmidz : (P52 (2 * m + 53) : ℤ) = 25 * (P52 (2 * n + 53) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  obtain ⟨hquad_lo, hquad_hi, hlin_lo, hlin_hi⟩ :=
    quad_and_lin_bounds (by omega) (by omega) hPeq
  set b : ℤ := qk * u - pk * v
  have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
  have hv_pos : 0 < v := by omega
  have hb_lo : -58 ≤ b := by
    have hmul : qk * (A_lo * v ^ 2 - 58 * D1) < qk * (D1 * u * v) :=
      mul_lt_mul_of_pos_left hlin_lo hqk_pos
    have h1 : (qk * A_lo - D1 * pk) * v ^ 2 - 58 * D1 * qk < (D1 * v) * b := by
      have hrhs : (D1 * v) * b = qk * (D1 * u * v) - D1 * pk * v ^ 2 := by dsimp [b]; ring
      have hlhs : (qk * A_lo - D1 * pk) * v ^ 2 - 58 * D1 * qk =
          qk * (A_lo * v ^ 2 - 58 * D1) - D1 * pk * v ^ 2 := by ring
      linarith only [hmul, hrhs, hlhs]
    have h2 : -(D1 * v) < (qk * A_lo - D1 * pk) * v ^ 2 := by
      by_cases hneg : qk * A_lo - D1 * pk < 0
      · have hle : (qk * A_lo - D1 * pk) * qk1 ≤ (qk * A_lo - D1 * pk) * v := by
          nlinarith only [hneg, hv_hi]
        have hlt : -D1 < (qk * A_lo - D1 * pk) * v := lt_of_lt_of_le herr_lo hle
        nlinarith only [hlt, hv_pos]
      · have hnn : 0 ≤ (qk * A_lo - D1 * pk) * v ^ 2 := by nlinarith only [hneg, hv_pos]
        nlinarith only [hnn, hD1_pos, hv_pos]
    have h3 : -58 * (D1 * v) ≤ -58 * D1 * qk := by nlinarith only [hv_lo, hD1_pos]
    have h4 : (D1 * v) * (-59) < (D1 * v) * b := by linarith only [h1, h2, h3]
    have h5 : -59 < b := lt_of_mul_lt_mul_left h4 (mul_nonneg (le_of_lt hD1_pos) (le_of_lt hv_pos))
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
  have hj_lt : j < 59 := by omega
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
  dsimp only [checkPair52] at hpair
  have hcond1 : ¬ (v < 571 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1) := by omega
  have hcond2 : ¬ ¬ (M2_lo * (v * v - 902) < D2 * (u * u - 901) ∧
      D2 * (u * u - 902) < M2_hi * (v * v - 901)) := not_not.mpr ⟨hquad_lo, hquad_hi⟩
  simp only [hcond1, hcond2, ↓reduceIte, decide_eq_true_eq] at hpair
  have hu_toNat : u.toNat = 2 * m + 53 := by dsimp [u]; omega
  have hv_toNat : v.toNat = 2 * n + 53 := by dsimp [v]; omega
  rw [hu_toNat, hv_toNat] at hpair
  exact hpair hmid

private lemma checkChain_sound {lo hi : ℤ} {ws : List (ℤ × ℤ × ℤ × ℤ × ℤ)} {m n : ℕ}
    (hc : checkChain lo ws hi = true)
    (hv_ge : (571 : ℤ) ≤ ((2 * n + 53 : ℕ) : ℤ))
    (hv_lo : lo ≤ ((2 * n + 53 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 53 : ℕ) : ℤ) < hi)
    (hmn : n < m)
    (hmid : P52 (2 * m + 53) = 25 * P52 (2 * n + 53)) : False := by
  induction ws generalizing lo with
  | nil =>
    simp only [checkChain, decide_eq_true_eq] at hc
    omega
  | cons w rest ih =>
    rcases w with ⟨pk, qk, pk1, qk1, det⟩
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hle : ((2 * n + 53 : ℕ) : ℤ) ≤ qk1
    · exact checkWindow_sound hc.1.2 hv_ge (le_trans hc.1.1 hv_lo) hle hmn hmid
    · exact ih hc.2 (by omega)

/-! ## 3. Exact Square Completion, Modular Divisibility, and Level-1 Asymptotic Bound -/

private lemma P52Z_eq (x : ℤ) : P52Z x = Q52Z x ^ 2 + R52Z x := by
  dsimp only [P52Z, Q52Z, R52Z]
  ring

private lemma Q52Z_shift53 (y : ℤ) :
    Q52Z (53 + y) = y ^ 26 + 1378 * y ^ 25 + 901212 * y ^ 24 + 372181264 * y ^ 23 + 108940893256 * y ^ 22 + 24048370844784 * y ^ 21 + 4159015525337088 * y ^ 20 + 577898426850798144 * y ^ 19 + 65645729826433986528 * y ^ 18 + 6170624731173603992512 * y ^ 17 + 484033027331883718039936 * y ^ 16 + 31861385635379219920665600 * y ^ 15 + 1765690459855858704347893504 * y ^ 14 + 82484197387885394637931452928 * y ^ 13 + 3246189006539164455572355551232 * y ^ 12 + 107366377460747999073867057715200 * y ^ 11 + 2971389271092567845192342789064192 * y ^ 10 + 68361491137163895244762905489656832 * y ^ 9 + 1295594135766546702736958752621758464 * y ^ 8 + 19978818566823897960095088081564901376 * y ^ 7 + 246537777920633314922747850784575467520 * y ^ 6 + 2379848786595718194371339739531955183616 * y ^ 5 + 17408039284716563331526416004199483703296 * y ^ 4 + 92086687039922037264338917467962092388352 * y ^ 3 + 327137002250359521604876843520921469370368 * y ^ 2 + 682481116046419848986256769824009990537216 * y + 605981781048016705173342316962312010530816 := by
  dsimp only [Q52Z]
  ring

private lemma negR52Z_shift53 (y : ℤ) :
    -R52Z (53 + y) = 1787103125498446686690265305118171779563520 * y ^ 24 + 2273195175634024185470017468110314503604797440 * y ^ 23 + 1369111817278627339523550940268535317990291275776 * y ^ 22 + 519379360390838540512943326896956193791115207376896 * y ^ 21 + 139260323369734558390616566023490649492597729635074048 * y ^ 20 + 28073414224087199258078027796268676380248239735974133760 * y ^ 19 + 4418756381819717606092867157092982640001136906265569525760 * y ^ 18 + 556704817124386995708213917562059294100333812662233760530432 * y ^ 17 + 57097478545182094405340595927746358419020395120176383186173952 * y ^ 16 + 4823069959390796395561129174656455431035460309819216734061592576 * y ^ 15 + 338166140544848593738558942564964051432889281753471174994433146880 * y ^ 14 + 19775629679220110386349036738853977816862055426919759268270540062720 * y ^ 13 + 966807720488931466862518455025718697866322822423971570817423332343808 * y ^ 12 + 39519144180824269019592246634848283118270203672480578133728311983996928 * y ^ 11 + 1347855671116499603803937375155938583373264084674025102996600725033713664 * y ^ 10 + 38192658346965245289895252267875943217282407603559084623833000698036879360 * y ^ 9 + 892996479879442014538043421877672788717189147658652564947304864619880775680 * y ^ 8 + 17059285219864257503144806024341593449153769195822314641010500443095833772032 * y ^ 7 + 262610977699411740094556253429128965063453321517292705264673720776010091200512 * y ^ 6 + 3195564105120964474086388093872354223835508972413588271295425345477265122656256 * y ^ 5 + 29908771811926638422736954400915413313299435956406341864004431163714446095810560 * y ^ 4 + 206771074927923106664789953675758444919988528127659538335512043398611907054141440 * y ^ 3 + 989809225889803251768500376778839668348283569527443439090395684510687493443551232 * y ^ 2 + 2915184249918870188921398580279381724305093101199681942299301515626722682325696512 * y + 3961791317879413998295225734311926039489587861831551562131212682892620082085625856 := by
  dsimp only [R52Z]
  ring

private lemma Q52Z_pos {v : ℤ} (hv : 53 ≤ v) : 0 < Q52Z v := by
  set y := v - 53
  have hy0 : 0 ≤ y := by omega
  have hsh := Q52Z_shift53 y
  rw [show 53 + y = v by omega] at hsh
  rw [hsh]
  positivity

private lemma R52Z_lt_of_lt {v u : ℤ} (hv : 53 ≤ v) (hvu : v < u) : R52Z u < R52Z v := by
  set xlo := v - 53
  set xhi := u - 53
  have hx0 : 0 ≤ xlo := by omega
  have hlt : xlo < xhi := by omega
  have h1 := negR52Z_shift53 xlo
  have h2 := negR52Z_shift53 xhi
  rw [show 53 + xlo = v by omega] at h1
  rw [show 53 + xhi = u by omega] at h2
  have hneg : -R52Z v < -R52Z u := by
    rw [h1, h2]
    have hpow24 : xlo ^ 24 ≤ xhi ^ 24 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 24
    have hm24 : (1787103125498446686690265305118171779563520 : ℤ) * xlo ^ 24 ≤ (1787103125498446686690265305118171779563520 : ℤ) * xhi ^ 24 := by linarith only [hpow24]
    have hpow23 : xlo ^ 23 ≤ xhi ^ 23 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 23
    have hm23 : (2273195175634024185470017468110314503604797440 : ℤ) * xlo ^ 23 ≤ (2273195175634024185470017468110314503604797440 : ℤ) * xhi ^ 23 := by linarith only [hpow23]
    have hpow22 : xlo ^ 22 ≤ xhi ^ 22 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 22
    have hm22 : (1369111817278627339523550940268535317990291275776 : ℤ) * xlo ^ 22 ≤ (1369111817278627339523550940268535317990291275776 : ℤ) * xhi ^ 22 := by linarith only [hpow22]
    have hpow21 : xlo ^ 21 ≤ xhi ^ 21 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 21
    have hm21 : (519379360390838540512943326896956193791115207376896 : ℤ) * xlo ^ 21 ≤ (519379360390838540512943326896956193791115207376896 : ℤ) * xhi ^ 21 := by linarith only [hpow21]
    have hpow20 : xlo ^ 20 ≤ xhi ^ 20 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 20
    have hm20 : (139260323369734558390616566023490649492597729635074048 : ℤ) * xlo ^ 20 ≤ (139260323369734558390616566023490649492597729635074048 : ℤ) * xhi ^ 20 := by linarith only [hpow20]
    have hpow19 : xlo ^ 19 ≤ xhi ^ 19 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 19
    have hm19 : (28073414224087199258078027796268676380248239735974133760 : ℤ) * xlo ^ 19 ≤ (28073414224087199258078027796268676380248239735974133760 : ℤ) * xhi ^ 19 := by linarith only [hpow19]
    have hpow18 : xlo ^ 18 ≤ xhi ^ 18 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 18
    have hm18 : (4418756381819717606092867157092982640001136906265569525760 : ℤ) * xlo ^ 18 ≤ (4418756381819717606092867157092982640001136906265569525760 : ℤ) * xhi ^ 18 := by linarith only [hpow18]
    have hpow17 : xlo ^ 17 ≤ xhi ^ 17 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 17
    have hm17 : (556704817124386995708213917562059294100333812662233760530432 : ℤ) * xlo ^ 17 ≤ (556704817124386995708213917562059294100333812662233760530432 : ℤ) * xhi ^ 17 := by linarith only [hpow17]
    have hpow16 : xlo ^ 16 ≤ xhi ^ 16 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 16
    have hm16 : (57097478545182094405340595927746358419020395120176383186173952 : ℤ) * xlo ^ 16 ≤ (57097478545182094405340595927746358419020395120176383186173952 : ℤ) * xhi ^ 16 := by linarith only [hpow16]
    have hpow15 : xlo ^ 15 ≤ xhi ^ 15 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 15
    have hm15 : (4823069959390796395561129174656455431035460309819216734061592576 : ℤ) * xlo ^ 15 ≤ (4823069959390796395561129174656455431035460309819216734061592576 : ℤ) * xhi ^ 15 := by linarith only [hpow15]
    have hpow14 : xlo ^ 14 ≤ xhi ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 14
    have hm14 : (338166140544848593738558942564964051432889281753471174994433146880 : ℤ) * xlo ^ 14 ≤ (338166140544848593738558942564964051432889281753471174994433146880 : ℤ) * xhi ^ 14 := by linarith only [hpow14]
    have hpow13 : xlo ^ 13 ≤ xhi ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 13
    have hm13 : (19775629679220110386349036738853977816862055426919759268270540062720 : ℤ) * xlo ^ 13 ≤ (19775629679220110386349036738853977816862055426919759268270540062720 : ℤ) * xhi ^ 13 := by linarith only [hpow13]
    have hpow12 : xlo ^ 12 ≤ xhi ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 12
    have hm12 : (966807720488931466862518455025718697866322822423971570817423332343808 : ℤ) * xlo ^ 12 ≤ (966807720488931466862518455025718697866322822423971570817423332343808 : ℤ) * xhi ^ 12 := by linarith only [hpow12]
    have hpow11 : xlo ^ 11 ≤ xhi ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 11
    have hm11 : (39519144180824269019592246634848283118270203672480578133728311983996928 : ℤ) * xlo ^ 11 ≤ (39519144180824269019592246634848283118270203672480578133728311983996928 : ℤ) * xhi ^ 11 := by linarith only [hpow11]
    have hpow10 : xlo ^ 10 ≤ xhi ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 10
    have hm10 : (1347855671116499603803937375155938583373264084674025102996600725033713664 : ℤ) * xlo ^ 10 ≤ (1347855671116499603803937375155938583373264084674025102996600725033713664 : ℤ) * xhi ^ 10 := by linarith only [hpow10]
    have hpow9 : xlo ^ 9 ≤ xhi ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 9
    have hm9 : (38192658346965245289895252267875943217282407603559084623833000698036879360 : ℤ) * xlo ^ 9 ≤ (38192658346965245289895252267875943217282407603559084623833000698036879360 : ℤ) * xhi ^ 9 := by linarith only [hpow9]
    have hpow8 : xlo ^ 8 ≤ xhi ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 8
    have hm8 : (892996479879442014538043421877672788717189147658652564947304864619880775680 : ℤ) * xlo ^ 8 ≤ (892996479879442014538043421877672788717189147658652564947304864619880775680 : ℤ) * xhi ^ 8 := by linarith only [hpow8]
    have hpow7 : xlo ^ 7 ≤ xhi ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 7
    have hm7 : (17059285219864257503144806024341593449153769195822314641010500443095833772032 : ℤ) * xlo ^ 7 ≤ (17059285219864257503144806024341593449153769195822314641010500443095833772032 : ℤ) * xhi ^ 7 := by linarith only [hpow7]
    have hpow6 : xlo ^ 6 ≤ xhi ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 6
    have hm6 : (262610977699411740094556253429128965063453321517292705264673720776010091200512 : ℤ) * xlo ^ 6 ≤ (262610977699411740094556253429128965063453321517292705264673720776010091200512 : ℤ) * xhi ^ 6 := by linarith only [hpow6]
    have hpow5 : xlo ^ 5 ≤ xhi ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 5
    have hm5 : (3195564105120964474086388093872354223835508972413588271295425345477265122656256 : ℤ) * xlo ^ 5 ≤ (3195564105120964474086388093872354223835508972413588271295425345477265122656256 : ℤ) * xhi ^ 5 := by linarith only [hpow5]
    have hpow4 : xlo ^ 4 ≤ xhi ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 4
    have hm4 : (29908771811926638422736954400915413313299435956406341864004431163714446095810560 : ℤ) * xlo ^ 4 ≤ (29908771811926638422736954400915413313299435956406341864004431163714446095810560 : ℤ) * xhi ^ 4 := by linarith only [hpow4]
    have hpow3 : xlo ^ 3 ≤ xhi ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 3
    have hm3 : (206771074927923106664789953675758444919988528127659538335512043398611907054141440 : ℤ) * xlo ^ 3 ≤ (206771074927923106664789953675758444919988528127659538335512043398611907054141440 : ℤ) * xhi ^ 3 := by linarith only [hpow3]
    have hpow2 : xlo ^ 2 ≤ xhi ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 2
    have hm2 : (989809225889803251768500376778839668348283569527443439090395684510687493443551232 : ℤ) * xlo ^ 2 ≤ (989809225889803251768500376778839668348283569527443439090395684510687493443551232 : ℤ) * xhi ^ 2 := by linarith only [hpow2]
    have hlt1 : (2915184249918870188921398580279381724305093101199681942299301515626722682325696512 : ℤ) * xlo < (2915184249918870188921398580279381724305093101199681942299301515626722682325696512 : ℤ) * xhi := by linarith only [hlt]
    linarith only [hm24, hm23, hm22, hm21, hm20, hm19, hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]
  omega

private lemma negR52_s5_strictMono {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    negR52_s5 a < negR52_s5 b := by
  have hx0 : 0 ≤ a := ha
  dsimp only [negR52_s5]
  have hpow24 : a ^ 24 ≤ b ^ 24 := pow_le_pow_left₀ hx0 (le_of_lt hab) 24
  have hm24 : (1787103125498446686690265305118171779563520 : ℤ) * a ^ 24 ≤ (1787103125498446686690265305118171779563520 : ℤ) * b ^ 24 := by linarith only [hpow24]
  have hpow23 : a ^ 23 ≤ b ^ 23 := pow_le_pow_left₀ hx0 (le_of_lt hab) 23
  have hm23 : (18185561405072193483760139744882516028838379520 : ℤ) * a ^ 23 ≤ (18185561405072193483760139744882516028838379520 : ℤ) * b ^ 23 := by linarith only [hpow23]
  have hpow22 : a ^ 22 ≤ b ^ 22 := pow_le_pow_left₀ hx0 (le_of_lt hab) 22
  have hm22 : (87623156305832149729507260177186260351378641649664 : ℤ) * a ^ 22 ≤ (87623156305832149729507260177186260351378641649664 : ℤ) * b ^ 22 := by linarith only [hpow22]
  have hpow21 : a ^ 21 ≤ b ^ 21 := pow_le_pow_left₀ hx0 (le_of_lt hab) 21
  have hm21 : (265922232520109332742626983371241571221050986176970752 : ℤ) * a ^ 21 ≤ (265922232520109332742626983371241571221050986176970752 : ℤ) * b ^ 21 := by linarith only [hpow21]
  have hpow20 : a ^ 20 ≤ b ^ 20 := pow_le_pow_left₀ hx0 (le_of_lt hab) 20
  have hm20 : (570410284522432751167965454432217700321680300585263300608 : ℤ) * a ^ 20 ≤ (570410284522432751167965454432217700321680300585263300608 : ℤ) * b ^ 20 := by linarith only [hpow20]
  have hpow19 : a ^ 19 ≤ b ^ 19 := pow_le_pow_left₀ hx0 (le_of_lt hab) 19
  have hm19 : (919909637294889345288700814828131987627974319668400415047680 : ℤ) * a ^ 19 ≤ (919909637294889345288700814828131987627974319668400415047680 : ℤ) * b ^ 19 := by linarith only [hpow19]
  have hpow18 : a ^ 18 ≤ b ^ 18 := pow_le_pow_left₀ hx0 (le_of_lt hab) 18
  have hm18 : (1158350472955748052131608568028982841180458033156081457760829440 : ℤ) * a ^ 18 ≤ (1158350472955748052131608568028982841180458033156081457760829440 : ℤ) * b ^ 18 := by linarith only [hpow18]
  have hpow17 : a ^ 17 ≤ b ^ 17 := pow_le_pow_left₀ hx0 (le_of_lt hab) 17
  have hm17 : (1167494620642042436823472233643107772741103255892228855363916529664 : ℤ) * a ^ 17 ≤ (1167494620642042436823472233643107772741103255892228855363916529664 : ℤ) * b ^ 17 := by linarith only [hpow17]
  have hpow16 : a ^ 16 ≤ b ^ 16 := pow_le_pow_left₀ hx0 (le_of_lt hab) 16
  have hm16 : (957936730607885757170790731448521048409323677336545138813208606277632 : ℤ) * a ^ 16 ≤ (957936730607885757170790731448521048409323677336545138813208606277632 : ℤ) * b ^ 16 := by linarith only [hpow16]
  have hpow15 : a ^ 15 ≤ b ^ 15 := pow_le_pow_left₀ hx0 (le_of_lt hab) 15
  have hm15 : (647341491934484956322804042936904628486840170218111360785327167612387328 : ℤ) * a ^ 15 ≤ (647341491934484956322804042936904628486840170218111360785327167612387328 : ℤ) * b ^ 15 := by linarith only [hpow15]
  have hpow14 : a ^ 14 ≤ b ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hab) 14
  have hm14 : (363103128563666082844675258121215739079980350980022057769945836976991109120 : ℤ) * a ^ 14 ≤ (363103128563666082844675258121215739079980350980022057769945836976991109120 : ℤ) * b ^ 14 := by linarith only [hpow14]
  have hpow13 : a ^ 13 ≤ b ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hab) 13
  have hm13 : (169871365460114689789758075268960654485864010803919368146829720099280377610240 : ℤ) * a ^ 13 ≤ (169871365460114689789758075268960654485864010803919368146829720099280377610240 : ℤ) * b ^ 13 := by linarith only [hpow13]
  have hpow12 : a ^ 12 ≤ b ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hab) 12
  have hm12 : (66438520656324316482557191880510538339704984033429973489513299190463910209650688 : ℤ) * a ^ 12 ≤ (66438520656324316482557191880510538339704984033429973489513299190463910209650688 : ℤ) * b ^ 12 := by linarith only [hpow12]
  have hpow11 : a ^ 11 ≤ b ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hab) 11
  have hm11 : (21725879273286265057568599366635447029084086382664086819780584258630615183931736064 : ℤ) * a ^ 11 ≤ (21725879273286265057568599366635447029084086382664086819780584258630615183931736064 : ℤ) * b ^ 11 := by linarith only [hpow11]
  have hpow10 : a ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hab) 10
  have hm10 : (5927931931825661546838905059662683254551284330953024141366714074306241212731732525056 : ℤ) * a ^ 10 ≤ (5927931931825661546838905059662683254551284330953024141366714074306241212731732525056 : ℤ) * b ^ 10 := by linarith only [hpow10]
  have hpow9 : a ^ 9 ≤ b ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hab) 9
  have hm9 : (1343784702341260487628539066418765885467696846056882189623780967740322351129373987307520 : ℤ) * a ^ 9 ≤ (1343784702341260487628539066418765885467696846056882189623780967740322351129373987307520 : ℤ) * b ^ 9 := by linarith only [hpow9]
  have hpow8 : a ^ 8 ≤ b ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hab) 8
  have hm8 : (251356163376763730340692167543523609157923319463282457829388475228756076328695376201646080 : ℤ) * a ^ 8 ≤ (251356163376763730340692167543523609157923319463282457829388475228756076328695376201646080 : ℤ) * b ^ 8 := by linarith only [hpow8]
  have hpow7 : a ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hab) 7
  have hm7 : (38414095279693840009306863843048645615494510711243570523753456491922779036571276130633383936 : ℤ) * a ^ 7 ≤ (38414095279693840009306863843048645615494510711243570523753456491922779036571276130633383936 : ℤ) * b ^ 7 := by linarith only [hpow7]
  have hpow6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hab) 6
  have hm6 : (4730778805241889390411942958928061566660571900629358813154705533173127008525961840633795575808 : ℤ) * a ^ 6 ≤ (4730778805241889390411942958928061566660571900629358813154705533173127008525961840633795575808 : ℤ) * b ^ 6 := by linarith only [hpow6]
  have hpow5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hab) 5
  have hm5 : (460529322017961859650131374052220349161753742976996805138591910171508072069528594870405255135232 : ℤ) * a ^ 5 ≤ (460529322017961859650131374052220349161753742976996805138591910171508072069528594870405255135232 : ℤ) * b ^ 5 := by linarith only [hpow5]
  have hpow4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hab) 4
  have hm4 : (34482466198349312837947798524966147715596219106177581389637008627327421721609111475039884604866560 : ℤ) * a ^ 4 ≤ (34482466198349312837947798524966147715596219106177581389637008627327421721609111475039884604866560 : ℤ) * b ^ 4 := by linarith only [hpow4]
  have hpow3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hab) 3
  have hm3 : (1907126550520609610212812899807991869769347442542761113493482675853619746729578854615396489122283520 : ℤ) * a ^ 3 ≤ (1907126550520609610212812899807991869769347442542761113493482675853619746729578854615396489122283520 : ℤ) * b ^ 3 := by linarith only [hpow3]
  have hpow2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hab) 2
  have hm2 : (73035029887143068085834120114630887136644080788740317313871755812109961011436158116846836469777563648 : ℤ) * a ^ 2 ≤ (73035029887143068085834120114630887136644080788740317313871755812109961011436158116846836469777563648 : ℤ) * b ^ 2 := by linarith only [hpow2]
  have hlt1 : (1720821049150794978681916215522646501329498791751358955058606530760692853334092618251546431181285228544 : ℤ) * a < (1720821049150794978681916215522646501329498791751358955058606530760692853334092618251546431181285228544 : ℤ) * b := by linarith only [hab]
  linarith only [hm24, hm23, hm22, hm21, hm20, hm19, hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]

private lemma negR52_s5_eval (u : ℤ) : -8 ^ 24 * R52Z u = negR52_s5 (8 * u - 424) := by
  dsimp only [R52Z, negR52_s5]
  ring

private lemma Q52Z_2adic (a : ℤ) : ∃ m : ℤ, Q52Z (2 * a + 1) = 65536 * m + 0 := by
  refine ⟨1024 * a ^ 26 + 13312 * a ^ 25 - 2915328 * a ^ 24 - 35649536 * a ^ 23 + 3576701440 * a ^ 22 + 40852551168 * a ^ 21 - 2484940563456 * a ^ 20 - 26289823612416 * a ^ 19 + 1080884665680768 * a ^ 18 + 10485458211629440 * a ^ 17 - 307392882108181376 * a ^ 16 - 2700263455647932928 * a ^ 15 + 57986634466544869312 * a ^ 14 + 454010161527343879744 * a ^ 13 - 7215755631051441052800 * a ^ 12 - 49322684926884247145280 * a ^ 11 + 578198967600451386435480 * a ^ 10 + 3354270490518330558310200 * a ^ 9 - 28533022278470171832589960 * a ^ 8 - 134819406145202647757902000 * a ^ 7 + 776920682949361502779927596 * a ^ 6 + 2817280564082165689051659908 * a ^ 5 - 24464586529569073460378672152 * a ^ 4 - 53788919945228623880769710484 * a ^ 3 - 8433348816992486332306390191165 * a ^ 2 - 8405961291432326512935876641745 * a - 5376795817983513335473364683819335, ?_⟩
  dsimp only [Q52Z]
  ring

private lemma Q52Z_modEq {m x y : ℤ} (h : x ≡ y [ZMOD m]) : Q52Z x ≡ Q52Z y [ZMOD m] := by
  dsimp only [Q52Z]
  have ht0 : x ^ 26 ≡ y ^ 26 [ZMOD m] := h.pow 26
  have ht1 : (11713 : ℤ) * x ^ 24 ≡ (11713 : ℤ) * y ^ 24 [ZMOD m] := (h.pow 24).mul_left 11713
  have ht2 : (59103798 : ℤ) * x ^ 22 ≡ (59103798 : ℤ) * y ^ 22 [ZMOD m] := (h.pow 22).mul_left 59103798
  have ht3 : (168837530446 : ℤ) * x ^ 20 ≡ (168837530446 : ℤ) * y ^ 20 [ZMOD m] := (h.pow 20).mul_left 168837530446
  have ht4 : (301869527883235 : ℤ) * x ^ 18 ≡ (301869527883235 : ℤ) * y ^ 18 [ZMOD m] := (h.pow 18).mul_left 301869527883235
  have ht5 : (352765303341725547 : ℤ) * x ^ 16 ≡ (352765303341725547 : ℤ) * y ^ 16 [ZMOD m] := (h.pow 16).mul_left 352765303341725547
  have ht6 : (273361178777884978116 : ℤ) * x ^ 14 ≡ (273361178777884978116 : ℤ) * y ^ 14 [ZMOD m] := (h.pow 14).mul_left 273361178777884978116
  have ht7 : (139691507189168133889716 : ℤ) * x ^ 12 ≡ (139691507189168133889716 : ℤ) * y ^ 12 [ZMOD m] := (h.pow 12).mul_left 139691507189168133889716
  have ht8 : (45953550627455232636480567 : ℤ) * x ^ 10 ≡ (45953550627455232636480567 : ℤ) * y ^ 10 [ZMOD m] := (h.pow 10).mul_left 45953550627455232636480567
  have ht9 : (9304032562183584440503529735 : ℤ) * x ^ 8 ≡ (9304032562183584440503529735 : ℤ) * y ^ 8 [ZMOD m] := (h.pow 8).mul_left 9304032562183584440503529735
  have ht10 : (1046557702317891048673467092390 : ℤ) * x ^ 6 ≡ (1046557702317891048673467092390 : ℤ) * y ^ 6 [ZMOD m] := (h.pow 6).mul_left 1046557702317891048673467092390
  have ht11 : (115263611051859576681355816070430 : ℤ) * x ^ 4 ≡ (115263611051859576681355816070430 : ℤ) * y ^ 4 [ZMOD m] := (h.pow 4).mul_left 115263611051859576681355816070430
  have ht12 : (137495845262631738176372260519120315 : ℤ) * x ^ 2 ≡ (137495845262631738176372260519120315 : ℤ) * y ^ 2 [ZMOD m] := (h.pow 2).mul_left 137495845262631738176372260519120315
  have ht13 : (352236080655793330243665819775207598765 : ℤ) ≡ (352236080655793330243665819775207598765 : ℤ) [ZMOD m] := Int.ModEq.refl 352236080655793330243665819775207598765
  have ha1 := ht0.sub ht1
  have ha2 := ha1.add ht2
  have ha3 := ha2.sub ht3
  have ha4 := ha3.add ht4
  have ha5 := ha4.sub ht5
  have ha6 := ha5.add ht6
  have ha7 := ha6.sub ht7
  have ha8 := ha7.add ht8
  have ha9 := ha8.sub ht9
  have ha10 := ha9.add ht10
  have ha11 := ha10.sub ht11
  have ha12 := ha11.sub ht12
  have ha13 := ha12.sub ht13
  exact ha13

private lemma Q52Z_169_dvd (x : ℤ) : (169 : ℤ) ∣ Q52Z x := by
  have hcheck : ∀ r : Fin 169, Q52Z (r : ℤ) % 169 = 0 := by decide +kernel
  have hmod : Q52Z x ≡ Q52Z (x % 169) [ZMOD 169] :=
    Q52Z_modEq (Int.mod_modEq x 169).symm
  have hr0 : 0 ≤ x % 169 := Int.emod_nonneg x (by norm_num)
  have hrlt : x % 169 < 169 := Int.emod_lt_of_pos x (by norm_num)
  have hval := hcheck ⟨(x % 169).toNat, by omega⟩
  have hcast : ((⟨(x % 169).toNat, by omega⟩ : Fin 169) : ℤ) = x % 169 := by
    simp only; omega
  rw [hcast] at hval
  rw [Int.ModEq] at hmod
  exact Int.dvd_of_emod_eq_zero (by omega)

private lemma Q52Z_diff_11075584_dvd (a b : ℤ) :
    (11075584 : ℤ) ∣ 5 * Q52Z (2 * b + 1) - Q52Z (2 * a + 1) := by
  obtain ⟨ka, hka⟩ := Q52Z_2adic a
  obtain ⟨kb, hkb⟩ := Q52Z_2adic b
  obtain ⟨q169a, hq169a⟩ := Q52Z_169_dvd (2 * a + 1)
  obtain ⟨q169b, hq169b⟩ := Q52Z_169_dvd (2 * b + 1)
  set Z := 5 * Q52Z (2 * b + 1) - Q52Z (2 * a + 1)
  have h_65536 : Z = 65536 * (5 * kb - ka + 0) := by linarith only [hka, hkb]
  have h_169 : Z = 169 * (5 * q169b - q169a) := by linarith only [hq169a, hq169b]
  refine ⟨(61) * (5 * q169b - q169a) + (-23655) * (5 * kb - ka + 0), ?_⟩
  calc Z = ((61) * 65536 + (-23655) * 169) * Z := by ring
    _ = (61) * 65536 * Z + (-23655) * 169 * Z := by ring
    _ = (61) * 65536 * (169 * (5 * q169b - q169a)) + (-23655) * 169 * (65536 * (5 * kb - ka + 0)) := by
        rw [← h_169, ← h_65536]
    _ = 11075584 * ((61) * (5 * q169b - q169a) + (-23655) * (5 * kb - ka + 0)) := by ring

private lemma P52Z_prod_scaled5 (u : ℤ) :
    8 ^ 52 * P52Z u =
      ∏ j ∈ Finset.Icc (1 : ℕ) 26, ((8 * u) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2) := by
  have hIcc : Finset.Icc (1 : ℕ) 26 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  dsimp only [P52Z]
  ring

private lemma P52Z_hom65_gt {v : ℤ} (hv : 1470994536986573439 ≤ v) :
    25 * 8 ^ 52 * P52Z v <
      ∏ j ∈ Finset.Icc (1 : ℕ) 26, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2) := by
  set y := v - 1470994536986573439
  have hy0 : 0 ≤ y := by omega
  have hprod : (∏ j ∈ Finset.Icc (1 : ℕ) 26, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 8 ^ 52 * P52Z v = 39461982870963382004260093959896130870658314683681 * y ^ 52 + 3018514783535933351025863726173105069711372192003183368078846790145868 * y ^ 51 + 113225578288061464356957347992979265981178259196698444825877430812504744990473015759012462 * y ^ 50 + 2775903451814733270927659066945706648158397554061935168704642170998024443879498624939630473940241980553837100 * y ^ 49 + 50020900457065145622605122575756446218276251265708966285042281845948293689317328908291618624126261682831618227982477093668633765 * y ^ 48 + 706372524551923426489918905201382161628372951787691238974321787372191390907947190162523374630577140030852584818741452821348387851688172727435002320 * y ^ 47 + 8139382643430799705451742614307405113053784535576345723032650440535035226167436940801553800730155193390897507122058560288106739680857129782076107397831603239721039480 * y ^ 46 + 78679631504968843398290350082514855692621954855168486172434232305761566790903023523356137610129367624403083504872099528298874600067355043955133812378952976273845359456947323787178166800 * y ^ 45 + 651022358152082963187569816993682679414183720306658790247169220542281014953561229892013505451800380059510810405078206538548540897447238518212341781711278803725454005559619819805825703147905167528580298470 * y ^ 44 + 4681846069011615595009573198727324903311648577364574811928112436150706797297498875027714260862027269407003486009307150810042874920344224212852869363848099766967894602223362403971136527735594969258744742850237278822416293560 * y ^ 43 + 29613970959271046883249035477598619014682440236593299717684450928748527118993490879299371823961051995616486532417984490487214154696626994514882592981240209254061762948650870931450224362284192076205820894837642093101252136174199939241180250140 * y ^ 42 + 166327596271073028959974520400482531130133064318854987342946561989987846135691360257484904492704386299169341509490999689978221595011520667610114346978757273040012648165282041211158043055856798265224930247754881045790882333761510023936646023725112762624775039800 * y ^ 41 + 835945533671594029462065286749189827508060578464159941777068261364429682391682968823750901838756786077931183111733339409598256987092414883019047099351944306432130835114977383188268431049994724058443421652267900518881742577903436772597453903781434464237192103040352885258928502230 * y ^ 40 + 3783604040766893832984602690281810507549585390936989157533911687902197049533577406254662172693432926791522491720078312373821004295694866269142677341711982950499508375574439447948123367039277299926707020055289027418274171657411626276380191806351879482526689794611545182655945159846326950229267653840 * y ^ 39 + 15504341006389184843194240946567658149224532978298213261200764133850606886703360344135547623046732379649603073364704878194393323982484381327303711806977783585475348038541999970941531379056253155937498887454794623145818631692164944823869499750406171124358186805034433955855580634771539408372912000910691076149391787160 * y ^ 38 + 57777228997271020983834938848304116385047894123979534168166445951378008709542088421838829380065806112670485216350012164062940506895256330952172888534304389107152810137634050552173904969361858219042628246288888764572969044525868166835898425883292620051793141032070733946904178473840211071328603999515642376310875442880306922814749734800 * y ^ 37 + 196539347752293292536584818117254320185164074544059410464093356365248358680712595240826810847553131914812785551806263551000893980690556403645357686094079030643179109914817747904756912915190984388654142839692413007848694579652044757279380741251285366411166000206914885124255334078063272852389292469890989891179645169437001137467270894401346290962399168835 * y ^ 36 + 612229355675000078826838788646912377016849907022969118585476556894411143464680673232511031646437963038122536355328969834184047247351606907726535703006290702698484237909232183404095244582266859376752772252216023261017992742069909067014104817095243361261423647352148319661725708418178122011596968720897641017396950052710514170802558230877606452414101849553645255981542013780 * y ^ 35 + 1751139517518095694575615832339312750780578505826830084356069229895591964586247246167824629861409005863508147696329146673791191582582194136581705095282984477822497372282715539113635733773449362905934554925076305701437317554522792620017543392904007299476873268458559483280113659524890552750651304571328279131235841363253907257089807117416342084558790089846505565261940003747521902757041896370 * y ^ 34 + 4609535082536546034190761096809605988556181745416719749344128595612805809114255896260999491703913765195920677373721762047397233539815290185364911077052785595835269006577509770584068238457757870742185432189496587879277690514207207859856883221754063603956469067539595998737656557575643658966007021702152427790625193919913141772664727648017352371372184585317023620962508620137672232199094078739645394028162277300 * y ^ 33 + 11187991525357701640040907901715784177773128839832994254154608178707575451151385065065774331740661744353737930097906829831458146465257291752618104647566909448074207242385995080864608175045614229743827835132556875088501325654421979873392424237690061079345513266177663711260160266343129802285497523376022830553978767702618142338391650635249554545939703459979905199370658875576916397614825748219342987343847131096318718149963925463 * y ^ 32 + 25078056249376395935532827050749318200427704545326776499726574728081483565618074937042489554273348967755858554024610091390701029578020866600956541867650856699294240812446151050891512619490487730395316204008944410954794366577151708688862303049594888427844690858931360831910297341292937035173863202735560816928116098441414910403742085525924021867804543035988613046191731684942520276004804460660315512591658023628720621464665547082983805465777711264 * y ^ 31 + 51980917998787043491074881404486995022763094290923690758259945675966730910127043273674781348394686043085478861042405974049817243456621047588961119890177517519110741465824030511425934307033107153075659084916476481047624735684851461714577744246104433746314190486768106076532387928971274971290347724540357031486588661175503310434952326610055390892023387385326484274408516252605116874229260721789273613595163378665014706854545265367582013316576859305788917521375016176 * y ^ 30 + 99735190961429724307051104311061751865489809701031236216896711594929640128602394193802853380297441830277735214819037582950643358608072171540018126767189812129239088192183991900509252107263828792598219895085343777698680447893106093133774990721963298937157529052498464964119393049041825527372847276066610140367721021019634037065533621754616515399069870135213544081405339715994960870286044513994992628961528063217584224839322681185829329078474856936367615795261657299192826175595085600 * y ^ 29 + 177274487934904093527255916885093651483510241463414035593078671059390349511001979411061700193523479121890598039794116187231711182577661327610812199688953092164186796753931215982744220074915738504889692480001964024737136905626738009629147691532924223785017445744009657976362565587845541404402393743640593786366964738056835148262099438901727305809362299619211307904815611259056109613272616174126291364039695779512215234860917841877832239843906673865852838154065008027304130617145221080677468621285897060 * y ^ 28 + 292062179695256484048112211757766016171936013191774389236377480080037128032170618609682914711739626312144909738560333398527605981270867435602390064805662098458828264238849796496005100757795017058863096353682983184536870246044006473718011716574947350033753556178646729950770445825168496300752551122761564091404138066760471328837647389339901594810108424547235884707591917923843391791279428732264052317656937599534612447237633220818756643985281943464156209295128582408707698203384999626252411504951509231882004193989051280 * y ^ 27 + 446145788899502192260865131682825841935048966777543398290491284597824915398681231001025656730704140454564958443032480857469097610048411356364923421154532945900795383603056469559373280521910264107998880204821068553449123787108293182422649712312196122779787205605498480533124973824700540061625597370885875368241319232782690182366969994738613808664742644088589788376643677158329330386813021584994183189520994139370863216345641492452357056009184407856014190480677669528243514626861552176843643493534373268397274413071455763651644886758742920 * y ^ 26 + 631971424905150068252900146747227788658771678410394697483897339486161330834907430561950640850861854788385759418516004830437035046931708374702190198944943327020809068122225105987898834403633758515679703339752354981506635687245027977761887885760789258190730274179797530272897731470596973962859125816537930564808722176489264020454186001429499464124286866747553803548689125947029802843705293261075089891161220349030430336187145252866291204130293854956236763105002295297430090450162857758791252826128554341854565379207014098439783918897263962779926245654413200 * y ^ 25 + 830023672827764545248613690773320098512172311216976307006779584702683143157761067518712121183132792150356478659703806541717446197686228570551462752516488450105675540219736418769425094464019620698165381462266118742494827385950143016027540549106770297220500515896910003175090264846922612398205133105130288372508810740018029609923937197632312354795745595699589594001550272857779228147719149897522792544883633995612009637168511892395600631566536473483513283910587044584030984732428088535032137629618556367992738727813502387743919525358489646592315597323434678953625304135348580 * y ^ 24 + 1010449893764832516834483329205966770672487766374394397120859530473145625622444694082596637331929195583952883009202917603644265671841009394511833192814245489566394546267973222857732371012968524196133610613176111043746104709317338520307241770391880598847113452021212831654299302900806886890799868604420629546768822136937973942296482418818166892688067939672149568935054890762679743674829316543832008629183679143925974434319794021541500134659744434319378584472572706278521622566121864352826198049562487463345302658934681845350528874207528750070901094372521681498556383343538632932039388904023840 * y ^ 23 + 1139547476447161298016346491395407218531760117772293226283937432433679517706894471494032769536130764189512276268670173556722235494154677081206825854524568749724086754855918791812753580185891749550089546401909270608445322062132612321634904084479270548493453846483086885046913350328409110222460885158551580268404182414522677688661911938719950598133354320080919302264669876813240105287438361660785089867648523122361281862007223685445451497668265430303505338720159347315995753831096046046272550582266126032172407465908629227342022113324820674339290621111851994383288699375424386028491108281643604435396373067678960 * y ^ 22 + 1189609628219142747302230210456010390865356777950594359263744686847234690502707893498327896168880422967900933448419130245605783960993269284110276386566520213091133587307353358710869429991541451411657557751214794308632330816174077233654914635251119290105803400318058968761465186250267280913722475433895669438690657916499108961734169855810116147532684835450524688503198467954095192687237366283403900098957924403832329211916799644849535295396415830711244686781953710903175898993189200291066041479397320845182943153616819062666859561518129213088973508994642777163068953277404326902974138648701047634789255186222480340089611544535200 * y ^ 21 + 1148377954668648147849090318959018594902655345021550546461372229939315448833165430303363160110084780108785832770840607174395060593576079742218725933577634483027236122470855299216910544722917198150094269336108389361856475787072958430449269600725630168822278564469166954088058362029097896563091866860675201338708353209804829795571610795914452417692554075882720730446543403247514927031753930684814429893277407947582848134506457177141873502733498894704515246044475243453211317855886981010478888833843750987120364724795953506096630089762716810390007333835659661407656496245248641285884239445064589197870270961817152693001970769293772923055202168676695 * y ^ 20 + 1023792544068725032728343224523436791917731839676354851856892268329155622535935765101303174287606752450107732758012532478920435793988352640850617491815915502826175467319947281459931912780810208042345880664712661351068168412759633969480626236992601711101768673424775902222844155419261106359435028163554716166228611297120450490764069076670940063546228144221543185313470899693873054721530424062721232659590026216379036790391991011467721093194581437682562056343231305196729274020518589701203870674302339638630195338132088174346244116864798251603757730323026192807868826018004504727409375405327537113381209025343884137383556899311790260945391003179165706008423904251060 * y ^ 19 + 841584457274144852659730826656615447130385461194867821344522210663839093386242218973821735133947649755316164914321073419031522664320174109824271301422676013372075824065394744009179276884014061248515579783487665164242550366488703553171895203608422588668095336851794858552671576965495626999411343597729905323639498432770906163958015636085147548072873140623650353710308777874941536733946537047596908778855062449157920175781632689606791127764518129825181442641854718328698980163457213997531462243811009503169355470111355842470859137407089751925749123596795458239583121237625918062395762585736185581751521814872915105530156262487009591265138272678887425830559791776653883494405950240690 * y ^ 18 + 636668300089582665200686679819298758792400802371170270336634491660446111392644581083234289424733884824794692991023692630357340777750927143939116807875591918036316454511683596093049998681822027295113772073454417404114192169808548979644538971772316117368644204088686159191813988401885892906612615614158131371959044944139046816051815971522475981728325810441151924075887432042604104985497804426859392305858287858925728315178736401981973271150120930913399829656054209710249782274444379435965410324164835693082355373498054053970748426267079799198453768580234184362800000987657085362647025040427424789577422612605839308242987057925077844306634458008485361392308215362303159369266856795434402245824424367700 * y ^ 17 + 442252918115921543638534651895776274316891635282584627931615460085767111942202267950170286557765645153955626398019011198285895238617232767103245596550786288941852793072252063844883286976477484070309865772013728081024758644513125644707163269095043308216815112342235730164912355119186202139181824139459076882733141442320734429112745790642250086037458627439526756058496331604402708644491896578272797004599425547775201284021077128649796535198055085031224939957127636560356120509091499744654242023196557630675769611962865197968477531244465165844434938495178074868558890537712375374429650085978818302289683969336796192135488477065624996070907229740134459281116579983864948321748384272323550863939245613823671075955053426115 * y ^ 16 + 281319622276709616272596821598705512078155158402553111930157541539008584391244522461560175501807358807510295990182282270901882156895560611736583376324590689834129052051508442333717671598965502691377784444133861898937241805586876347198558818077301885018074307443258430633350133245581824275447057920338181776943969338237000773042267340289102195330241969912811121567342916161377708628768031811703563926720220837192746558584448604268217487326909869893549926776230937736747658566039647115723946150725562438718492394084110285057075382574967734308418077747382073592235807477654372873346069649217935115314521692259945807308125625979188908530022871098475708166939553226497940748064911202648529554428853600736665148490491505765463474439543442320 * y ^ 15 + 163349852966907707685537247434113961880249927118322680928796548181396484044891660461662552682096472865064267263734570858363133299505243646950231360165626467290070091033184538324701143960737515176203238871616325041382780472027420456780136442245614732455943559937570224317788173472755915304516406210483785037555805239374120091354705885382343308681560089311002171220703964522222972819275943013672799872746462677172316858092165679653037951638127197219667258969400618906178204457658560571451641497309476108342468479221025795248083193197498929002362265390993494362534853457291550808907865932379910902399523550899452141387762355410067365138358484672144303282109075964916890300117848542568827843417074129768687772207763586127530278212814337970106657199581232280 * y ^ 14 + 86256778939649680572508662203534445582024086127630669831863574255917777770150345475203436306764537108842649246300287286987807369224569709206343773366246442515523077541349866844243580484946635076239382943665113220428854505889133426780491175637412775146951831669871601754375513372801364250485051868192005390663317542398092432056180398317020493981476178913866426311899825960443849237336000355479574427888538987348502692458032057894253597173929409523598393614064202096177672643021071495733053131351739568939439391972432977833394773924533346369125432481497912488799725319239356952632496222401950736440452320051439798448849973001600262216081327617571156616952411675971870296563327128080486970841596874308315210038659509388575172475235380369895683861092115935096044019029205200 * y ^ 13 + 41237056444442040296354029637815570731246703494067685729537016092444006531812411658325992557095206611049080359168518908099284195364119272230461744628904139108337180209459349529075782455215153625425601632721358803217267230066093330955081002300273567813078570555678853191337170809587870027777895215453502069190056374872547613219234566997501627010504018572472607791348432834305137565517248597981787462219012720139189396281562004480396308175053944907345109025498038636860629600984453888805427928900628666589398700622014716214621389591858417196450083413994251201325665968352400977686466889864995356125227779466940026348585531044497555912226014069727203378101473609484986925908092846197707140179346707289607613851177865868544599248578645701970996717417069883160988945993662863106063805007675606 * y ^ 12 + 17753995536931086859100164229314923597273612667301041509414334676980003404370205539700725185312074546411154014153693843637769419939419654424515273990974696375965728322138277789328772793181244565602012418402554296733128643698062615110558723500680419705163880317741075499315640102187006504834758530869956464392226319288912970258695543646605770633542819254912555905477741989036739875533714772123764092757882105205589501798118670391739482852716928394551180665831285254390563779294293978152277956275913818874774882926759496457271486791430890911317149978998503758888011514351902190261759536227910693250709027480637973966555260117636151591377176731072915087065167559760678800512394840736651169706991631161343923879410669126888584637077835928813705511751559151637027096273513349623600957889760521991610679916333368 * y ^ 11 + 6839912735466809274345796918875371365003809321343479312376341063609543952158765969185679201098654708980479816799842803057963993230624071811947570490950331377678974074634858612049914677099048199044858361504419988970262627574673782255068369491729157798868264699917172650711242958636994470819655370322432923102880649952575723799938952395365636891969019556718816964620462197267589732308721069801904292808364048076874783941094974347593102262399661842725052908433732896412574553051641915337712467987314957817535221791425471241049055724730893645725927678892419533316452885055104981773735961904709148243213217078594843845625833684539287547960048753844983937879067559035846663651777587029365548163772922008097783900818866218033569869981528513212208015017652305965557833640827590157255379591548011357427336937894575832599286680899612 * y ^ 10 + 2339877736589899088792134776367379348875970355250003583084095186283708801660169438059575036397615546092383676482033866717164516216044592846155915116090583965344051146458184449538823247701326204424931514809705947568458563344756665595117473704214123161749002783011010253461392670780734982278125814292585806300836709934199196455717455835363035131553258836350492682365099406712951072821575805097869353614592155197656275647444112591684626264071825482217007263442644050693243172739160856658287861862685141248154353999336362348265812065190470649829882829519623556211103509719715094787256476661275992086102013689393893639585516517170913325386211249865564539748242222692471947734328831538039013058759795405531189256148749678659863387524814062235952349271533532321390048091856899275685953085656579865719711577085956801203481346818124713054518844399800 * y ^ 9 + 704034688855960239101926767103217476338635808896087450743191878805083056238193126420523119429236954696735976140129165938909458151298943119356617249180312749231644967230103606913396440550890889450855158626571653786410036346102133062030221579529551564159583806753548217174127646878571044010306695610310016988158425180917891459528603294952576287116027532181271124596385660967677850349180121161997659259788778838045836273551663359118765164295154243218710205676443622173537635912882943167577339001649317054547461681164368959890806121322685169616476933981172661594003191969931232511945993477496539053945970676535292988161314074804515793684753520157253122729418450975964675410492095217547103046605947270460408434308182604407495318959596127171495555022576584584256285923463305838466899121754587727126854645197958471446517255262170170084086826885528660695949801419750 * y ^ 8 + 184112209983317249228819109372271525052719278626769120207633970763479639607289528781459830138308467240552594018894646812338607327606982215334152150134561376986137652125204749720456484258593035629435194150131921467689516693378566508666382100355461474182787846332195946252934961316981380896479143021254058772827087329070337226169342590812928448068938936098705047870843900252731423363594882746670810967267405671177297238126400199252040781954212379820418992427851928315246591751258282951435733867355944579899180565701900119007307264371409337516197016523070409829795505763404984870070107513910224315057181345289353698241453604831313698887030216450107566643160897967237148150705640547804906456405636724671543989444831910661313246836192955595042839887601300575579668238273783123893521695509681807782619410509587076784981650926067650768431695680164533236051410986792895591753846890000 * y ^ 7 + 41212964903171560577106997472409940161771584494362179733972805302346093537964707541098372451403436089584804413717249775111505073061484220981994356587833990398958012457838555802929824826772522817218327457900875730183629022101225337408931984317306190943708140064228234420486864539305095661466300276393916527156528256868869136402077828215384412362830361612172736340969943059434611562514282799475984558115072549478224294609864775176849817519477066066361823304488552372077843439472075128930643785067123701626221845765404145194099324353968659499863093122811294864420288970941508094817929575740585322930479305816778344440784152000411709462594417891689716992475966781502877931152984802901052662701769053360207361039332945468260478455100182476608757708472241224096528928496795052797593286611789627429947280969960311853543422802074419649980115903059841476362081194561436290193966683207537806089874235000 * y ^ 6 + 7739239943691670365373489595085203002205220710710039294931198678236493677405955457889789579155690244084621060884506753888346498596737578398682006568189168612766553456116270292077466748435421405260702142226234567135376202026664416626294898363278902271915687953436106985661837192750771559015176431983353529374223742139158218929377018583053869944884070619293922008878897065020245767473058123018344003800350713159415268515163496853551385373407024361630566308290046068622739066076488858295725434335156469611176298426021808993612626798544481778296541280871744434320400590108647211541822574946308041778805124345448701117793384311167694807995452072337672062972237434236979193736281506321136853265617886003385343679191457263075840320826790727168568103602553958996297872965133728097760078539410851900101267502898654323824850735766627874663492576520509463581574497489927311925411140558519844910808041300015328495309250000 * y ^ 5 + 1185872883083200348194956706421259668884662240571487086272414797470116841707489465028634456291047934769723762386380058585261361359143387965129529938079355124315071419364580697658495739233543505524606453088762015426715035077446835259997899811812610872356401357812906340979616423343479039233592688832663955151528260997962229202218615183066769349726253333425690717338938087431791256105949217144217595648157181235757083748843159178845950913000840731255316057824879575691379054207613745862002888140252828310569734214296299935231177737488704692358423110252363612572095482719025004995091895060963535381860429614802609977200578524158250658800673124751922061547547961804495613863627223670137923385881663457921658655545805463431612604705878698951710606600058561871321752109978795687503045351384073694871913674361179154912289839699477754750811605562420839695850650296850950539938228751117122203833655396183964006662810969982750053416953125 * y ^ 4 + 142401023067420835434148299473218321275521174059777976323040163959659778742676293804548469895940802128455826655808063056911564263244772247864142853215284225642911820538962091371609587154832535429483191544365075493995145290412049025628988334711995459163239206201275758527069942836462350394807626656675924672143343874851060740689481705674838457270883434492994269621101827318094974591802158340837966796825822333584796693753395375522541233844168404128135703348517226720726619448300832258021541884181842448566666208484195564097406264024372781813066462168952398813290945388690446672476927792199232282080280171275151753369266620831903549209801236768407953507733178657367999922239408808058728714499480899744611827729704637572169593721347474853930916520515833922849185668550025347320049573339849070737112994241444647194174820434477331844303907984865295135309780640944357517220183509750890283754541813528232930552745835172909012470713843355761046667187500 * y ^ 3 + 12568267619608504534855862328798990574967427492403481027657759894721629381440694692585764289475297104484185610810696418051623103821610604799210398872328236224101687070061876456276756827344196780241100762313316226963256387897133679978986580188095395047060468648911317680377703211044688862355112031239955815716869870367891808411537370940155011378108794680246654095523016406114660103522956428566001026795370556255252246669507503077145290697826580110545677987521432732083876748007766122583799049796557661968510066673916585700340023927329595650810028881939908641436417601399502124972637129393836959437585615405320320610041907897472123542627811300845365646738330182056649852107477509723931675003960138398633924809878834791860924689659104693224760440297403833686114535712742531996990836533551911964827593198948119633514844099942313157923850161837499004817445878396004142445801812890053459941707106801493413103685202479375140761701046299336883193147104991273833617968750 * y ^ 2 + 725013843444288456378576517091426987197121479395780090774307466065197461583882853180055341899554694202453386597377790921665716971882850259852705615248377252980802929404527512654048717886064745907353981436745713357558827153431878084943957032760871418874616890112255251520710782957468508201741308073240058540171486150340347495648623288972840756144794009468797792081172815813573995446147163574726262440557141738955122762086793945109898582419553318610180088698032005100513919958957179732456045009945885748556227703593088742117502294886838093507599411413179854808612186700255382015104772523404675631036824256273739709930328878637730558980158002721759353325562561590250643880759079296738691313983748949889360026638749304812400704404487809900668952151255181932661886079029879245194586213180328229053365623032098484226930548445922026046475784609178215788866481653958354622129908305188127944294375106777764324018008058812826629930946450430137477287134321628156821164080169087874179687500 * y + 20509450056657445011349993681092559336880625205642127336688838312140019399983067606960870718082575568405789724504228851098546857455424266212144060900458966714323746430009439024840259430104070019566627779982849893299027253966410485827343217388860216994473233611709983139807173338661919423509608113895673532257723461676933310294175412974467459057163007389488887650619131974687005848843071898592970596105707316161637431660086727869528497971235264893544485941634607622230221646267195164055633666053345264683051446404735812078120908787476628187521684238801090398268699267343236791179290390952892496900059322712141417561093570986060965818028944906027083591672954234659153014121954437142394217326479718735625024348222375092704430590916616052773769108973799137002103061849357254772183724231295437331882910711432049971192356901222473539929102044515068752550723965663388365272665468778507109553365840375573078085525987493027522679538606219482005132105811370517101962471895799790288231945132151457275390625 := by
    have hIcc : Finset.Icc (1 : ℕ) 26 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26} := by decide
    rw [hIcc]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have hv_eq : v = 1470994536986573439 + y := by omega
    rw [hv_eq]
    dsimp only [P52Z]
    ring
  have hpos : 0 < (∏ j ∈ Finset.Icc (1 : ℕ) 26, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 8 ^ 52 * P52Z v := by
    rw [hprod]
    positivity
  omega

private lemma negR52_s5_upper65 {v : ℤ} (hv : 1470994536986573439 ≤ v) :
    negR52_s5 (9 * v - 424) < 25 * 8 ^ 24 * (-R52Z v) := by
  set y := v - 1470994536986573439
  have hy0 : 0 ≤ y := by omega
  have hdiff : 25 * 8 ^ 24 * (-R52Z v) - negR52_s5 (9 * v - 424) =
      68433037799563449529883244140841122512596531203167235852729057280 * y ^ 24 + 2415950994061284357285655822812747626415415563894844570612014036351888615742982062080 * y ^ 23 + 40869283209751454422823786004071025018408049718067341144847494371783905671983909859402407008365278396416 * y ^ 22 + 440868943768744191504732673271990991378574887741075953603473119397201319734141299062261161437934108167018930577235528122368 * y ^ 21 + 3404707991007033602258991530801320888547856024551887807444340483843401313269847253703135511365554948771536678734715988629957806763856656596992 * y ^ 20 + 20033227419223512151879856051392918917684860509440848577839173655445731477064137013854893381246939510709556168674224836532444383276519322313281256680928858603520 * y ^ 19 + 93317765624310156390091467332445732614245945994270854734172574962217365180314916017192675499955082022998389909615878503792758824055370565006256453587564231906069159974488647925760 * y ^ 18 + 352979803124109508553747192516529894308549176868981485576388313623923880179456395362950934195036049283613311931536611380429547215327552148492310680409108428644451669867330334502132718980510269833216 * y ^ 17 + 1103366644382092794829543968890204756992148445276008453309611750501936642952394069987379773747487506378568904012320886980680435736312088020347586589300893217453962976187955805389213274284802680695480697793296853106688 * y ^ 16 + 2885415655429805906249172530171288012247313624914346020062793616819422444742263411404948141748314976742433012223412011597247125853219082475974026835905605644589272946320393159895092455373755763084997420317093246306442885040134131023872 * y ^ 15 + 6366645999109166498632325523651025050685177423940913763284545848705166382653008103134300266844812485590562098270117128573673112092250837781566542312694635123612980874679928937071449547877885750335198719643979395989646196197328384774172839941671149895680 * y ^ 14 + 11919474615512556432122521005582352215162103733136151499101865574091000277982030981341465447952609917354531732222326180039289475130059917492923795463934247129910071307039594785214630405945860192520520179508965727220226357633740279304583097311020820388277209427361618984960 * y ^ 13 + 18994605546766534114671917897734009211974586699700735704690883811818356802217915797045595111291035592112023993228268366112425725292955846291059144248292738222897719502731051660826040738000782450702531518018810902324493303153363788580535887553452133716695080782354454445423111561075802243072 * y ^ 12 + 25791656299853942277287929432458481222554432032791824493152975530495431309330006572739394646006947664293628602707242971762172670150152208918590025499850314083316704484986413262290116802917781780984906760628003257405690457733224902926529533999688466100220978233532143579925377940179131222577223156359260798976 * y ^ 11 + 29809517191866099082373675811801845844805404433303426728984430452301212867064641076163695126051364829574474491326299799415358727706144344492182863177486172144667694954844223558590145664181823142581943535950978299628377737667495052846600700283446615736715990213717205774902841603342551276200748687743819159257198624703506284544 * y ^ 10 + 29233091292961582189810167485738671748930167889949873566747819333666958219151624686423798437076722289084535702854137616553533571312311181673314153772010601668974880443446962216164217113611761962957278783359626660443497771014373722090729439810946574553568752767089531625437539502654465587491500187797098161541022713459711601183537120527809249280 * y ^ 9 + 24188466145036642913600851435114836102118956530835654194726063361244601671295364578433001048301655931091007762360012466512851252527112171167841849463561763873298811066791816899126026515855146131341343023296942930072641170778042975858269766915974786182654034782045137743779420737960610603732432657999317520023966301519878725995002238332560533949578375490543288320 * y ^ 8 + 16744047791733451046839457000606043171574586648202339322648705314116267727049720264805010828174675963385294550302350024400522356848656986891957234220479178514616649080077257577712552655709645236963896969610452034078128781910295355325518631223379881429271727741115777139150513274790651565186977852514423051640282895763152573826345506111372384782938882151014554570205250071962845184 * y ^ 7 + 9578489988931890938720335289667715269148582078983298991599010375585065648580696945047929182241363774113323081375666789299328657280852909609497904677305420075218870847068243482109666463863846653391200180822163195416168889305392676726339368913480386540964953812819175339527162309553440592034767659462893376603707641644793291644670991509078743319346895599793550926342073562678352538935516330718134272 * y ^ 6 + 4449444140936651322888357354750139029906739968224417160355947142660482219984890992574492944001893966868175982300088521183411793812578270645455876924855428523613586058044522546144238280593526635848210617099282046706830130037287666573362009293050970965777004312003223052727389208137922348376517022995402459625647734396118070222158640935600698695083047836831722315333850389149941346507957729036070668358372281043386368 * y ^ 5 + 1636277005986182856467054545904682885092236532623543299512067300890887850109018415996876687727863066416986363249826240427884510955845685480455604974472786171416906189854991041921416947398431875978241264830073786394849372173233378681465412078509340407183800010520207851816903702499895108377440648843231411407597161236557249618019201209412791074625545244040663301921521131741641448956318932408652968364245054316142193603197002346659840 * y ^ 4 + 458467530819508896440442192043294101179967609886991335452032719782646700267533166708637886279961592560100089747940285876300829545219515520028596040141940999792279931207692343190311552629641797274563582530239886152185045099073955080378214391273596552513642247022953301866828488576696123803973402975000570321146120450461053531688371531305754747028434385929585414525973688981566252637948018758188111760902907120327503765553367700549784961620448200622080 * y ^ 3 + 91964077257439237829689321932530440579950281306382822300718453869044856538023280260591182697194309508880628585061914025255652579013032468261003467361931066319835535943718238043892936407340872063759838360135113178450321335564701838332028043339039014717534458315970045501974559594041462069299958190340728100592383508341938618871565510867701748454601136975223039165688283087499366619444266123142698650612692738480752259758752735196834306120424114891580600619340647104512 * y ^ 2 + 11763361325626460883809652899084579448702651801358097950551033082916264440234927007357208366690881404030185324072179309985804971025329710285181182781636841221066696704894419117296995651952564761408883940832320830975134417251795019771089815866857633847525244344955335815536289566986727646176670617514619755991629001040781374485502298953342576440101042710144268203347035913999862341654957860935754283570532083053211818152711307033439772325160509239007468911153507938256006633105072848896 * y + 720993343608152523930192775922876485977164379944645789620424828144865638664381320557368985309549149861354954783424625655924738497494640720522948443555979814944710378693073137033688385188431220178996031515412854974975783585103518561575137269721704694091250066555562132654453010862314747084312768516440108526090194093885001751446044521581961312388072098226192007791107792854690080342418552778364963398137865570883036992727443163334082301478863770539315496240435829716270550124725828203373469985818804224 := by
    have hv_eq : v = 1470994536986573439 + y := by omega
    rw [hv_eq]
    dsimp only [R52Z, negR52_s5]
    ring
  have hpos : 0 < 25 * 8 ^ 24 * (-R52Z v) - negR52_s5 (9 * v - 424) := by
    rw [hdiff]
    positivity
  omega

private lemma thresh_52_pos {v : ℤ} (hv : 1470994536986573439 ≤ v) :
    0 < 11075584 * (10 * Q52Z v - 11075584) + 24 * R52Z v := by
  set y := v - 1470994536986573439
  have hy0 : 0 ≤ y := by omega
  have heq : 11075584 * (10 * Q52Z v - 11075584) + 24 * R52Z v =
      110755840 * y ^ 26 + 4235952125063334258911477760 * y ^ 25 + 77845389961298427332812994448506317208197529600 * y ^ 24 + 915071680430373756452673812855783181429489073483552067207666073600 * y ^ 23 + 7727068864367449358573338449263455289379235930771285883821211115041712385846454255616 * y ^ 22 + 49901968759269537686568550646680425308272765100708230753031782121774309068799938467560269997324975996928 * y ^ 21 + 256208030622513880038896694767389722815794967659283155673415521537605156483825195836066556793756608842397613304110561361920 * y ^ 20 + 1073214368119836564518002806158992833563446169504536007319607432939029050447554186582291695463540504064875180063664088555945735608066774138880 * y ^ 19 + 3734772871456707807152893276161114332536461692532790680019284963041051787808429770873246296127790424987169326124709032293819875873367762556258459705015795712000 * y ^ 18 + 10938498660419195521759774210966123131544374545223076312973281218024158254042388324051838320943131152485826103409653202746846286451124031121783185928994829150092155657185757495296 * y ^ 17 + 27215494782937916272189689657978404006150925214318934267733173197492401973093022893743094470952318383532879342723601795278704750414512827599485282638034407409020909433617813894759164032535125557248 * y ^ 16 + 57902239276987117549816021822238607932493010758477799487045468353570861733077032538186833697272847377682595873643763581148515380505741750926215333338481078598704700930142458661967237118811460017843371551109960171520 * y ^ 15 + 105802296776433319670829479131190273447636749338311428264364082436279849954574673493943112337802717306937768670875136405879132416721190434302226897325561268467727802917098686438696530152137230672609879439387909981695735366500556472320 * y ^ 14 + 166457178654241064958628813465131307564356184488002846366728838924345409439774613940280289772389250407180784844544717519476150802184442813013092206842097941724923955947279296969290274409387734169121685332298897083026667327303755790296866944991792988160 * y ^ 13 + 225667073545350638675444411796791475527861534235680884699370960126485157673997073993378476685854519421471488888242812682227645507805175251644635870099305562707549714060166811272043351938329593056284434333475011926276740668124632767472438172294118502283128206022022266880 * y ^ 12 + 263408699699750632892929816105480042220704219596251064966999531865248611014270826806807339479011226202882938869118612030143746258836812398850511619353330375225596616421086819889551203161490183095033310145768153456309264977965790540348874203167984361746132005837924446127914828817990942720 * y ^ 11 + 264052128202778985437565920519870400601770624787857757012374776001833181413703663157206693542033908358915219977939304570215417927574849670779351689810363012677391472117264803612103885147867208419764337824801151844051380778156146007319102716461824988415761654626621114458401000125713222287935929146954219520 * y ^ 10 + 226326390714106441608031338434232408394214441522444782985708471212712468740593593473962628555527942578439821824846597674292804350902999172377060130344771248957735373893631980652146874732974189887034895498133853167681980751970681380109950338140311226610505057216533653780184956338168359745610892928603607373440927987641876480 * y ^ 9 + 164777981558873799077972585292605610172586701558843537896498027608346780943051122638969077284545058501934849962477563540608748019587856302576519688862091773093848444826257858500864876946855212925266340576041191039243220395204965641310249875545131980465025963954077504966817792969004487620046572855622219793798809739560271155257768972417761280 * y ^ 8 + 100953230949875437357526001449071764149989272358160781050716911492625253582984704221309426101829907900433822247878691026757630253659245439700204486706513927561842069405562623139676355972600471936782354593128611745762514116916747325757059466204423762335092465189199134222511243419817045635539788185470818501079109391721354087194110681111812405493514154864017408 * y ^ 7 + 51375245106606168251943662280231033473187919029617029126519747231422179634609805870069523971383783496051487685931987682066429917161746443034122606766023895413187766624655834460728889293456115315739494208061946381754557201765297703795105264107208439845979324812845344851460886745699306206404788740043571931250775352809135249168353702635922039363581804853735284163304314544062464 * y ^ 6 + 21326611532451393565117624663378387525073779472344877125103535819481116419192411805909455686896635324393994721656450920024807540547762121940350033442810379213324761577692000602549804551398303956885971678966189455271401449846677985981525540340561547788585419230640285481398388725067449189311936763695391162074949778012394641305930695937704412233609957139098273752161770222102370551297193625518080 * y ^ 5 + 7036616762599769495223572459396489589913545780589442793493672540469894707332244191405736140324907502302432123535108125828729893045321289348008578274946887041298534727727918481528037692620733090372360774522664254214814155428306194663094746805833004129240796307859298189705428170066181775928154990668891557212369085964324996551404259423060399665034992045175374407590452431935333792073275429127370492706784878264320 * y ^ 4 + 1775156925997504663184337083313199312407804911861126688366310841709532113477578265857604050607229012237661674642951717293077096306013488562342417957722549368686523966014943625050265733603366008378715276467188426837014465464651705893933972244515980356322723564173316839381032744149364364502019712907504259592618767541437478283796533507436223596426404967922384968326893876509780236531991703541370556512842004812048960223604543324160 * y ^ 3 + 321602552756968172800627868621965504617589412185063964644777567811658621237998233530684965518296571108505681931668573958452669712003158042513951684113523140562048141820936474507622977714781132623378832928299073724807587724728559527440991771423888073011303411246833134192112041943723177885524760359151938546559482563015638903512913177610551008250775154236683711014121002526822950076496545133155674464285797881880649041671630144972140971478849945600 * y ^ 2 + 37256231975080701041469107409093398919917840634562458647930537514931415696699248473174871559398364308832746634875556799221351365819743010193647674611543636394649899596012146871881978427743398398340247216276881779482937183314892156872175915301920140224983963442320436636605401778243442365953710773102326877402455745687356765993531848839163229265998132114631565402992809090403199113767873112528637420320417799298576392443680801764427736807636416766125481399628595200 * y + 2073074888574608171205821009924570268134946356316961328992021944120835217365696388277867166313444883438148583249894217405416128894337074112996500188656163481956331154200083281151214724170512161652588485430050174468276104709244597359522975305688517693957369461296080942444400046430465784203837742169982403335785495132688040401473678325608327697647152908191292694151463371021045728427637627817321559452358884593704592637867176597892735512073247048086073588795115342473192680030470144 := by
    have hv_eq : v = 1470994536986573439 + y := by omega
    rw [hv_eq]
    dsimp only [Q52Z, R52Z]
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

private lemma asymp52_excl {m n : ℕ} (hmn : n < m) (hv_ge : (1470994536986573439 : ℤ) ≤ ((2 * n + 53 : ℕ) : ℤ))
    (hmid : P52 (2 * m + 53) = 25 * P52 (2 * n + 53)) : False := by
  set u : ℤ := ((2 * m + 53 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 53 : ℕ) : ℤ)
  have hv53 : 53 ≤ v := by omega
  have hvu : v < u := by omega
  have hPeq : P52Z u = 25 * P52Z v := by
    have hzm : (P52 (2 * m + 53) : ℤ) = P52Z u := P52_cast (by omega)
    have hzn : (P52 (2 * n + 53) : ℤ) = P52Z v := P52_cast (by omega)
    have hmidz : (P52 (2 * m + 53) : ℤ) = 25 * (P52 (2 * n + 53) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  have hu65 : 8 * u < 9 * v := by
    by_contra hge
    have h65 : 9 * v ≤ 8 * u := by omega
    have hprod_le : (∏ j ∈ Finset.Icc (1 : ℕ) 26, ((9 * v) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2)) ≤
        ∏ j ∈ Finset.Icc (1 : ℕ) 26, ((8 * u) ^ 2 - 64 * (2 * (j : ℤ) - 1) ^ 2) := by
      refine finset_prod_le_prod_int ?_ ?_
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have h2j : 2 * (j : ℤ) - 1 ≤ 51 := by omega
        have h1 : 0 ≤ 2 * (j : ℤ) - 1 := by omega
        have hsq : (2 * (j : ℤ) - 1) ^ 2 ≤ 2601 := by nlinarith
        nlinarith
      · intro j _
        have hsq : (9 * v) ^ 2 ≤ (8 * u) ^ 2 := by nlinarith
        omega
    have hgt := P52Z_hom65_gt hv_ge
    rw [← P52Z_prod_scaled5 u] at hprod_le
    linarith only [hPeq, hgt, hprod_le]
  have hR_bound : 25 * R52Z v < R52Z u := by
    have hs5_lt : negR52_s5 (8 * u - 424) < negR52_s5 (9 * v - 424) :=
      negR52_s5_strictMono (by omega) (by omega)
    have hup65 := negR52_s5_upper65 hv_ge
    rw [← negR52_s5_eval u] at hs5_lt
    linarith only [hs5_lt, hup65]
  have hQu_lt_5Qv : Q52Z u < 5 * Q52Z v := by
    have hsq_eq : Q52Z u ^ 2 + R52Z u = 25 * Q52Z v ^ 2 + 25 * R52Z v := by
      linarith only [P52Z_eq u, P52Z_eq v, hPeq]
    have hsq_lt : Q52Z u ^ 2 < (5 * Q52Z v) ^ 2 := by linarith only [hsq_eq, hR_bound]
    have hQv_pos := Q52Z_pos hv53
    nlinarith only [hsq_lt, hQv_pos]
  obtain ⟨d, hd⟩ := Q52Z_diff_11075584_dvd ((m : ℤ) + 26) ((n : ℤ) + 26)
  have hu_eq : 2 * ((m : ℤ) + 26) + 1 = u := by dsimp [u]; ring
  have hv_eq : 2 * ((n : ℤ) + 26) + 1 = v := by dsimp [v]; ring
  rw [hu_eq, hv_eq] at hd
  have hd_pos : 1 ≤ d := by nlinarith only [hd, hQu_lt_5Qv]
  have hQu_le : Q52Z u ≤ 5 * Q52Z v - 11075584 := by nlinarith only [hd, hd_pos]
  have hQu_nonneg : 0 ≤ Q52Z u := le_of_lt (Q52Z_pos (by omega))
  have hsq_le : Q52Z u ^ 2 ≤ (5 * Q52Z v - 11075584) ^ 2 := by nlinarith only [hQu_le, hQu_nonneg]
  have hRu_lt : R52Z u < R52Z v := R52Z_lt_of_lt hv53 hvu
  have hsq_eq : Q52Z u ^ 2 + R52Z u = 25 * Q52Z v ^ 2 + 25 * R52Z v := by
    linarith only [P52Z_eq u, P52Z_eq v, hPeq]
  have hneg_t : 11075584 * (10 * Q52Z v - 11075584) + 24 * R52Z v < 0 := by
    linarith only [hsq_le, hRu_lt, hsq_eq]
  exact absurd (thresh_52_pos hv_ge) (not_lt.mpr (le_of_lt hneg_t))

/-! ## 4. Main Theorems -/

/-- No integers `m ≥ n + 52` satisfy `∏_{i=1}^{52} (m + i) = 25 * ∏_{i=1}^{52} (n + i)`. -/
theorem no_sol_twenty_five_fifty_two_Icc :
    ¬ ∃ (m n : ℕ), m ≥ n + 52 ∧
      (∏ i ∈ Finset.Icc 1 52, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 52, (n + i)) := by
  rintro ⟨m, n, hmn, heq⟩
  have hmid : P52 (2 * m + 53) = 25 * P52 (2 * n + 53) := by
    have hm := prod52_midpoint m
    have hn := prod52_midpoint n
    have hmul : 2 ^ 52 * (∏ i ∈ Finset.Icc 1 52, (m + i)) =
        25 * (2 ^ 52 * (∏ i ∈ Finset.Icc 1 52, (n + i))) := by
      calc 2 ^ 52 * (∏ i ∈ Finset.Icc 1 52, (m + i))
          = 2 ^ 52 * (25 * (∏ i ∈ Finset.Icc 1 52, (n + i))) := by rw [heq]
        _ = 25 * (2 ^ 52 * (∏ i ∈ Finset.Icc 1 52, (n + i))) := by ring
    linarith only [hm, hn, hmul]
  by_cases hn_base : n < 798
  · exact base52_excl n hn_base m hmid
  · by_cases hv_cut : ((2 * n + 53 : ℕ) : ℤ) < 1470994536986573439
    · exact checkChain_sound cf_chain52_ok (by omega) (by omega) hv_cut (by omega) hmid
    · exact asymp52_excl (by omega) (by omega) hmid

/-- Official `Finset.range 52` formulation matching Erdős #686 (`N = 25`, `k = 52`). -/
theorem no_sol_twenty_five_fifty_two :
    ¬ ∃ (m n : ℕ), m ≥ n + 52 ∧
      (∏ i ∈ Finset.range 52, (m + i + 1)) = 25 * (∏ i ∈ Finset.range 52, (n + i + 1)) := by
  rintro ⟨m, n, hmn, heq⟩
  rw [prod52_range_eq_Icc m, prod52_range_eq_Icc n] at heq
  exact no_sol_twenty_five_fifty_two_Icc ⟨m, n, hmn, heq⟩

private lemma prod52_pos (n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 52, (n + i) := by
  apply Nat.pos_of_ne_zero
  intro h0
  obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.mp h0
  rw [Finset.mem_Icc] at hi
  omega

/-- Full unrestricted length-52 exclusion (`m, n : ℕ`, no disjointness assumption needed). -/
theorem length_fifty_two (m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 52, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 52, (n + i)) := by
  intro heq
  by_cases hmn : m ≥ n + 52
  · exact no_sol_twenty_five_fifty_two_Icc ⟨m, n, hmn, heq⟩
  · by_cases hn_base : n < 798
    · have hmid : P52 (2 * m + 53) = 25 * P52 (2 * n + 53) := by
        have hm := prod52_midpoint m
        have hn := prod52_midpoint n
        have hmul : 2 ^ 52 * (∏ i ∈ Finset.Icc 1 52, (m + i)) =
            25 * (2 ^ 52 * (∏ i ∈ Finset.Icc 1 52, (n + i))) := by
          calc 2 ^ 52 * (∏ i ∈ Finset.Icc 1 52, (m + i))
              = 2 ^ 52 * (25 * (∏ i ∈ Finset.Icc 1 52, (n + i))) := by rw [heq]
            _ = 25 * (2 ^ 52 * (∏ i ∈ Finset.Icc 1 52, (n + i))) := by ring
        linarith only [hm, hn, hmul]
      exact base52_excl n hn_base m hmid
    · have h_pt : ∀ i ∈ Finset.Icc 1 52, 799 * (m + i) ≤ 850 * (n + i) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        omega
      have hprod : ∏ i ∈ Finset.Icc 1 52, (799 * (m + i)) ≤
          ∏ i ∈ Finset.Icc 1 52, (850 * (n + i)) := finset_prod_le_prod_nat h_pt
      have hcard : (Finset.Icc 1 52).card = 52 := by simp [Nat.card_Icc]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard,
          Finset.prod_mul_distrib, Finset.prod_const, hcard, heq] at hprod
      have hP : 0 < ∏ i ∈ Finset.Icc 1 52, (n + i) := prod52_pos n
      have hpow : 850 ^ 52 < 799 ^ 52 * 25 := by norm_num
      nlinarith

/-- Direct interface to the `k = 52` case of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem no_ratio_twenty_five_fifty_two (m n : ℕ) :
    (25 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 52, (m + i)) / (∏ i ∈ Finset.Icc 1 52, (n + i)) := by
  intro h
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 52, (n + i) := prod52_pos n
  have hd : ((∏ i ∈ Finset.Icc 1 52, (n + i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hz := (eq_div_iff hd).mp h
  have hn : 25 * (∏ i ∈ Finset.Icc 1 52, (n + i)) = ∏ i ∈ Finset.Icc 1 52, (m + i) := by
    exact_mod_cast hz
  exact length_fifty_two m n hn.symm

/-- Bridge theorem discharging the `k = 52` branch of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem erdos_686_variants_twenty_five_k52_bridge :
    ¬ ∃ (n : ℕ), ∃ m ≥ n + 52,
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 52, (m + i)) / (∏ i ∈ Finset.Icc 1 52, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  exact no_ratio_twenty_five_fifty_two m n h

end Contribution.Erdos686FiftyTwoTwentyFive
