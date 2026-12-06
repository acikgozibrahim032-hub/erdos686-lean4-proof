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
# Unconditional Exclusion of k = 30 for Erdős Problem #686 (N = 25)

Proves via exact scaled polynomial square-completion (`4194304 * P_30(x) = Q_30(x)^2 + R_30(x)`,
`S = 2048`), modular congruence (`60750 ∣ 5 * Q_30(2*b + 1) - Q_30(2*a + 1)` from oddness,
`243 ∣ Q_30(x)`, and `125 ∣ Q_30(x)`), Level-1 Taylor-shift positivity above
`v_0 = 8476415143314461789`, an exact 15th-power sandwich (`(x^2 - 300)^15 < P_30(x) < (x^2 - 299)^15`)
feeding a 31-window continued-fraction lattice elimination across `671 ≤ v < 8476415143314461789`
(`decide +kernel`), and finite bracket verification over `0 ≤ n < 321` (`decide +kernel`),
that no integers `m, n : ℕ` satisfy `∏ i ∈ Finset.Icc 1 30, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 30, (n + i)`
(nor `Finset.range 30`, nor rational quotient `25`).
-/

namespace Contribution.Erdos686ThirtyTwentyFive

def P30 (x : ℕ) : ℕ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) *
    (x2 - 529) * (x2 - 625) * (x2 - 729) * (x2 - 841)

def P30Z (x : ℤ) : ℤ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) *
    (x2 - 529) * (x2 - 625) * (x2 - 729) * (x2 - 841)

def Q30Z (x : ℤ) : ℤ :=
  2048 * x ^ 15 - 4602880 * x ^ 13 + 3932930816 * x ^ 11 - 1618228192640 * x ^ 9 + 334633543922224 * x ^ 7 - 33186785630297480 * x ^ 5 + 1260275738359459662 * x ^ 3 - 71051907912504595875 * x

def R30Z (x : ℤ) : ℤ :=
  -188913625945385407495200000 * x ^ 14 + 272098659908291214450434400000 * x ^ 12 - 142882246878014210393172468240000 * x ^ 10 + 33700204346330969580574969516800000 * x ^ 8 - 3602264429604036826022284261894432500 * x ^ 6 + 141599925039594853253505288478315612500 * x ^ 4 - 4852765969958093460513808348155528455625 * x ^ 2 - 160724085105370088991557630361600000000

def negR30_s5 (t : ℤ) : ℤ :=
  188913625945385407495200000 * t ^ 14 + 409942568301486334264584000000 * t ^ 13 + 406214671066040201410307520000000 * t ^ 12 + 243418037603787897226427196000000000 * t ^ 11 + 98453074431868575521843683758150000000 * t ^ 10 + 28402011741444545943160705545052500000000 * t ^ 9 + 6019451145528272431114167925922306250000000 * t ^ 8 + 950831099882558159648560564914956250000000000 * t ^ 7 + 112313846783713493303048438370681927512695312500 * t ^ 6 + 9855177473177408744045867885239619464306640625000 * t ^ 5 + 631072890140200935260204352727340038500732421875000 * t ^ 4 + 28530714807749597903665820565290660921923828125000000 * t ^ 3 + 858639620397098031257777345263786595421012725830078125 * t ^ 2 + 15354293337859483696257325528257786192562431335449218750 * t + 122764163932907014110099975320541304787368869781494140625

def D2 : ℤ := 1000000000000000000000000000000000000000000
def M2_lo : ℤ := 1239355791529285471881491309847182914310786
def M2_hi : ℤ := 1239355791529285471881491309847182914310787
def D1 : ℤ := 1000000000000000000000000000000000000000000
def A_lo : ℤ := 1113263576844803394145987281940230556757921
def A_hi : ℤ := 1113263576844803394145987281940230556757924

private lemma mul_lt_mul_nat {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hd : 0 < d) :
    a * c < b * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt hcd))
    (Nat.mul_lt_mul_of_pos_right hab hd)

private lemma P30_strictMono {a b : ℕ} (ha : 29 ≤ a) (hab : a < b) : P30 a < P30 b := by
  have hb : 29 ≤ b := by omega
  have hab2 : a * a < b * b := mul_lt_mul_nat hab hab (by omega)
  have ha2 : 841 ≤ a * a := Nat.mul_le_mul ha ha
  dsimp only [P30]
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
  exact mul_lt_mul_nat p13 (by omega : a * a - 841 < b * b - 841) (by omega)

private lemma P30_mono {a b : ℕ} (ha : 29 ≤ a) (hab : a ≤ b) : P30 a ≤ P30 b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P30_strictMono ha hlt)

private lemma P30_cast {x : ℕ} (hx : 29 ≤ x) : (P30 x : ℤ) = P30Z (x : ℤ) := by
  have h841 : 841 ≤ x * x := Nat.mul_le_mul hx hx
  dsimp only [P30, P30Z]
  zify [show 1 ≤ x * x by omega, show 9 ≤ x * x by omega, show 25 ≤ x * x by omega,
    show 49 ≤ x * x by omega, show 81 ≤ x * x by omega, show 121 ≤ x * x by omega,
    show 169 ≤ x * x by omega, show 225 ≤ x * x by omega, show 289 ≤ x * x by omega,
    show 361 ≤ x * x by omega, show 441 ≤ x * x by omega, show 529 ≤ x * x by omega,
    show 625 ≤ x * x by omega, show 729 ≤ x * x by omega, h841]

private lemma prod30_midpoint (m : ℕ) :
    2 ^ 30 * (∏ i ∈ Finset.Icc 1 30, (m + i)) = P30 (2 * m + 31) := by
  have hIcc : Finset.Icc 1 30 =
      {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
       16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30} := by
    decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  zify
  rw [P30_cast (by omega)]
  dsimp only [P30Z]
  push_cast
  ring

private lemma prod30_range_eq_Icc (m : ℕ) :
    (∏ i ∈ Finset.range 30, (m + i + 1)) = ∏ i ∈ Finset.Icc 1 30, (m + i) := by
  have hIcc : Finset.Icc 1 30 = (Finset.range 30).image (· + 1) := by decide
  rw [hIcc, Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-! ## 1. Finite Bracket Verification for 0 ≤ n < 321 -/

def advanceBracket30 (rhs u : ℕ) : ℕ → ℕ
  | 0 => u
  | fuel + 1 => if P30 u < rhs then advanceBracket30 rhs (u + 2) fuel else u

def findBracket30 (v : ℕ) : ℕ :=
  let rhs := 25 * P30 v
  let u0 := if v < 250 then v + 2 else 2 * ((v * 11132635768) / 20000000000) - 1
  advanceBracket30 rhs u0 40

def check30_v (v : ℕ) : Bool :=
  let rhs := 25 * P30 v
  let u := findBracket30 v
  decide (u ≥ 31 ∧ u % 2 = 1 ∧ P30 (u - 2) < rhs ∧ rhs < P30 u)

def stepBase30 (n : ℕ) : Bool := check30_v (2 * n + 31)

def checkBlock (stepFn : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepFn (start + k) && checkBlock stepFn start k

theorem base30_ok : checkBlock stepBase30 0 321 = true := by
  decide +kernel

private lemma check30_v_sound {v : ℕ} (hc : check30_v v = true) :
    ∀ m : ℕ, P30 (2 * m + 31) ≠ 25 * P30 v := by
  simp only [check30_v, decide_eq_true_eq] at hc
  rcases hc with ⟨hu31, hu_odd, hlo, hhi⟩
  intro m heq
  set u := findBracket30 v
  set x := 2 * m + 31
  by_cases hxu : x < u
  · have hle : x ≤ u - 2 := by omega
    have hpm : P30 x ≤ P30 (u - 2) := P30_mono (by omega) hle
    omega
  · have hge : u ≤ x := by omega
    have hpm : P30 u ≤ P30 x := P30_mono (by omega) hge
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

private lemma base30_excl : ∀ n < 321, ∀ m : ℕ, P30 (2 * m + 31) ≠ 25 * P30 (2 * n + 31) := by
  intro n hn m
  have hcell := checkBlock_sound base30_ok n hn
  simp only [Nat.zero_add, stepBase30] at hcell
  exact check30_v_sound hcell m

/-! ## 2. Exact 15th-Power Sandwich & Continued-Fraction Lattice Exclusion (671 ≤ v < 8476415143314461789) -/

def checkPair30 (v u : ℤ) : Bool :=
  if v < 671 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1 then true
  else if ¬ (M2_lo * (v * v - 300) < D2 * (u * u - 299) ∧
             D2 * (u * u - 300) < M2_hi * (v * v - 299)) then true
  else decide (P30 u.toNat ≠ 25 * P30 v.toNat)

def checkRangeA (pk qk pk1 qk1 B A_lo_w : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let A := A_lo_w + (k : ℤ)
    checkPair30 (A * qk + B * qk1) (A * pk + B * pk1) && checkRangeA pk qk pk1 qk1 B A_lo_w k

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
  checkRangeB pk qk pk1 qk1 det 34

def checkChain (lo : ℤ) : List (ℤ × ℤ × ℤ × ℤ × ℤ) → ℤ → Bool
  | [], hi => decide (hi ≤ lo)
  | (pk, qk, pk1, qk1, det) :: rest, hi =>
    decide (qk ≤ lo) && checkWindow pk qk pk1 qk1 det && checkChain qk1 rest hi

def cfWindows30 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (747, 671, 7873, 7072, -1),
  (7873, 7072, 71604, 64319, 1),
  (71604, 64319, 1153537, 1036176, -1),
  (1153537, 1036176, 1225141, 1100495, 1),
  (1225141, 1100495, 6054101, 5438156, -1),
  (6054101, 5438156, 37549747, 33729431, 1),
  (37549747, 33729431, 156253089, 140355880, -1),
  (156253089, 140355880, 193802836, 174085311, 1),
  (193802836, 174085311, 350055925, 314441191, -1),
  (350055925, 314441191, 543858761, 488526502, 1),
  (543858761, 488526502, 893914686, 802967693, -1),
  (893914686, 802967693, 2331688133, 2094461888, 1),
  (2331688133, 2094461888, 10220667218, 9180815245, -1),
  (10220667218, 9180815245, 339613706327, 305061364973, 1),
  (339613706327, 305061364973, 349834373545, 314242180218, -1),
  (349834373545, 314242180218, 689448079872, 619303545191, 1),
  (689448079872, 619303545191, 2418178613161, 2172152815791, -1),
  (2418178613161, 2172152815791, 3107626693033, 2791456360982, 1),
  (3107626693033, 2791456360982, 8633431999227, 7755065537755, -1),
  (8633431999227, 7755065537755, 11741058692260, 10546521898737, 1),
  (11741058692260, 10546521898737, 43856608076007, 39394631233966, -1),
  (43856608076007, 39394631233966, 55597666768267, 49941153132703, 1),
  (55597666768267, 49941153132703, 321844941917342, 289100396897481, -1),
  (321844941917342, 289100396897481, 699287550602951, 628141946927665, 1),
  (699287550602951, 628141946927665, 2419707593726195, 2173526237680476, -1),
  (2419707593726195, 2173526237680476, 3118995144329146, 2801668184608141, 1),
  (3118995144329146, 2801668184608141, 11776693026713633, 10578530791504899, -1),
  (11776693026713633, 10578530791504899, 14895688171042779, 13380198976113040, 1),
  (14895688171042779, 13380198976113040, 26672381197756412, 23958729767617939, -1),
  (26672381197756412, 23958729767617939, 1881962372013991619, 1690491282709368770, 1),
  (1881962372013991619, 1690491282709368770, 9436484241267714507, 8476415143314461789, -1)
]

theorem cf_chain30_ok : checkChain 671 cfWindows30 8476415143314461789 = true := by
  decide +kernel

private lemma P30Z_lt_pow15 {x : ℤ} (hx : 31 ≤ x) : P30Z x < (x ^ 2 - 299) ^ 15 := by
  set y := x - 31
  have hy0 : 0 ≤ y := by omega
  have heq : (x ^ 2 - 299) ^ 15 - P30Z x =
      10 * y ^ 28 + 8680 * y ^ 27 + 4127676 * y ^ 26 + 1375000536 * y ^ 25 + 341771616680 * y ^ 24 + 65034258731520 * y ^ 23 + 9665282237641680 * y ^ 22 + 1142828884994711200 * y ^ 21 + 109272909436013083488 * y ^ 20 + 8564537932359412174080 * y ^ 19 + 556268451807913857816000 * y ^ 18 + 30194507144972209679840640 * y ^ 17 + 1378431391532014375100357760 * y ^ 16 + 53161716812181143280716541952 * y ^ 15 + 1736968644483055313991092417280 * y ^ 14 + 48141819851877954952495782274560 * y ^ 13 + 1131644241361022440624138072599040 * y ^ 12 + 22523043354909437134773024327290880 * y ^ 11 + 378317542980443926941063090768438272 * y ^ 10 + 5335823520682900892763723057762887680 * y ^ 9 + 62738754385607640703140287248385587200 * y ^ 8 + 608923249138768900307203676245382430720 * y ^ 7 + 4813086667961087366144814375267669766144 * y ^ 6 + 30412577279799186753967769682380237758464 * y ^ 5 + 149635985813726381039706470871719906058240 * y ^ 4 + 551338320735167268866931918122944230522880 * y ^ 3 + 1428660576638028660407743218018246926745600 * y ^ 2 + 2318406898883009896599215877098593395179520 * y + 1770461446729292929710940384898492807610368 := by
    have hx_eq : x = 31 + y := by omega
    rw [hx_eq]
    dsimp only [P30Z]
    ring
  have hpos : 0 < (x ^ 2 - 299) ^ 15 - P30Z x := by
    rw [heq]
    positivity
  omega

private lemma pow15_lt_P30Z {x : ℤ} (hx : 329 ≤ x) : (x ^ 2 - 300) ^ 15 < P30Z x := by
  set y := x - 329
  have hy0 : 0 ≤ y := by omega
  have heq : P30Z x - (x ^ 2 - 300) ^ 15 =
      5 * y ^ 28 + 46060 * y ^ 27 + 204017499 * y ^ 26 + 578539858806 * y ^ 25 + 1179810062904525 * y ^ 24 + 1842503533673329800 * y ^ 23 + 2291166842195360004915 * y ^ 22 + 2328728488404261768674850 * y ^ 21 + 1970548019438584853086431885 * y ^ 20 + 1406808941833793087455907796300 * y ^ 19 + 855605441553023002559315885793855 * y ^ 18 + 446419715450968944895397890443996150 * y ^ 17 + 200798789588629061500612337010763756425 * y ^ 16 + 78103460875295716012798530396310442513520 * y ^ 15 + 26310566423995268932677592269397839740044365 * y ^ 14 + 7676388682948356916209632965882411071786274950 * y ^ 13 + 1936974539897581766276266356203479550726030581475 * y ^ 12 + 421426091475681689706968954944073605897762714332300 * y ^ 11 + 78680902706281150486180756374210887815964889095928529 * y ^ 10 + 12518921626246445769384871959982799583099302545967716530 * y ^ 9 + 1681321338669566380522782883926962616704433162221083923735 * y ^ 8 + 188106951140274115652008253615648543138281146991968936827400 * y ^ 7 + 17215306946698952725186776058170749201705274753871437805519041 * y ^ 6 + 1255842438746395413654468677407744569709262404952231723066719206 * y ^ 5 + 70263893925312297193287117030389648661169958669643405883527318495 * y ^ 4 + 2834159279356417378308918221298309611713551735691824825989496921460 * y ^ 3 + 73571122191357369238232739992033749591977479112343099312439466772965 * y ^ 2 + 935204611187870841575722807230834994191061664205497777116636606308930 * y + 578653253323494295374430322963978353759326580762081222466704267482899 := by
    have hx_eq : x = 329 + y := by omega
    rw [hx_eq]
    dsimp only [P30Z]
    ring
  have hpos : 0 < P30Z x - (x ^ 2 - 300) ^ 15 := by
    rw [heq]
    positivity
  omega

private lemma quad_and_lin_bounds {u v : ℤ} (hv : 329 ≤ v) (hvu : v < u)
    (hPeq : P30Z u = 25 * P30Z v) :
    M2_lo * (v * v - 300) < D2 * (u * u - 299) ∧
    D2 * (u * u - 300) < M2_hi * (v * v - 299) ∧
    A_lo * v ^ 2 - 33 * D1 < D1 * u * v ∧
    D1 * u < A_hi * v := by
  have hu_lo_bnd : 329 ≤ u := by omega
  have hM2_lo_pow : M2_lo ^ 15 < 25 * D2 ^ 15 := by dsimp [M2_lo, D2]; norm_num
  have hM2_hi_pow : 25 * D2 ^ 15 < M2_hi ^ 15 := by dsimp [M2_hi, D2]; norm_num
  have hv_lo_pos : 0 < v ^ 2 - 300 := by nlinarith
  have hv_hi_pos : 0 < v ^ 2 - 299 := by nlinarith
  have hu_lo_pos : 0 < u ^ 2 - 300 := by nlinarith
  have hu_hi_pos : 0 < u ^ 2 - 299 := by nlinarith
  have hD2_pos : 0 < D2 := by dsimp [D2]; norm_num
  have hM2_lo_pos : 0 < M2_lo := by dsimp [M2_lo]; norm_num
  have hM2_hi_pos : 0 < M2_hi := by dsimp [M2_hi]; norm_num
  have hquad_lo : M2_lo * (v ^ 2 - 300) < D2 * (u ^ 2 - 299) := by
    have hpow : (M2_lo * (v ^ 2 - 300)) ^ 15 < (D2 * (u ^ 2 - 299)) ^ 15 := by
      rw [mul_pow, mul_pow]
      have h1 : (v ^ 2 - 300) ^ 15 < P30Z v := pow15_lt_P30Z hv
      have h2 : P30Z u < (u ^ 2 - 299) ^ 15 := P30Z_lt_pow15 (by omega)
      have h3 : 25 * (v ^ 2 - 300) ^ 15 < (u ^ 2 - 299) ^ 15 := by linarith only [h1, h2, hPeq]
      have hD2_15_pos : 0 < D2 ^ 15 := pow_pos hD2_pos 15
      have hv_15_pos : 0 < (v ^ 2 - 300) ^ 15 := pow_pos hv_lo_pos 15
      calc M2_lo ^ 15 * (v ^ 2 - 300) ^ 15
          < (25 * D2 ^ 15) * (v ^ 2 - 300) ^ 15 := mul_lt_mul_of_pos_right hM2_lo_pow hv_15_pos
        _ = D2 ^ 15 * (25 * (v ^ 2 - 300) ^ 15) := by ring
        _ < D2 ^ 15 * (u ^ 2 - 299) ^ 15 := mul_lt_mul_of_pos_left h3 hD2_15_pos
    exact lt_of_pow_lt_pow_left₀ 15 (mul_nonneg (le_of_lt hD2_pos) (le_of_lt hu_hi_pos)) hpow
  have hquad_hi : D2 * (u ^ 2 - 300) < M2_hi * (v ^ 2 - 299) := by
    have hpow : (D2 * (u ^ 2 - 300)) ^ 15 < (M2_hi * (v ^ 2 - 299)) ^ 15 := by
      rw [mul_pow, mul_pow]
      have h1 : (u ^ 2 - 300) ^ 15 < P30Z u := pow15_lt_P30Z hu_lo_bnd
      have h2 : P30Z v < (v ^ 2 - 299) ^ 15 := P30Z_lt_pow15 (by omega)
      have h3 : (u ^ 2 - 300) ^ 15 < 25 * (v ^ 2 - 299) ^ 15 := by linarith only [h1, h2, hPeq]
      have hD2_15_pos : 0 < D2 ^ 15 := pow_pos hD2_pos 15
      have hv_15_pos : 0 < (v ^ 2 - 299) ^ 15 := pow_pos hv_hi_pos 15
      calc D2 ^ 15 * (u ^ 2 - 300) ^ 15
          < D2 ^ 15 * (25 * (v ^ 2 - 299) ^ 15) := mul_lt_mul_of_pos_left h3 hD2_15_pos
        _ = (25 * D2 ^ 15) * (v ^ 2 - 299) ^ 15 := by ring
        _ < M2_hi ^ 15 * (v ^ 2 - 299) ^ 15 := mul_lt_mul_of_pos_right hM2_hi_pow hv_15_pos
    exact lt_of_pow_lt_pow_left₀ 15 (mul_nonneg (le_of_lt hM2_hi_pos) (le_of_lt hv_hi_pos)) hpow
  have hlin_hi : D1 * u < A_hi * v := by
    have h300 : 300 * D2 < 299 * M2_hi := by dsimp [D2, M2_hi]; norm_num
    have hu2_lt : D2 * u ^ 2 < M2_hi * v ^ 2 := by linarith only [hquad_hi, h300]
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
  have hlin_lo : A_lo * v ^ 2 - 33 * D1 < D1 * u * v := by
    have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
    have hA_lo_pos : 0 < A_lo := by dsimp [A_lo]; norm_num
    have hc4 : 0 < D1 ^ 2 * M2_lo - D2 * A_lo ^ 2 := by dsimp [D1, M2_lo, D2, A_lo]; norm_num
    have hc2 : 0 < (D1 ^ 2 * (299 * D2 - 300 * M2_lo) + 66 * D1 * D2 * A_lo) * 329 ^ 2 - 1089 * D1 ^ 2 * D2 := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hc2_pos : 0 < D1 ^ 2 * (299 * D2 - 300 * M2_lo) + 66 * D1 * D2 * A_lo := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hv_sq_ge : 329 ^ 2 ≤ v ^ 2 := by nlinarith only [hv]
    have hv_sq_pos : 0 < v ^ 2 := by positivity
    have hpoly_pos : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
        (D1 ^ 2 * (299 * D2 - 300 * M2_lo) + 66 * D1 * D2 * A_lo) * v ^ 2 - 1089 * D1 ^ 2 * D2 := by
      have hv4_pos : 0 < v ^ 4 := by positivity
      have h1 : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 := mul_pos hc4 hv4_pos
      have h2 : (D1 ^ 2 * (299 * D2 - 300 * M2_lo) + 66 * D1 * D2 * A_lo) * 329 ^ 2 ≤
          (D1 ^ 2 * (299 * D2 - 300 * M2_lo) + 66 * D1 * D2 * A_lo) * v ^ 2 :=
        mul_le_mul_of_nonneg_left hv_sq_ge (le_of_lt hc2_pos)
      linarith only [h1, h2, hc2]
    have hsq_le : D2 * (A_lo * v ^ 2 - 33 * D1) ^ 2 <
        D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 300) + 299 * D2) := by
      have hid : D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 300) + 299 * D2) -
          D2 * (A_lo * v ^ 2 - 33 * D1) ^ 2 =
          (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
          (D1 ^ 2 * (299 * D2 - 300 * M2_lo) + 66 * D1 * D2 * A_lo) * v ^ 2 - 1089 * D1 ^ 2 * D2 := by
        ring
      linarith only [hid, hpoly_pos]
    have hmul_u2 : M2_lo * (v ^ 2 - 300) + 299 * D2 < D2 * u ^ 2 := by linarith only [hquad_lo]
    have hD1v_sq_pos : 0 < D1 ^ 2 * v ^ 2 := mul_pos (pow_pos hD1_pos 2) hv_sq_pos
    have hsq_lt : D2 * (A_lo * v ^ 2 - 33 * D1) ^ 2 < D2 * (D1 * u * v) ^ 2 := by
      calc D2 * (A_lo * v ^ 2 - 33 * D1) ^ 2
          < D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 300) + 299 * D2) := hsq_le
        _ < D1 ^ 2 * v ^ 2 * (D2 * u ^ 2) := mul_lt_mul_of_pos_left hmul_u2 hD1v_sq_pos
        _ = D2 * (D1 * u * v) ^ 2 := by ring
    have hsq' : (A_lo * v ^ 2 - 33 * D1) ^ 2 < (D1 * u * v) ^ 2 :=
      lt_of_mul_lt_mul_left hsq_lt (le_of_lt hD2_pos)
    have hrhs_pos : 0 < D1 * u * v := mul_pos (mul_pos hD1_pos (by omega)) (by omega)
    nlinarith only [hsq', hrhs_pos]
  refine ⟨?_, ?_, hlin_lo, hlin_hi⟩
  · simpa [sq] using hquad_lo
  · simpa [sq] using hquad_hi

private lemma checkRangeA_sound {pk qk pk1 qk1 B A_lo_w : ℤ} {k : ℕ}
    (h : checkRangeA pk qk pk1 qk1 B A_lo_w k = true) :
    ∀ t < k, checkPair30 ((A_lo_w + (t : ℤ)) * qk + B * qk1) ((A_lo_w + (t : ℤ)) * pk + B * pk1) = true := by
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
    (hv_ge : (671 : ℤ) ≤ ((2 * n + 31 : ℕ) : ℤ))
    (hv_lo : qk ≤ ((2 * n + 31 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 31 : ℕ) : ℤ) ≤ qk1)
    (hmn : n < m)
    (hmid : P30 (2 * m + 31) = 25 * P30 (2 * n + 31)) : False := by
  simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hqk_pos, hqk_lt, hdet_pm, hdet_eq, herr_lo, herr_hi⟩, hRB⟩
  set u : ℤ := ((2 * m + 31 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 31 : ℕ) : ℤ)
  have hPeq : P30Z u = 25 * P30Z v := by
    have hzm : (P30 (2 * m + 31) : ℤ) = P30Z u := P30_cast (by omega)
    have hzn : (P30 (2 * n + 31) : ℤ) = P30Z v := P30_cast (by omega)
    have hmidz : (P30 (2 * m + 31) : ℤ) = 25 * (P30 (2 * n + 31) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  obtain ⟨hquad_lo, hquad_hi, hlin_lo, hlin_hi⟩ :=
    quad_and_lin_bounds (by omega) (by omega) hPeq
  set b : ℤ := qk * u - pk * v
  have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
  have hv_pos : 0 < v := by omega
  have hb_lo : -33 ≤ b := by
    have hmul : qk * (A_lo * v ^ 2 - 33 * D1) < qk * (D1 * u * v) :=
      mul_lt_mul_of_pos_left hlin_lo hqk_pos
    have h1 : (qk * A_lo - D1 * pk) * v ^ 2 - 33 * D1 * qk < (D1 * v) * b := by
      have hrhs : (D1 * v) * b = qk * (D1 * u * v) - D1 * pk * v ^ 2 := by dsimp [b]; ring
      have hlhs : (qk * A_lo - D1 * pk) * v ^ 2 - 33 * D1 * qk =
          qk * (A_lo * v ^ 2 - 33 * D1) - D1 * pk * v ^ 2 := by ring
      linarith only [hmul, hrhs, hlhs]
    have h2 : -(D1 * v) < (qk * A_lo - D1 * pk) * v ^ 2 := by
      by_cases hneg : qk * A_lo - D1 * pk < 0
      · have hle : (qk * A_lo - D1 * pk) * qk1 ≤ (qk * A_lo - D1 * pk) * v := by
          nlinarith only [hneg, hv_hi]
        have hlt : -D1 < (qk * A_lo - D1 * pk) * v := lt_of_lt_of_le herr_lo hle
        nlinarith only [hlt, hv_pos]
      · have hnn : 0 ≤ (qk * A_lo - D1 * pk) * v ^ 2 := by nlinarith only [hneg, hv_pos]
        nlinarith only [hnn, hD1_pos, hv_pos]
    have h3 : -33 * (D1 * v) ≤ -33 * D1 * qk := by nlinarith only [hv_lo, hD1_pos]
    have h4 : (D1 * v) * (-34) < (D1 * v) * b := by linarith only [h1, h2, h3]
    have h5 : -34 < b := lt_of_mul_lt_mul_left h4 (mul_nonneg (le_of_lt hD1_pos) (le_of_lt hv_pos))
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
  have hj_lt : j < 34 := by omega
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
  dsimp only [checkPair30] at hpair
  have hcond1 : ¬ (v < 671 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1) := by omega
  have hcond2 : ¬ ¬ (M2_lo * (v * v - 300) < D2 * (u * u - 299) ∧
      D2 * (u * u - 300) < M2_hi * (v * v - 299)) := not_not.mpr ⟨hquad_lo, hquad_hi⟩
  simp only [hcond1, hcond2, ↓reduceIte, decide_eq_true_eq] at hpair
  have hu_toNat : u.toNat = 2 * m + 31 := by dsimp [u]; omega
  have hv_toNat : v.toNat = 2 * n + 31 := by dsimp [v]; omega
  rw [hu_toNat, hv_toNat] at hpair
  exact hpair hmid

private lemma checkChain_sound {lo hi : ℤ} {ws : List (ℤ × ℤ × ℤ × ℤ × ℤ)} {m n : ℕ}
    (hc : checkChain lo ws hi = true)
    (hv_ge : (671 : ℤ) ≤ ((2 * n + 31 : ℕ) : ℤ))
    (hv_lo : lo ≤ ((2 * n + 31 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 31 : ℕ) : ℤ) < hi)
    (hmn : n < m)
    (hmid : P30 (2 * m + 31) = 25 * P30 (2 * n + 31)) : False := by
  induction ws generalizing lo with
  | nil =>
    simp only [checkChain, decide_eq_true_eq] at hc
    omega
  | cons w rest ih =>
    rcases w with ⟨pk, qk, pk1, qk1, det⟩
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hle : ((2 * n + 31 : ℕ) : ℤ) ≤ qk1
    · exact checkWindow_sound hc.1.2 hv_ge (le_trans hc.1.1 hv_lo) hle hmn hmid
    · exact ih hc.2 (by omega)

/-! ## 3. Exact Square Completion, Modular Divisibility, and Level-1 Asymptotic Bound -/

private lemma P30Z_eq (x : ℤ) : 4194304 * P30Z x = Q30Z x ^ 2 + R30Z x := by
  dsimp only [P30Z, Q30Z, R30Z]
  ring

private lemma Q30Z_shift31 (y : ℤ) :
    Q30Z (31 + y) = 2048 * y ^ 15 + 952320 * y ^ 14 + 202050560 * y ^ 13 + 25905484800 * y ^ 12 + 2240631677696 * y ^ 11 + 138196952805120 * y ^ 10 + 6264020277777280 * y ^ 9 + 211869919193308800 * y ^ 8 + 5373121462009033264 * y ^ 7 + 101745591651552884400 * y ^ 6 + 1419408946211059379560 * y ^ 5 + 14229644688522858437400 * y ^ 4 + 98326602721046641721742 * y ^ 3 + 436301675565210768617910 * y ^ 2 + 1088235419227161196020975 * y + 1102137178951835174170125 := by
  dsimp only [Q30Z]
  ring

private lemma negR30Z_shift31 (y : ℤ) :
    -R30Z (31 + y) = 188913625945385407495200000 * y ^ 14 + 81988513660297266852916800000 * y ^ 13 + 16248586842641608056412300800000 * y ^ 12 + 1947344300830303177811417568000000 * y ^ 11 + 157524919090989720834949894013040000 * y ^ 10 + 9088643757262254701811425774416800000 * y ^ 9 + 385244873313809435591306747259027600000 * y ^ 8 + 12170638078496744443501575230911440000000 * y ^ 7 + 287523447766306542855804002228945734432500 * y ^ 6 + 5045850866266833276951484357242685165725000 * y ^ 5 + 64621863950356575770644925719279619942475000 * y ^ 4 + 584309039262711765067076005177152735681000000 * y ^ 3 + 3516987885146513536031856006200469894844468125 * y ^ 2 + 12578237102374489043974001072748778448947143750 * y + 20113680618767485191798779956517487376362515625 := by
  dsimp only [R30Z]
  ring

private lemma Q30Z_pos {v : ℤ} (hv : 31 ≤ v) : 0 < Q30Z v := by
  set y := v - 31
  have hy0 : 0 ≤ y := by omega
  have hsh := Q30Z_shift31 y
  rw [show 31 + y = v by omega] at hsh
  rw [hsh]
  positivity

private lemma R30Z_lt_of_lt {v u : ℤ} (hv : 31 ≤ v) (hvu : v < u) : R30Z u < R30Z v := by
  set xlo := v - 31
  set xhi := u - 31
  have hx0 : 0 ≤ xlo := by omega
  have hlt : xlo < xhi := by omega
  have h1 := negR30Z_shift31 xlo
  have h2 := negR30Z_shift31 xhi
  rw [show 31 + xlo = v by omega] at h1
  rw [show 31 + xhi = u by omega] at h2
  have hneg : -R30Z v < -R30Z u := by
    rw [h1, h2]
    have hpow14 : xlo ^ 14 ≤ xhi ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 14
    have hm14 : (188913625945385407495200000 : ℤ) * xlo ^ 14 ≤ (188913625945385407495200000 : ℤ) * xhi ^ 14 := by linarith only [hpow14]
    have hpow13 : xlo ^ 13 ≤ xhi ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 13
    have hm13 : (81988513660297266852916800000 : ℤ) * xlo ^ 13 ≤ (81988513660297266852916800000 : ℤ) * xhi ^ 13 := by linarith only [hpow13]
    have hpow12 : xlo ^ 12 ≤ xhi ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 12
    have hm12 : (16248586842641608056412300800000 : ℤ) * xlo ^ 12 ≤ (16248586842641608056412300800000 : ℤ) * xhi ^ 12 := by linarith only [hpow12]
    have hpow11 : xlo ^ 11 ≤ xhi ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 11
    have hm11 : (1947344300830303177811417568000000 : ℤ) * xlo ^ 11 ≤ (1947344300830303177811417568000000 : ℤ) * xhi ^ 11 := by linarith only [hpow11]
    have hpow10 : xlo ^ 10 ≤ xhi ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 10
    have hm10 : (157524919090989720834949894013040000 : ℤ) * xlo ^ 10 ≤ (157524919090989720834949894013040000 : ℤ) * xhi ^ 10 := by linarith only [hpow10]
    have hpow9 : xlo ^ 9 ≤ xhi ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 9
    have hm9 : (9088643757262254701811425774416800000 : ℤ) * xlo ^ 9 ≤ (9088643757262254701811425774416800000 : ℤ) * xhi ^ 9 := by linarith only [hpow9]
    have hpow8 : xlo ^ 8 ≤ xhi ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 8
    have hm8 : (385244873313809435591306747259027600000 : ℤ) * xlo ^ 8 ≤ (385244873313809435591306747259027600000 : ℤ) * xhi ^ 8 := by linarith only [hpow8]
    have hpow7 : xlo ^ 7 ≤ xhi ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 7
    have hm7 : (12170638078496744443501575230911440000000 : ℤ) * xlo ^ 7 ≤ (12170638078496744443501575230911440000000 : ℤ) * xhi ^ 7 := by linarith only [hpow7]
    have hpow6 : xlo ^ 6 ≤ xhi ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 6
    have hm6 : (287523447766306542855804002228945734432500 : ℤ) * xlo ^ 6 ≤ (287523447766306542855804002228945734432500 : ℤ) * xhi ^ 6 := by linarith only [hpow6]
    have hpow5 : xlo ^ 5 ≤ xhi ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 5
    have hm5 : (5045850866266833276951484357242685165725000 : ℤ) * xlo ^ 5 ≤ (5045850866266833276951484357242685165725000 : ℤ) * xhi ^ 5 := by linarith only [hpow5]
    have hpow4 : xlo ^ 4 ≤ xhi ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 4
    have hm4 : (64621863950356575770644925719279619942475000 : ℤ) * xlo ^ 4 ≤ (64621863950356575770644925719279619942475000 : ℤ) * xhi ^ 4 := by linarith only [hpow4]
    have hpow3 : xlo ^ 3 ≤ xhi ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 3
    have hm3 : (584309039262711765067076005177152735681000000 : ℤ) * xlo ^ 3 ≤ (584309039262711765067076005177152735681000000 : ℤ) * xhi ^ 3 := by linarith only [hpow3]
    have hpow2 : xlo ^ 2 ≤ xhi ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 2
    have hm2 : (3516987885146513536031856006200469894844468125 : ℤ) * xlo ^ 2 ≤ (3516987885146513536031856006200469894844468125 : ℤ) * xhi ^ 2 := by linarith only [hpow2]
    have hlt1 : (12578237102374489043974001072748778448947143750 : ℤ) * xlo < (12578237102374489043974001072748778448947143750 : ℤ) * xhi := by linarith only [hlt]
    linarith only [hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]
  omega

private lemma negR30_s5_strictMono {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    negR30_s5 a < negR30_s5 b := by
  have hx0 : 0 ≤ a := ha
  dsimp only [negR30_s5]
  have hpow14 : a ^ 14 ≤ b ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hab) 14
  have hm14 : (188913625945385407495200000 : ℤ) * a ^ 14 ≤ (188913625945385407495200000 : ℤ) * b ^ 14 := by linarith only [hpow14]
  have hpow13 : a ^ 13 ≤ b ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hab) 13
  have hm13 : (409942568301486334264584000000 : ℤ) * a ^ 13 ≤ (409942568301486334264584000000 : ℤ) * b ^ 13 := by linarith only [hpow13]
  have hpow12 : a ^ 12 ≤ b ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hab) 12
  have hm12 : (406214671066040201410307520000000 : ℤ) * a ^ 12 ≤ (406214671066040201410307520000000 : ℤ) * b ^ 12 := by linarith only [hpow12]
  have hpow11 : a ^ 11 ≤ b ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hab) 11
  have hm11 : (243418037603787897226427196000000000 : ℤ) * a ^ 11 ≤ (243418037603787897226427196000000000 : ℤ) * b ^ 11 := by linarith only [hpow11]
  have hpow10 : a ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hab) 10
  have hm10 : (98453074431868575521843683758150000000 : ℤ) * a ^ 10 ≤ (98453074431868575521843683758150000000 : ℤ) * b ^ 10 := by linarith only [hpow10]
  have hpow9 : a ^ 9 ≤ b ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hab) 9
  have hm9 : (28402011741444545943160705545052500000000 : ℤ) * a ^ 9 ≤ (28402011741444545943160705545052500000000 : ℤ) * b ^ 9 := by linarith only [hpow9]
  have hpow8 : a ^ 8 ≤ b ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hab) 8
  have hm8 : (6019451145528272431114167925922306250000000 : ℤ) * a ^ 8 ≤ (6019451145528272431114167925922306250000000 : ℤ) * b ^ 8 := by linarith only [hpow8]
  have hpow7 : a ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hab) 7
  have hm7 : (950831099882558159648560564914956250000000000 : ℤ) * a ^ 7 ≤ (950831099882558159648560564914956250000000000 : ℤ) * b ^ 7 := by linarith only [hpow7]
  have hpow6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hab) 6
  have hm6 : (112313846783713493303048438370681927512695312500 : ℤ) * a ^ 6 ≤ (112313846783713493303048438370681927512695312500 : ℤ) * b ^ 6 := by linarith only [hpow6]
  have hpow5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hab) 5
  have hm5 : (9855177473177408744045867885239619464306640625000 : ℤ) * a ^ 5 ≤ (9855177473177408744045867885239619464306640625000 : ℤ) * b ^ 5 := by linarith only [hpow5]
  have hpow4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hab) 4
  have hm4 : (631072890140200935260204352727340038500732421875000 : ℤ) * a ^ 4 ≤ (631072890140200935260204352727340038500732421875000 : ℤ) * b ^ 4 := by linarith only [hpow4]
  have hpow3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hab) 3
  have hm3 : (28530714807749597903665820565290660921923828125000000 : ℤ) * a ^ 3 ≤ (28530714807749597903665820565290660921923828125000000 : ℤ) * b ^ 3 := by linarith only [hpow3]
  have hpow2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hab) 2
  have hm2 : (858639620397098031257777345263786595421012725830078125 : ℤ) * a ^ 2 ≤ (858639620397098031257777345263786595421012725830078125 : ℤ) * b ^ 2 := by linarith only [hpow2]
  have hlt1 : (15354293337859483696257325528257786192562431335449218750 : ℤ) * a < (15354293337859483696257325528257786192562431335449218750 : ℤ) * b := by linarith only [hab]
  linarith only [hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]

private lemma negR30_s5_eval (u : ℤ) : -5 ^ 14 * R30Z u = negR30_s5 (5 * u - 155) := by
  dsimp only [R30Z, negR30_s5]
  ring

private lemma Q30Z_odd (a : ℤ) : ∃ k : ℤ, Q30Z (2 * a + 1) = 2 * k + 1 := by
  refine ⟨33554432 * a ^ 15 + 251658240 * a ^ 14 - 17972592640 * a ^ 13 - 120638668800 * a ^ 12 + 3662542536704 * a ^ 11 + 21479406305280 * a ^ 10 - 359730638520320 * a ^ 9 - 1781891952230400 * a ^ 8 + 17770707890768896 * a ^ 7 + 70666008480606720 * a ^ 6 - 421785069822765440 * a ^ 5 - 1235394850300612800 * a ^ 4 + 3759939090174694968 * a ^ 3 + 6911857245870442260 * a ^ 2 - 67434686711621550225 * a - 34912242970265687063, ?_⟩
  dsimp only [Q30Z]
  ring

private lemma Q30Z_243_dvd (x : ℤ) : (243 : ℤ) ∣ Q30Z x := by
  set q := x / 3
  set r := x % 3
  have hx_eq : x = 3 * q + r := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with h | h | h
  · refine ⟨120932352 * q ^ 15 - 30199495680 * q ^ 13 + 2867106564864 * q ^ 11 - 131076483603840 * q ^ 9 + 3011701895300016 * q ^ 7 - 33186785630297480 * q ^ 5 + 140030637595495518 * q ^ 3 - 877184048302525875 * q, ?_⟩
    rw [hx_eq, h]; dsimp only [Q30Z]; ring
  · refine ⟨120932352 * q ^ 15 + 604661760 * q ^ 14 - 28788618240 * q ^ 13 - 128826547200 * q ^ 12 + 2607415536384 * q ^ 11 + 10194327601920 * q ^ 10 - 113821022344320 * q ^ 9 - 375867833673600 * q ^ 8 + 2499005797139376 * q ^ 7 + 6624938295056880 * q ^ 6 - 26361566863922840 * q ^ 5 - 51474785429192200 * q ^ 4 + 104442752504852638 * q ^ 3 + 127997356405008190 * q ^ 2 - 832526996439772225 * q - 287343563541281375, ?_⟩
    rw [hx_eq, h]; dsimp only [Q30Z]; ring
  · refine ⟨120932352 * q ^ 15 + 1209323520 * q ^ 14 - 24555985920 * q ^ 13 - 245425489920 * q ^ 12 + 1852797659904 * q ^ 11 + 18514144028160 * q ^ 10 - 65203731941760 * q ^ 9 - 651361956399360 * q ^ 8 + 1096851833916336 * q ^ 7 + 10963676860132320 * q ^ 6 - 8225137301157320 * q ^ 5 - 81510237458964720 * q ^ 4 + 12407142864112158 * q ^ 3 + 189786612723997500 * q ^ 2 - 721448276750020875 * q - 547496191277831250, ?_⟩
    rw [hx_eq, h]; dsimp only [Q30Z]; ring

private lemma Q30Z_125_dvd (x : ℤ) : (125 : ℤ) ∣ Q30Z x := by
  set q := x / 5
  set r := x % 5
  have hx_eq : x = 5 * q + r := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr with h | h | h | h | h
  · refine ⟨500000000000 * q ^ 15 - 44950000000000 * q ^ 13 + 1536301100000000 * q ^ 11 - 25284815510000000 * q ^ 9 + 209145964951390000 * q ^ 7 - 829669640757437000 * q ^ 5 + 1260275738359459662 * q ^ 3 - 2842076316500183835 * q, ?_⟩
    rw [hx_eq, h]; dsimp only [Q30Z]; ring
  · refine ⟨500000000000 * q ^ 15 + 1500000000000 * q ^ 14 - 42850000000000 * q ^ 13 - 115050000000000 * q ^ 12 + 1397149100000000 * q ^ 11 + 3277497300000000 * q ^ 10 - 21956215730000000 * q ^ 9 - 43503221490000000 * q ^ 8 + 173542069245790000 * q ^ 7 + 276039095627370000 * q ^ 6 - 659039171598071000 * q ^ 5 - 772121781437883000 * q ^ 4 + 939984772543673742 * q ^ 3 + 691185724587044226 * q ^ 2 - 2697387468464862009 * q - 558595887524250993, ?_⟩
    rw [hx_eq, h]; dsimp only [Q30Z]; ring
  · refine ⟨500000000000 * q ^ 15 + 3000000000000 * q ^ 14 - 36550000000000 * q ^ 13 - 219180000000000 * q ^ 12 + 992797100000000 * q ^ 11 + 5952335400000000 * q ^ 10 - 12577880390000000 * q ^ 9 - 75389115324000000 * q ^ 8 + 76170266244190000 * q ^ 7 + 456819869172180000 * q ^ 6 - 205628432528933000 * q ^ 5 - 1222653561884470800 * q ^ 4 + 111664285777009422 * q ^ 3 + 1024847708709586500 * q ^ 2 - 2337492416670067635 * q - 1064332595844103950, ?_⟩
    rw [hx_eq, h]; dsimp only [Q30Z]; ring
  · refine ⟨500000000000 * q ^ 15 + 4500000000000 * q ^ 14 - 26050000000000 * q ^ 13 - 301470000000000 * q ^ 12 + 362557100000000 * q ^ 11 + 7479512700000000 * q ^ 10 + 1085456110000000 * q ^ 9 - 86192629686000000 * q ^ 8 - 56385450203810000 * q ^ 7 + 472703117049150000 * q ^ 6 + 370735421969977000 * q ^ 5 - 1141729217256244200 * q ^ 4 - 872762277987387378 * q ^ 3 + 793294510716226566 * q ^ 2 - 1954020320006744169 * q - 1491935890696992963, ?_⟩
    rw [hx_eq, h]; dsimp only [Q30Z]; ring
  · refine ⟨500000000000 * q ^ 15 + 6000000000000 * q ^ 14 - 11350000000000 * q ^ 13 - 351000000000000 * q ^ 12 - 428050900000000 * q ^ 11 + 7429342800000000 * q ^ 10 + 16284761770000000 * q ^ 9 - 70545697080000000 * q ^ 8 - 185437898114210000 * q ^ 7 + 300505520693160000 * q ^ 6 + 852830644859299000 * q ^ 5 - 512667995040372000 * q ^ 4 - 1566903699010254258 * q ^ 3 + 36093842881605000 * q ^ 2 - 1774129873840442235 * q - 1859669091965749500, ?_⟩
    rw [hx_eq, h]; dsimp only [Q30Z]; ring

private lemma Q30Z_diff_60750_dvd (a b : ℤ) :
    (60750 : ℤ) ∣ 5 * Q30Z (2 * b + 1) - Q30Z (2 * a + 1) := by
  obtain ⟨ka, hka⟩ := Q30Z_odd a
  obtain ⟨kb, hkb⟩ := Q30Z_odd b
  obtain ⟨q243a, hq243a⟩ := Q30Z_243_dvd (2 * a + 1)
  obtain ⟨q243b, hq243b⟩ := Q30Z_243_dvd (2 * b + 1)
  obtain ⟨q125a, hq125a⟩ := Q30Z_125_dvd (2 * a + 1)
  obtain ⟨q125b, hq125b⟩ := Q30Z_125_dvd (2 * b + 1)
  set Z := 5 * Q30Z (2 * b + 1) - Q30Z (2 * a + 1)
  have h2 : Z = 2 * (5 * kb - ka + 2) := by linarith only [hka, hkb]
  have h243 : Z = 243 * (5 * q243b - q243a) := by linarith only [hq243a, hq243b]
  have h125 : Z = 125 * (5 * q125b - q125a) := by linarith only [hq125a, hq125b]
  have h30375 : Z = 30375 * (35 * (5 * q243b - q243a) - 18 * (5 * q125b - q125a)) := by
    calc Z = (125 * 35 - 243 * 18) * Z := by ring
      _ = 125 * 35 * Z - 243 * 18 * Z := by ring
      _ = 125 * 35 * (243 * (5 * q243b - q243a)) - 243 * 18 * (125 * (5 * q125b - q125a)) := by
          rw [← h243, ← h125]
      _ = 30375 * (35 * (5 * q243b - q243a) - 18 * (5 * q125b - q125a)) := by ring
  set q30375 := 35 * (5 * q243b - q243a) - 18 * (5 * q125b - q125a)
  refine ⟨15188 * q30375 - (5 * kb - ka + 2), ?_⟩
  calc Z = (2 * 15188 - 30375) * Z := by ring
    _ = 2 * 15188 * Z - 30375 * Z := by ring
    _ = 2 * 15188 * (30375 * q30375) - 30375 * (2 * (5 * kb - ka + 2)) := by
        rw [← h30375, ← h2]
    _ = 60750 * (15188 * q30375 - (5 * kb - ka + 2)) := by ring

private lemma P30Z_prod_scaled5 (u : ℤ) :
    5 ^ 30 * P30Z u =
      ∏ j ∈ Finset.Icc (1 : ℕ) 15, ((5 * u) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
  have hIcc : Finset.Icc (1 : ℕ) 15 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  dsimp only [P30Z]
  ring

private lemma P30Z_hom65_gt {v : ℤ} (hv : 8476415143314461789 ≤ v) :
    25 * 5 ^ 30 * P30Z v <
      ∏ j ∈ Finset.Icc (1 : ℕ) 15, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
  set y := v - 8476415143314461789
  have hy0 : 0 ≤ y := by omega
  have hprod : (∏ j ∈ Finset.Icc (1 : ℕ) 15, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 5 ^ 30 * P30Z v = 197790855355346395009151 * y ^ 30 + 50296722046295354846667288541886138844934170 * y ^ 29 + 6181870497978296205991260973906669662694657032155372945632448260 * y ^ 28 + 489067606562006667085000579027956572297355839265698332864306055336122375707302477640 * y ^ 27 + 27982395447975579751971943492335258038725321537115155428271600923796555213749752892095551045419414870480 * y ^ 26 + 1233390082711456108591854120466778427896271889582480110828983212260569391161911078536871846922393456374947511519167827984544 * y ^ 25 + 43561359894621929626633946382809665030184657681020697153461645452915439832664394124397215457593328777358973612841611274612365164088665427438400 * y ^ 24 + 1265980013739924314437083369278130281713631424062739804082581714447956018562893708963700957502298816702786128952381080465802411929535981252028242124607776520003200 * y ^ 23 + 30851544958845816479765953496642128735355921784859232673379015313896586375615326585225313258822316823418136048629443428497074035782017950309050839420708639909963397781016000458028800 * y ^ 22 + 639247895938196410879345855453734279676073484215577741960434815011021181839048812709705618793886206088432964683223574470923576275382693332653945811333146477256644523481958985384442350260114472911705600 * y ^ 21 + 11378914145471114101140011286991723134802005603134877910797212826524363211568791510306358001744270472226566914685714506304459754130822384911760530742019488811704519767476487649044394679245029937637087537937361869660400640 * y ^ 20 + 175368000322084527518265960044209410350809289580278710067996938262456138449491405990332144773801764119933670730936032536549456526434876577222804398712591853369755780392816227440588373092284978575497187546201406361654045461424616581823027200 * y ^ 19 + 2353612291506246777369403026791906793160384352715080312326098690781046829963248517466145953488991836845571599287960746805103667625215207377961422925628056981759889967441254582946624621409730310556204586141798202953493579612526590402260651701560168357220249600 * y ^ 18 + 27623346741989448361737786536477567010070904910252608707509821601822734012558445677235639147816758542277030956837277695669534085932908049672285012934065361921973157082885151619362498233204228857956035982983870015038390030465478573858387812089027577257154520076004460816462438400 * y ^ 17 + 284321302054145324161654904432066972834331104945327315290398116908580614995832047447609701930958235644250483215610676585017528772569929583176601365058246496534483910052175359819470782006784320064033691774093229099619846258306720185558602004612719682368177708796064318680227887147433569148945612800 * y ^ 16 + 2570693749651885458070668080394719175014582395935945500270998250586849427397761154298531794537953544939574539766864915845752624926088019590505186640977218653082297936878538831468458012317283903829433848062728669096412405090727403904692224546933257804977437813942511787838532270068269212196157138013011906271796756480 * y ^ 15 + 20428375714099760466354705477330492913461282793318999639998123905277326368119340435152060992537118330133155975940486577828444605141339408725402632517056928062321311735645490038492852564258979191132783962354769099366728459965845311849181068260294527720094800189350771403727248066318960715043796354975564736706365506190372774263112908800 * y ^ 14 + 142601853269904487367260248826646383122986527185603266608569635455448701779023531883090495681868058385628312706080861382846607330281670537202847316030230225609469025943381569898157833224256870501244356499832176258609122772162412312722414455726425346281806058096518261818259720145855078398809267910534854326662319551488389702712065688637981171562460774400 * y ^ 13 + 872987922821246047672614795940333845366678682929575054412282120770676329282820206234663714334348672013977016509287360397362144662688880226010689358846836282238640498242683075422721492316168527534691695584808354610749934917254887475586815561281371878692186689467408927952842854992545957688924898704690626192211802502547705820808330541137832178570602447870699289878335385600 * y ^ 12 + 4673562978273250499751672582363038181326476108677435804952523301283560587192324501443708245998981566181515072292224523503847732968973038307219335032885289522959716730227311173502872572493848979614928216101803828503474891289125057401304119793225535154376097685107896123548453093838012438043821191982775886501923389523005653003488572591868979507521047338366868636524128837773155206485859123200 * y ^ 11 + 21788283001248069626693653334844364579617094323975247798287252251308876781585256198230988775172465743463914887954147316346840190876246585418502814234239226956458073059547549903659365330083769353485727440496254430438789581095315658964504509657245480497252001490787468181669762157216848066811019231753241016449428681680352174517231445397564509713268062429840417465343782875946471802653866992072764880546361584640 * y ^ 10 + 87945967608857241778588189217654223573190070428301714735483666331749105693975989850239335946719759469464304298191652226711765593533463835264296074653965829710085473267897703128470213441207145130767525992137524167769582446069613325721411673267665172837357811667500201852318658820985858858737560404821192662586740311762558237603203875065712499434475370967909214909038213892135146097863647677382878880601718192180605232772194457600 * y ^ 9 + 304963581122656638319167742121225713374608474683772431813005804869264680130235367653288624478057073937491593386497251016986628805427632975466655669249982555737631200637240818553151714882236022459144974128624152510374813336888695335783390757277036582629605291326391451456434468462791432740661153892376557352457496952526025706334782147686293407394953814781258185691956043734141529862196684835056871559555050367679173886218562496499941180880777260800 * y ^ 8 + 899129710326085239213128609179842787604307175889305438351853849858559861204649885841312821393526480934623467463645588439589153988648389943232590986741883047575960302156943658404990618214598419545390560903453693981529858627336824925693556021090140263807697097546081481549342794747247623643928807843721801719041011665974696973337528253297123401922625738472911289099529889023554970288825197504132871264174348476750252219710186479079062096644715642615317807044074035200 * y ^ 7 + 2222907368620159178657913874776500458890212054927837103675867931897879968136239594220186219021244120036838104690168580455873366117757395761549033734587876732013170668666739947973356516575005606171480556903105519127656627509331821951808710015269450720101894046258891745866211602167700050807564351296103700749096799309103206061783282896339616722456298608370605248193256913500513548675966333547362632252281388008498818017217468600828112216637309087749028268594059669564856068509036990400 * y ^ 6 + 4522148563573732729191350712415409376846782419473974374951248725990432910720525583614296198561579618387133287358595027486958933572152685609012190753176470685532515921509039219708896658329628786173871349444144537669448339368347431434756827941390716367499708737335842021116046455011979776769669293281670057882224343043397950317985961753710041068883259024265636394328719799890874348696587149078364176452245137760187959851080435092933494883470124701521334265418331367532583459094877360675279157427760137344 * y ^ 5 + 7371463185498871005803357605917534370394140547293450384396647920413617928171706179372683540039770756753298168892946200911538750545482916771149326024390501900863261733923879701751178874665109792104994581524071207287171379909823281136271435211497612337401508596770425743144234050905239743465339172058149264386337027223346907125621776631284118461740454723336974670235586768423844703212773104115049980677405067523831471488245419489051146409531248170927319837709611027569170144405566510034092499145376600126767067717016140080 * y ^ 4 + 9256826988732991363534049648149447082599452473108932463810473334714755570136745417399527889249301631643641577791311885498352408667912111187180246416567698234781806124503937433606534269701920450665979215526364536234597542975520764728213342871326287142306681394693438359776451094943710988736922959055103048831766951073848856166439885190523345550837430688462386494611287769956755380423054235442000302884848018560048112355045682231978304561755873050269473722125020387833375245283522762361139022370833181353500900407872709916408059884025826240 * y ^ 3 + 8406933049964821794952360257984242313446352424859440694310526486895286129388501526508203785928374976628006057474012038693333641513973883748324936096492471528108039971234305957824234419577181856709512450303506736047767133086849225219043878735611191016771227114728508547675788459770936265779323275881947936546137085486043822238426330979860120233915366736961495911927692094146931949793251780069728796731933208678777884498466286744166069926894890827422801541840483568739194617614219782157253930500344184912340383419574200466148244547621080531484370268879196860 * y ^ 2 + 4914527904382941399098330462281098509559927473145401946235845671168448305962126386422012330092514161179670150264298228337976361814773657860475213832627884292335017810168040408374735577375382902226104513357746657052817348244824033362009090100792156353345459095204142922217764718819026917128738845075835680687298889990587835502554492423042035782104690952944877173711116882710038143368525465377075726668345175276097712678359720402581928614856234383779686142476110606038467344812354928247020829917226103779212475461090810934355290371390802574585046642492679904602796200637322520 * y + 1388585958365101726103379185664677253292828803249110249883767249334775261260312929961644235954082041949652266200041948414140753518109170546883949613960782281026987512617573864404574912873871967106866355298348041958676352953256708551975353371240364049134598681979994822182507869336295957315595088944282047758137949149364994429040708004144987778532268180074580885091941893412514175028612255248886949924952585422055006998837808737922587297338841300264157315307497766527655074824967543746003721362386473860891926702999498134643640285570178172549670406699024736366236632506363622075212473411408451 := by
    have hIcc : Finset.Icc (1 : ℕ) 15 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} := by decide
    rw [hIcc]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have hv_eq : v = 8476415143314461789 + y := by omega
    rw [hv_eq]
    dsimp only [P30Z]
    ring
  have hpos : 0 < (∏ j ∈ Finset.Icc (1 : ℕ) 15, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 5 ^ 30 * P30Z v := by
    rw [hprod]
    positivity
  omega

private lemma negR30_s5_upper65 {v : ℤ} (hv : 8476415143314461789 ≤ v) :
    negR30_s5 (6 * v - 155) < 25 * 5 ^ 14 * (-R30Z v) := by
  set y := v - 8476415143314461789
  have hy0 : 0 ≤ y := by omega
  have hdiff : 25 * 5 ^ 14 * (-R30Z v) - negR30_s5 (6 * v - 155) =
      14021873309772085575430951680160800000 * y ^ 14 + 1663973069648245711829558962988983730288344493659396800000 * y ^ 13 + 91679422416619957292530929044940548726453663974373621325867175608759148800000 * y ^ 12 + 3108451378010242944232157851422821866368440891468046110181676929941580374172109178012516332800000 * y ^ 11 + 72458441915262506628104204833820213057872032450525236882794059974624874302467363678084365869739057919669911922800000 * y ^ 10 + 1228375668623004890550852770948530915435811750740698728575614797965782987892031378045748683875276121825173243206498292337561274098400000 * y ^ 9 + 15618333178792598734121350985505012401795194944922693340900210921234199096132969181951305023222098023362352399662313379631375069115945495301327781456400000 * y ^ 8 + 151299972422912319267234317429764109448624047853361853470701917079794881967022823165041183277251728954399931202830646959072714439620332765392958036739700721567342977622400000 * y ^ 7 + 1122171205250055137801570891435605630402041157349236608252015138304872039386901027154525772324222092286886911448043717103564944497198480693630430168540883548169078575240405452312915994719712500 * y ^ 6 + 6341325998382005624275603842889666708183991002040029603703310613361551803418133681164707185954154992769381676691976318227118467363302081793481546848889356134103833181638633458188078284500152054948064067058775000 * y ^ 5 + 26875855860689465345202156706678365918007753226527110509868746978609811970990769193513636486088764924879269959823450223763928275175191943136836608874523829548310474268873681723655566505848842024249929034216025984103630141800175000 * y ^ 4 + 82840331493485422613637755472964829890470056617991743849823451955236305774407261460345357804218538135325257307955937886087368069087449833293187459242224695658014994471034963275192011193377737066811704860399409335654456651730963920912115068621800000 * y ^ 3 + 175547260087142440233697044162018948330876331186462957833927419354200926304298284432912646557608644883211222381284338457873499641967301083674476184323784787098065873027983550691409798295677852263565048393659426497847247174786248209150640658698512178014463728076065625 * y ^ 2 + 228924839041541013147066644871229400688224412205621418221693099858324591935845828610465787732032478938837557535194368879212580501153012380231731981695123977636788171495982188790525914293704183683854204506080049448593715413034825265157506816475067194306565150240977746626642741059206250 * y + 138604426595181711737635559066270804779938062534945342673398124556047873514869120137104988968183901517239668498456910170886110373295914595106903199514999461531135747004275228997183258548894170490616296733208224870808199104164080104534751530101583335497816361330231507711805412247941312774907828407878125 := by
    have hv_eq : v = 8476415143314461789 + y := by omega
    rw [hv_eq]
    dsimp only [R30Z, negR30_s5]
    ring
  have hpos : 0 < 25 * 5 ^ 14 * (-R30Z v) - negR30_s5 (6 * v - 155) := by
    rw [hdiff]
    positivity
  omega

private lemma thresh_30_pos {v : ℤ} (hv : 8476415143314461789 ≤ v) :
    0 < 60750 * (10 * Q30Z v - 60750) + 24 * R30Z v := by
  set y := v - 8476415143314461789
  have hy0 : 0 ≤ y := by omega
  have heq : 60750 * (10 * Q30Z v - 60750) + 24 * R30Z v =
      1244160000 * y ^ 15 + 153656322947902561911148800000 * y ^ 14 + 8848163345194690369000684631691152759102822400000 * y ^ 13 + 315121644215889353737632353776481450714592337997649156280297228800000 * y ^ 12 + 7762028726210943736851167870743526296032435543598703032722158958058666018225267144320000 * y ^ 11 + 140061351047918615876052820486121552628096406810587129139329013598889761890147237295016981376162156343040000 * y ^ 10 + 1912498383712497088619479771991429539689867440748194076725854828070574829225081748154267897965531292737801234453454224788800000 * y ^ 9 + 20121433604941333613311093114477670006447406054672178465689141990533297980854656179469823387214509582138790066870936505836997016830539214865600000 * y ^ 8 + 164442330409460585781012171656101848887142025687052273329100000150482950098370291245774405479645353067898970189441539343644021032608595766877228887134254803483880000 * y ^ 7 + 1043813312990081557929462379110171368555880490635118664340433954414189504240275940767871720564843601663592815321952664211210144585358162344957773880147426670084366312449667276611820000 * y ^ 6 + 5103632274960509245807620045246975564480878777669636027865930949087798120213062679921990308205964984547245652893147886447522298946409686392406322253965978968086647151536156037816570724735351735782500000 * y ^ 5 + 18873846284639266744738267685312372425543136204250915142302159369612791953183674901676014404905806677834072223148906877893412798307301969838019042069265295550318480270740492266658207918090562283526737728155167157290100000 * y ^ 4 + 51095339559510839876581215395630814147932223781262409945048943482118093601097873993237968534335939508023850893959899361508013218872591974680533141883118734806364287640388398081248060482650480691998814459155528470612471649811717815430265000 * y ^ 3 + 95581022748383304339262033161258834413795960031157198872290015035515729246112427937821797078826865683247617799544365000303655073266550915094383080475237161565723375702125471960168384157364372185098458522714761552401375809794599062822135650673257917859340000 * y ^ 2 + 110453339777027504148885547379675828803090820394236033094718070155047152975978820195947292599629024799620080602110504263370150506139110765756608756899425096556478330190645439650084650449510878961932465513761390737428283007606758835556206877126365630910145166855635512113362500 * y + 59428738162242342932777719593694068607775013288325074294260506377521256032806256196595386486166696696439063032505655829204316283802302370480206963967413768983748562647580130608168684075349493667551417877833061470656026544366178915584955692183334884223262318978500286611256161992489034031875000 := by
    have hv_eq : v = 8476415143314461789 + y := by omega
    rw [hv_eq]
    dsimp only [Q30Z, R30Z]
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

private lemma asymp30_excl {m n : ℕ} (hmn : n < m) (hv_ge : (8476415143314461789 : ℤ) ≤ ((2 * n + 31 : ℕ) : ℤ))
    (hmid : P30 (2 * m + 31) = 25 * P30 (2 * n + 31)) : False := by
  set u : ℤ := ((2 * m + 31 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 31 : ℕ) : ℤ)
  have hv31 : 31 ≤ v := by omega
  have hvu : v < u := by omega
  have hPeq : P30Z u = 25 * P30Z v := by
    have hzm : (P30 (2 * m + 31) : ℤ) = P30Z u := P30_cast (by omega)
    have hzn : (P30 (2 * n + 31) : ℤ) = P30Z v := P30_cast (by omega)
    have hmidz : (P30 (2 * m + 31) : ℤ) = 25 * (P30 (2 * n + 31) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  have hu65 : 5 * u < 6 * v := by
    by_contra hge
    have h65 : 6 * v ≤ 5 * u := by omega
    have hprod_le : (∏ j ∈ Finset.Icc (1 : ℕ) 15, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) ≤
        ∏ j ∈ Finset.Icc (1 : ℕ) 15, ((5 * u) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
      refine finset_prod_le_prod_int ?_ ?_
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have h2j : 2 * (j : ℤ) - 1 ≤ 29 := by omega
        have h1 : 0 ≤ 2 * (j : ℤ) - 1 := by omega
        have hsq : (2 * (j : ℤ) - 1) ^ 2 ≤ 841 := by nlinarith
        nlinarith
      · intro j _
        have hsq : (6 * v) ^ 2 ≤ (5 * u) ^ 2 := by nlinarith
        omega
    have hgt := P30Z_hom65_gt hv_ge
    rw [← P30Z_prod_scaled5 u] at hprod_le
    linarith only [hPeq, hgt, hprod_le]
  have hR_bound : 25 * R30Z v < R30Z u := by
    have hs5_lt : negR30_s5 (5 * u - 155) < negR30_s5 (6 * v - 155) :=
      negR30_s5_strictMono (by omega) (by omega)
    have hup65 := negR30_s5_upper65 hv_ge
    rw [← negR30_s5_eval u] at hs5_lt
    linarith only [hs5_lt, hup65]
  have hQu_lt_5Qv : Q30Z u < 5 * Q30Z v := by
    have hsq_eq : Q30Z u ^ 2 + R30Z u = 25 * Q30Z v ^ 2 + 25 * R30Z v := by
      linarith only [P30Z_eq u, P30Z_eq v, hPeq]
    have hsq_lt : Q30Z u ^ 2 < (5 * Q30Z v) ^ 2 := by linarith only [hsq_eq, hR_bound]
    have hQv_pos := Q30Z_pos hv31
    nlinarith only [hsq_lt, hQv_pos]
  obtain ⟨d, hd⟩ := Q30Z_diff_60750_dvd ((m : ℤ) + 15) ((n : ℤ) + 15)
  have hu_eq : 2 * ((m : ℤ) + 15) + 1 = u := by dsimp [u]; ring
  have hv_eq : 2 * ((n : ℤ) + 15) + 1 = v := by dsimp [v]; ring
  rw [hu_eq, hv_eq] at hd
  have hd_pos : 1 ≤ d := by nlinarith only [hd, hQu_lt_5Qv]
  have hQu_le : Q30Z u ≤ 5 * Q30Z v - 60750 := by nlinarith only [hd, hd_pos]
  have hQu_nonneg : 0 ≤ Q30Z u := le_of_lt (Q30Z_pos (by omega))
  have hsq_le : Q30Z u ^ 2 ≤ (5 * Q30Z v - 60750) ^ 2 := by nlinarith only [hQu_le, hQu_nonneg]
  have hRu_lt : R30Z u < R30Z v := R30Z_lt_of_lt hv31 hvu
  have hsq_eq : Q30Z u ^ 2 + R30Z u = 25 * Q30Z v ^ 2 + 25 * R30Z v := by
    linarith only [P30Z_eq u, P30Z_eq v, hPeq]
  have hneg_t : 60750 * (10 * Q30Z v - 60750) + 24 * R30Z v < 0 := by
    linarith only [hsq_le, hRu_lt, hsq_eq]
  exact absurd (thresh_30_pos hv_ge) (not_lt.mpr (le_of_lt hneg_t))

/-! ## 4. Main Theorems -/

/-- No integers `m ≥ n + 30` satisfy `∏_{i=1}^{30} (m + i) = 25 * ∏_{i=1}^{30} (n + i)`. -/
theorem no_sol_twenty_five_thirty_Icc :
    ¬ ∃ (m n : ℕ), m ≥ n + 30 ∧
      (∏ i ∈ Finset.Icc 1 30, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 30, (n + i)) := by
  rintro ⟨m, n, hmn, heq⟩
  have hmid : P30 (2 * m + 31) = 25 * P30 (2 * n + 31) := by
    have hm := prod30_midpoint m
    have hn := prod30_midpoint n
    have hmul : 2 ^ 30 * (∏ i ∈ Finset.Icc 1 30, (m + i)) =
        25 * (2 ^ 30 * (∏ i ∈ Finset.Icc 1 30, (n + i))) := by
      calc 2 ^ 30 * (∏ i ∈ Finset.Icc 1 30, (m + i))
          = 2 ^ 30 * (25 * (∏ i ∈ Finset.Icc 1 30, (n + i))) := by rw [heq]
        _ = 25 * (2 ^ 30 * (∏ i ∈ Finset.Icc 1 30, (n + i))) := by ring
    linarith only [hm, hn, hmul]
  by_cases hn_base : n < 321
  · exact base30_excl n hn_base m hmid
  · by_cases hv_cut : ((2 * n + 31 : ℕ) : ℤ) < 8476415143314461789
    · exact checkChain_sound cf_chain30_ok (by omega) (by omega) hv_cut (by omega) hmid
    · exact asymp30_excl (by omega) (by omega) hmid

/-- Official `Finset.range 30` formulation matching Erdős #686 (`N = 25`, `k = 30`). -/
theorem no_sol_twenty_five_thirty :
    ¬ ∃ (m n : ℕ), m ≥ n + 30 ∧
      (∏ i ∈ Finset.range 30, (m + i + 1)) = 25 * (∏ i ∈ Finset.range 30, (n + i + 1)) := by
  rintro ⟨m, n, hmn, heq⟩
  rw [prod30_range_eq_Icc m, prod30_range_eq_Icc n] at heq
  exact no_sol_twenty_five_thirty_Icc ⟨m, n, hmn, heq⟩

private lemma prod30_pos (n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 30, (n + i) := by
  apply Nat.pos_of_ne_zero
  intro h0
  obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.mp h0
  rw [Finset.mem_Icc] at hi
  omega

/-- Full unrestricted length-30 exclusion (`m, n : ℕ`, no disjointness assumption needed). -/
theorem length_thirty (m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 30, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 30, (n + i)) := by
  intro heq
  by_cases hmn : m ≥ n + 30
  · exact no_sol_twenty_five_thirty_Icc ⟨m, n, hmn, heq⟩
  · by_cases hn_base : n < 321
    · have hmid : P30 (2 * m + 31) = 25 * P30 (2 * n + 31) := by
        have hm := prod30_midpoint m
        have hn := prod30_midpoint n
        have hmul : 2 ^ 30 * (∏ i ∈ Finset.Icc 1 30, (m + i)) =
            25 * (2 ^ 30 * (∏ i ∈ Finset.Icc 1 30, (n + i))) := by
          calc 2 ^ 30 * (∏ i ∈ Finset.Icc 1 30, (m + i))
              = 2 ^ 30 * (25 * (∏ i ∈ Finset.Icc 1 30, (n + i))) := by rw [heq]
            _ = 25 * (2 ^ 30 * (∏ i ∈ Finset.Icc 1 30, (n + i))) := by ring
        linarith only [hm, hn, hmul]
      exact base30_excl n hn_base m hmid
    · have h_pt : ∀ i ∈ Finset.Icc 1 30, 10 * (m + i) ≤ 11 * (n + i) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        omega
      have hprod : ∏ i ∈ Finset.Icc 1 30, (10 * (m + i)) ≤
          ∏ i ∈ Finset.Icc 1 30, (11 * (n + i)) := finset_prod_le_prod_nat h_pt
      have hcard : (Finset.Icc 1 30).card = 30 := by simp [Nat.card_Icc]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard,
          Finset.prod_mul_distrib, Finset.prod_const, hcard, heq] at hprod
      have hP : 0 < ∏ i ∈ Finset.Icc 1 30, (n + i) := prod30_pos n
      have hpow : 11 ^ 30 < 10 ^ 30 * 25 := by norm_num
      nlinarith

/-- Direct interface to the `k = 30` case of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem no_ratio_twenty_five_thirty (m n : ℕ) :
    (25 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 30, (m + i)) / (∏ i ∈ Finset.Icc 1 30, (n + i)) := by
  intro h
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 30, (n + i) := prod30_pos n
  have hd : ((∏ i ∈ Finset.Icc 1 30, (n + i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hz := (eq_div_iff hd).mp h
  have hn : 25 * (∏ i ∈ Finset.Icc 1 30, (n + i)) = ∏ i ∈ Finset.Icc 1 30, (m + i) := by
    exact_mod_cast hz
  exact length_thirty m n hn.symm

/-- Bridge theorem discharging the `k = 30` branch of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem erdos_686_variants_twenty_five_k30_bridge :
    ¬ ∃ (n : ℕ), ∃ m ≥ n + 30,
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 30, (m + i)) / (∏ i ∈ Finset.Icc 1 30, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  exact no_ratio_twenty_five_thirty m n h

end Contribution.Erdos686ThirtyTwentyFive
