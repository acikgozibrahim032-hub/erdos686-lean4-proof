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
# Unconditional Exclusion of k = 32 for Erdős Problem #686 (N = 25)

Proves via exact unscaled polynomial square-completion (`P_32(x) = Q_32(x)^2 + R_32(x)`,
`S = 1`), modular congruence (`6442450944 ∣ 5 * Q_32(2*b + 1) - Q_32(2*a + 1)` from
`Q_32(2*a + 1) ≡ 2^30 [MOD 2^31]` and `3 ∣ Q_32(x)`), Level-1 Taylor-shift positivity above
`v_0 = 5552121`, an exact 16th-power sandwich (`(x^2 - 342)^16 < P_32(x) < (x^2 - 341)^16`) feeding
a 3-window continued-fraction lattice elimination across `1786 ≤ v < 5552121` (`decide +kernel`),
and finite bracket verification over `0 ≤ n < 877` (`decide +kernel`), that no integers `m, n : ℕ`
satisfy `∏ i ∈ Finset.Icc 1 32, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 32, (n + i)` (nor `Finset.range 32`,
nor rational quotient `25`).
-/

namespace Contribution.Erdos686ThirtyTwoTwentyFive

def P32 (x : ℕ) : ℕ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) *
    (x2 - 529) * (x2 - 625) * (x2 - 729) * (x2 - 841) * (x2 - 961)

def P32Z (x : ℤ) : ℤ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) *
    (x2 - 529) * (x2 - 625) * (x2 - 729) * (x2 - 841) * (x2 - 961)

def Q32Z (x : ℤ) : ℤ :=
  x ^ 16 - 2728 * x ^ 14 + 2884860 * x ^ 12 - 1508908632 * x ^ 10 + 412724580774 * x ^ 8 - 57556042581528 * x ^ 6 + 3605806068591804 * x ^ 4 - 129764586585016680 * x ^ 2 - 44437931297372228319

def R32Z (x : ℤ) : ℤ :=
  -82747982211764142997504 * x ^ 14 + 149323133602525446120931328 * x ^ 12 - 100714780617924037893859311616 * x ^ 10 + 31725719087519879657985757151232 * x ^ 8 - 4807552178413097889258132964638720 * x ^ 6 + 312266646810607902726297446674071552 * x ^ 4 - 11577795560708127373619129466319011840 * x ^ 2 - 1974692912846687924817127587954227675136

def negR32_s5 (t : ℤ) : ℤ :=
  82747982211764142997504 * t ^ 14 + 191147838909175170324234240 * t ^ 13 + 201272978890027234019717939200 * t ^ 12 + 127912502658534634731023106048000 * t ^ 11 + 54749353911525069934605453230080000 * t ^ 10 + 16674664485437722246439058486067200000 * t ^ 9 + 3721347094146904424839284674002944000000 * t ^ 8 + 617258065201133770628578277955993600000000 * t ^ 7 + 76332653515565052418932226702442496000000000 * t ^ 6 + 6989718761512387131145729961090875392000000000 * t ^ 5 + 465492075367355341613519347166383964160000000000 * t ^ 4 + 21808366569222073237714979903693547110400000000000 * t ^ 3 + 677597240289126644269159682623112478720000000000000 * t ^ 2 + 12461663052398292360413672632708906352640000000000000 * t + 102109793460859693638744870940101417369600000000000000

def D2 : ℤ := 10000000000000000000000000
def M2_lo : ℤ := 12228445449938518419411443
def M2_hi : ℤ := 12228445449938518419411444
def D1 : ℤ := 10000000000000000000000000
def A_lo : ℤ := 11058230170302351967323131
def A_hi : ℤ := 11058230170302351967323132

private lemma mul_lt_mul_nat {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hd : 0 < d) :
    a * c < b * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt hcd))
    (Nat.mul_lt_mul_of_pos_right hab hd)

private lemma P32_strictMono {a b : ℕ} (ha : 31 ≤ a) (hab : a < b) : P32 a < P32 b := by
  have hb : 31 ≤ b := by omega
  have hab2 : a * a < b * b := mul_lt_mul_nat hab hab (by omega)
  have ha2 : 961 ≤ a * a := Nat.mul_le_mul ha ha
  dsimp only [P32]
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
  exact mul_lt_mul_nat p14 (by omega : a * a - 961 < b * b - 961) (by omega)

private lemma P32_mono {a b : ℕ} (ha : 31 ≤ a) (hab : a ≤ b) : P32 a ≤ P32 b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P32_strictMono ha hlt)

private lemma P32_cast {x : ℕ} (hx : 31 ≤ x) : (P32 x : ℤ) = P32Z (x : ℤ) := by
  have h961 : 961 ≤ x * x := Nat.mul_le_mul hx hx
  dsimp only [P32, P32Z]
  zify [show 1 ≤ x * x by omega, show 9 ≤ x * x by omega, show 25 ≤ x * x by omega,
    show 49 ≤ x * x by omega, show 81 ≤ x * x by omega, show 121 ≤ x * x by omega,
    show 169 ≤ x * x by omega, show 225 ≤ x * x by omega, show 289 ≤ x * x by omega,
    show 361 ≤ x * x by omega, show 441 ≤ x * x by omega, show 529 ≤ x * x by omega,
    show 625 ≤ x * x by omega, show 729 ≤ x * x by omega, show 841 ≤ x * x by omega, h961]

private lemma prod32_midpoint (m : ℕ) :
    2 ^ 32 * (∏ i ∈ Finset.Icc 1 32, (m + i)) = P32 (2 * m + 33) := by
  have hIcc : Finset.Icc 1 32 =
      {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
        17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32} := by
    decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  zify
  rw [P32_cast (by omega)]
  dsimp only [P32Z]
  push_cast
  ring

private lemma prod32_range_eq_Icc (m : ℕ) :
    (∏ i ∈ Finset.range 32, (m + i + 1)) = ∏ i ∈ Finset.Icc 1 32, (m + i) := by
  have hIcc : Finset.Icc 1 32 = (Finset.range 32).image (· + 1) := by decide
  rw [hIcc, Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-! ## 1. Finite Bracket Verification for 0 ≤ n < 877 -/

def advanceBracket32 (rhs u : ℕ) : ℕ → ℕ
  | 0 => u
  | fuel + 1 => if P32 u < rhs then advanceBracket32 rhs (u + 2) fuel else u

def findBracket32 (v : ℕ) : ℕ :=
  let rhs := 25 * P32 v
  let u0 := if v < 100 then 35 else 2 * ((v * 11058230170) / 20000000000) + 1
  advanceBracket32 rhs u0 40

def check32_v (v : ℕ) : Bool :=
  let rhs := 25 * P32 v
  let u := findBracket32 v
  decide (u ≥ 33 ∧ u % 2 = 1 ∧ P32 (u - 2) < rhs ∧ rhs < P32 u)

def stepBase32 (n : ℕ) : Bool := check32_v (2 * n + 33)

def checkBlock (stepFn : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepFn (start + k) && checkBlock stepFn start k

theorem base32_ok : checkBlock stepBase32 0 877 = true := by
  decide +kernel

private lemma check32_v_sound {v : ℕ} (hc : check32_v v = true) :
    ∀ m : ℕ, P32 (2 * m + 33) ≠ 25 * P32 v := by
  simp only [check32_v, decide_eq_true_eq] at hc
  rcases hc with ⟨hu33, hu_odd, hlo, hhi⟩
  intro m heq
  set u := findBracket32 v
  set x := 2 * m + 33
  by_cases hxu : x < u
  · have hle : x ≤ u - 2 := by omega
    have hpm : P32 x ≤ P32 (u - 2) := P32_mono (by omega) hle
    omega
  · have hge : u ≤ x := by omega
    have hpm : P32 u ≤ P32 x := P32_mono (by omega) hge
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

private lemma base32_excl : ∀ n < 877, ∀ m : ℕ, P32 (2 * m + 33) ≠ 25 * P32 (2 * n + 33) := by
  intro n hn m
  have hstep : stepBase32 (0 + n) = true := checkBlock_sound base32_ok n hn
  simp only [Nat.zero_add, stepBase32] at hstep
  exact check32_v_sound hstep m

/-! ## 2. Exact 16th-Power Sandwich & Continued-Fraction Lattice Exclusion (1786 ≤ v < 5552121) -/

def checkPair32 (v u : ℤ) : Bool :=
  if v < 1786 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1 then true
  else if ¬ (M2_lo * (v * v - 342) < D2 * (u * u - 341) ∧
             D2 * (u * u - 342) < M2_hi * (v * v - 341)) then true
  else decide (P32 u.toNat ≠ 25 * P32 v.toNat)

def checkRangeA (pk qk pk1 qk1 B A_lo_w : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let A := A_lo_w + (k : ℤ)
    checkPair32 (A * qk + B * qk1) (A * pk + B * pk1) && checkRangeA pk qk pk1 qk1 B A_lo_w k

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
  checkRangeB pk qk pk1 qk1 det 42

def checkChain (lo : ℤ) : List (ℤ × ℤ × ℤ × ℤ × ℤ) → ℤ → Bool
  | [], hi => decide (hi ≤ lo)
  | (pk, qk, pk1, qk1, det) :: rest, hi =>
    decide (qk ≤ lo) && checkWindow pk qk pk1 qk1 det && checkChain qk1 rest hi

def cfWindows32 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (1975, 1786, 12059, 10905, -1),
  (12059, 10905, 1545527, 1397626, 1),
  (1545527, 1397626, 10830748, 9794287, -1)
]

theorem cf_chain32_ok : checkChain 1786 cfWindows32 5552121 = true := by
  decide +kernel

private lemma P32Z_lt_pow16 {x : ℤ} (hx : 33 ≤ x) : P32Z x < (x ^ 2 - 341) ^ 16 := by
  set y := x - 33
  have hy0 : 0 ≤ y := by omega
  have heq : (x ^ 2 - 341) ^ 16 - P32Z x =
      742016 * y ^ 28 + 685622784 * y ^ 27 + 301997543936 * y ^ 26 + 84399381141504 * y ^ 25 + 16804538957972480 * y ^ 24 + 2537573765455872000 * y ^ 23 + 302068761895936868352 * y ^ 22 + 29087993841540982013952 * y ^ 21 + 2307329774879296550158336 * y ^ 20 + 152741026500642701937868800 * y ^ 19 + 8518582224099579660426280960 * y ^ 18 + 403006097219383241424019390464 * y ^ 17 + 16250147598463676303171415834624 * y ^ 16 + 560187175669442779013184573407232 * y ^ 15 + 16535809975588918699761669484052480 * y ^ 14 + 418052856950495121987306772192296960 * y ^ 13 + 9042218818556013039060563784957427712 * y ^ 12 + 166914081576636452715422190152630403072 * y ^ 11 + 2619270700204325893750048173691173339136 * y ^ 10 + 34745281662699043733162096519071043420160 * y ^ 9 + 386638625352337975067348742237862466945024 * y ^ 8 + 3572198165787257680500871814393837949812736 * y ^ 7 + 27025999664172853624484050513849701267144704 * y ^ 6 + 164307132851036204134569892158581897561112576 * y ^ 5 + 781711092188945047767603492128802053176688640 * y ^ 4 + 2798467674788587766740377421581706576149872640 * y ^ 3 + 7078627815095323367202621571732318038305800192 * y ^ 2 + 11264427755038027682179690120288760087804116992 * y + 8473273765138530426540375782729455426166849536 := by
    have hx_eq : x = 33 + y := by omega
    rw [hx_eq]
    dsimp only [P32Z]
    ring
  have hpos : 0 < (x ^ 2 - 341) ^ 16 - P32Z x := by
    rw [heq]
    positivity
  omega

private lemma pow16_lt_P32Z {x : ℤ} (hx : 217 ≤ x) : (x ^ 2 - 342) ^ 16 < P32Z x := by
  set y := x - 217
  have hy0 : 0 ≤ y := by omega
  have heq : P32Z x - (x ^ 2 - 342) ^ 16 =
      16 * y ^ 30 + 104160 * y ^ 29 + 326915464 * y ^ 28 + 658775134304 * y ^ 27 + 957611282395344 * y ^ 26 + 1069551913218743136 * y ^ 25 + 954620647951012800420 * y ^ 24 + 699160087778301223183200 * y ^ 23 + 428145648773273182539321456 * y ^ 22 + 222246309963736554100022562144 * y ^ 21 + 98794208657152949762542092404472 * y ^ 20 + 37894459069473994444398787434405600 * y ^ 19 + 12611929323913982378766327535003506000 * y ^ 18 + 3656344731260217194764720305721014963168 * y ^ 17 + 925674687676763800321219416844669261212282 * y ^ 16 + 204904040664046679916531412670298306565124256 * y ^ 15 + 39658578915956057242375308115937437632524542160 * y ^ 14 + 6703638780476833525463211175471081256043955630240 * y ^ 13 + 987219544909694985658248796462500415052054636152696 * y ^ 12 + 126176698833447508722685853692371663474046952954349344 * y ^ 11 + 13919600233114407090013981823223989609809778334956204016 * y ^ 10 + 1315536206385440245021641728826611912826082572186683296800 * y ^ 9 + 105445966632942475159217900049357178649742435969440987562276 * y ^ 8 + 7071517445691116373463636334530120185196880702016976459673376 * y ^ 7 + 389483152615890228000149772168157843473933725425989939254004816 * y ^ 6 + 17163289508299566433486627284299164846439091387701167494230860064 * y ^ 5 + 582172905943727314558686144877321486838571581886538718742464455240 * y ^ 4 + 14288911179052878988497547754465499470534655427753939299845427032480 * y ^ 3 + 226715201350701570246777209763357712514434966360575145147562764366832 * y ^ 2 + 1777617523109777456403208534528665877487271706577442065114337839490208 * y + 926851070661092227650971472758033182978842279631458041924503666889279 := by
    have hx_eq : x = 217 + y := by omega
    rw [hx_eq]
    dsimp only [P32Z]
    ring
  have hpos : 0 < P32Z x - (x ^ 2 - 342) ^ 16 := by
    rw [heq]
    positivity
  omega

private lemma quad_and_lin_bounds {u v : ℤ} (hv : 217 ≤ v) (hvu : v < u)
    (hPeq : P32Z u = 25 * P32Z v) :
    M2_lo * (v * v - 342) < D2 * (u * u - 341) ∧
    D2 * (u * u - 342) < M2_hi * (v * v - 341) ∧
    A_lo * v ^ 2 - 40 * D1 < D1 * u * v ∧
    D1 * u < A_hi * v := by
  have hu217 : 217 ≤ u := by omega
  have hM2_lo_pow : M2_lo ^ 16 < 25 * D2 ^ 16 := by dsimp [M2_lo, D2]; norm_num
  have hM2_hi_pow : 25 * D2 ^ 16 < M2_hi ^ 16 := by dsimp [M2_hi, D2]; norm_num
  have hv_lo_pos : 0 < v ^ 2 - 342 := by nlinarith
  have hv_hi_pos : 0 < v ^ 2 - 341 := by nlinarith
  have hu_lo_pos : 0 < u ^ 2 - 342 := by nlinarith
  have hu_hi_pos : 0 < u ^ 2 - 341 := by nlinarith
  have hD2_pos : 0 < D2 := by dsimp [D2]; norm_num
  have hM2_lo_pos : 0 < M2_lo := by dsimp [M2_lo]; norm_num
  have hM2_hi_pos : 0 < M2_hi := by dsimp [M2_hi]; norm_num
  have hquad_lo : M2_lo * (v ^ 2 - 342) < D2 * (u ^ 2 - 341) := by
    have hpow : (M2_lo * (v ^ 2 - 342)) ^ 16 < (D2 * (u ^ 2 - 341)) ^ 16 := by
      rw [mul_pow, mul_pow]
      have h1 : (v ^ 2 - 342) ^ 16 < P32Z v := pow16_lt_P32Z hv
      have h2 : P32Z u < (u ^ 2 - 341) ^ 16 := P32Z_lt_pow16 (by omega)
      have h3 : 25 * (v ^ 2 - 342) ^ 16 < (u ^ 2 - 341) ^ 16 := by linarith only [h1, h2, hPeq]
      have hD2_16_pos : 0 < D2 ^ 16 := pow_pos hD2_pos 16
      have hv_16_pos : 0 < (v ^ 2 - 342) ^ 16 := pow_pos hv_lo_pos 16
      calc M2_lo ^ 16 * (v ^ 2 - 342) ^ 16
          < (25 * D2 ^ 16) * (v ^ 2 - 342) ^ 16 := mul_lt_mul_of_pos_right hM2_lo_pow hv_16_pos
        _ = D2 ^ 16 * (25 * (v ^ 2 - 342) ^ 16) := by ring
        _ < D2 ^ 16 * (u ^ 2 - 341) ^ 16 := mul_lt_mul_of_pos_left h3 hD2_16_pos
    exact lt_of_pow_lt_pow_left₀ 16 (by positivity) hpow
  have hquad_hi : D2 * (u ^ 2 - 342) < M2_hi * (v ^ 2 - 341) := by
    have hpow : (D2 * (u ^ 2 - 342)) ^ 16 < (M2_hi * (v ^ 2 - 341)) ^ 16 := by
      rw [mul_pow, mul_pow]
      have h1 : (u ^ 2 - 342) ^ 16 < P32Z u := pow16_lt_P32Z hu217
      have h2 : P32Z v < (v ^ 2 - 341) ^ 16 := P32Z_lt_pow16 (by omega)
      have h3 : (u ^ 2 - 342) ^ 16 < 25 * (v ^ 2 - 341) ^ 16 := by linarith only [h1, h2, hPeq]
      have hD2_16_pos : 0 < D2 ^ 16 := pow_pos hD2_pos 16
      have hv_16_pos : 0 < (v ^ 2 - 341) ^ 16 := pow_pos hv_hi_pos 16
      calc D2 ^ 16 * (u ^ 2 - 342) ^ 16
          < D2 ^ 16 * (25 * (v ^ 2 - 341) ^ 16) := mul_lt_mul_of_pos_left h3 hD2_16_pos
        _ = (25 * D2 ^ 16) * (v ^ 2 - 341) ^ 16 := by ring
        _ < M2_hi ^ 16 * (v ^ 2 - 341) ^ 16 := mul_lt_mul_of_pos_right hM2_hi_pow hv_16_pos
    exact lt_of_pow_lt_pow_left₀ 16 (by positivity) hpow
  have hlin_hi : D1 * u < A_hi * v := by
    have h342 : 342 * D2 < 341 * M2_hi := by dsimp [D2, M2_hi]; norm_num
    have hu2_lt : D2 * u ^ 2 < M2_hi * v ^ 2 := by linarith only [hquad_hi, h342]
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
  have hlin_lo : A_lo * v ^ 2 - 40 * D1 < D1 * u * v := by
    have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
    have hA_lo_pos : 0 < A_lo := by dsimp [A_lo]; norm_num
    have hc4 : 0 < D1 ^ 2 * M2_lo - D2 * A_lo ^ 2 := by dsimp [D1, M2_lo, D2, A_lo]; norm_num
    have hc2 : 0 < (D1 ^ 2 * (341 * D2 - 342 * M2_lo) + 80 * D1 * D2 * A_lo) * 217 ^ 2 - 1600 * D1 ^ 2 * D2 := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hc2_pos : 0 < D1 ^ 2 * (341 * D2 - 342 * M2_lo) + 80 * D1 * D2 * A_lo := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hv_sq_ge : 217 ^ 2 ≤ v ^ 2 := by nlinarith only [hv]
    have hv_sq_pos : 0 < v ^ 2 := by positivity
    have hpoly_pos : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
        (D1 ^ 2 * (341 * D2 - 342 * M2_lo) + 80 * D1 * D2 * A_lo) * v ^ 2 - 1600 * D1 ^ 2 * D2 := by
      have h1 : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 := by positivity
      have h2 : (D1 ^ 2 * (341 * D2 - 342 * M2_lo) + 80 * D1 * D2 * A_lo) * 217 ^ 2 ≤
          (D1 ^ 2 * (341 * D2 - 342 * M2_lo) + 80 * D1 * D2 * A_lo) * v ^ 2 :=
        mul_le_mul_of_nonneg_left hv_sq_ge (le_of_lt hc2_pos)
      linarith only [h1, h2, hc2]
    have hsq_le : D2 * (A_lo * v ^ 2 - 40 * D1) ^ 2 <
        D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 342) + 341 * D2) := by
      have hid : D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 342) + 341 * D2) -
          D2 * (A_lo * v ^ 2 - 40 * D1) ^ 2 =
          (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
          (D1 ^ 2 * (341 * D2 - 342 * M2_lo) + 80 * D1 * D2 * A_lo) * v ^ 2 - 1600 * D1 ^ 2 * D2 := by
        ring
      linarith only [hid, hpoly_pos]
    have hmul_u2 : M2_lo * (v ^ 2 - 342) + 341 * D2 < D2 * u ^ 2 := by linarith only [hquad_lo]
    have hsq_lt : D2 * (A_lo * v ^ 2 - 40 * D1) ^ 2 < D2 * (D1 * u * v) ^ 2 := by
      calc D2 * (A_lo * v ^ 2 - 40 * D1) ^ 2
          < D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 342) + 341 * D2) := hsq_le
        _ < D1 ^ 2 * v ^ 2 * (D2 * u ^ 2) := mul_lt_mul_of_pos_left hmul_u2 (by positivity)
        _ = D2 * (D1 * u * v) ^ 2 := by ring
    have hsq' : (A_lo * v ^ 2 - 40 * D1) ^ 2 < (D1 * u * v) ^ 2 :=
      lt_of_mul_lt_mul_left hsq_lt (le_of_lt hD2_pos)
    have hrhs_pos : 0 < D1 * u * v := by positivity
    nlinarith only [hsq', hrhs_pos]
  refine ⟨?_, ?_, hlin_lo, hlin_hi⟩
  · simpa [sq] using hquad_lo
  · simpa [sq] using hquad_hi

private lemma checkRangeA_sound {pk qk pk1 qk1 B A_lo_w : ℤ} {k : ℕ}
    (h : checkRangeA pk qk pk1 qk1 B A_lo_w k = true) :
    ∀ t < k, checkPair32 ((A_lo_w + (t : ℤ)) * qk + B * qk1) ((A_lo_w + (t : ℤ)) * pk + B * pk1) = true := by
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
    (hv_ge1786 : (1786 : ℤ) ≤ ((2 * n + 33 : ℕ) : ℤ))
    (hv_lo : qk ≤ ((2 * n + 33 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 33 : ℕ) : ℤ) ≤ qk1)
    (hmn : n < m)
    (hmid : P32 (2 * m + 33) = 25 * P32 (2 * n + 33)) : False := by
  simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hqk_pos, hqk_lt, hdet_pm, hdet_eq, herr_lo, herr_hi⟩, hRB⟩
  set u : ℤ := ((2 * m + 33 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 33 : ℕ) : ℤ)
  have hPeq : P32Z u = 25 * P32Z v := by
    have hzm : (P32 (2 * m + 33) : ℤ) = P32Z u := P32_cast (by omega)
    have hzn : (P32 (2 * n + 33) : ℤ) = P32Z v := P32_cast (by omega)
    have hmidz : (P32 (2 * m + 33) : ℤ) = 25 * (P32 (2 * n + 33) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  obtain ⟨hquad_lo, hquad_hi, hlin_lo, hlin_hi⟩ :=
    quad_and_lin_bounds (by omega) (by omega) hPeq
  set b : ℤ := qk * u - pk * v
  have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
  have hv_pos : 0 < v := by omega
  have hb_lo : -41 ≤ b := by
    have hmul : qk * (A_lo * v ^ 2 - 40 * D1) < qk * (D1 * u * v) :=
      mul_lt_mul_of_pos_left hlin_lo hqk_pos
    have h1 : (qk * A_lo - D1 * pk) * v ^ 2 - 40 * D1 * qk < (D1 * v) * b := by
      have hrhs : (D1 * v) * b = qk * (D1 * u * v) - D1 * pk * v ^ 2 := by dsimp [b]; ring
      have hlhs : (qk * A_lo - D1 * pk) * v ^ 2 - 40 * D1 * qk =
          qk * (A_lo * v ^ 2 - 40 * D1) - D1 * pk * v ^ 2 := by ring
      linarith only [hmul, hrhs, hlhs]
    have h2 : -(D1 * v) < (qk * A_lo - D1 * pk) * v ^ 2 := by
      by_cases hneg : qk * A_lo - D1 * pk < 0
      · have hle : (qk * A_lo - D1 * pk) * qk1 ≤ (qk * A_lo - D1 * pk) * v := by
          nlinarith only [hneg, hv_hi]
        have hlt : -D1 < (qk * A_lo - D1 * pk) * v := lt_of_lt_of_le herr_lo hle
        nlinarith only [hlt, hv_pos]
      · have hnn : 0 ≤ (qk * A_lo - D1 * pk) * v ^ 2 := by nlinarith only [hneg, hv_pos]
        nlinarith only [hnn, hD1_pos, hv_pos]
    have h3 : -40 * (D1 * v) ≤ -40 * D1 * qk := by nlinarith only [hv_lo, hD1_pos]
    have h4 : (D1 * v) * (-41) < (D1 * v) * b := by linarith only [h1, h2, h3]
    have h5 : -41 < b := lt_of_mul_lt_mul_left h4 (mul_nonneg (le_of_lt hD1_pos) (le_of_lt hv_pos))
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
  have hj_lt : j < 42 := by omega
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
  dsimp only [checkPair32] at hpair
  have hcond1 : ¬ (v < 1786 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1) := by omega
  have hcond2 : ¬ ¬ (M2_lo * (v * v - 342) < D2 * (u * u - 341) ∧
      D2 * (u * u - 342) < M2_hi * (v * v - 341)) := not_not.mpr ⟨hquad_lo, hquad_hi⟩
  simp only [hcond1, hcond2, ↓reduceIte, decide_eq_true_eq] at hpair
  have hu_toNat : u.toNat = 2 * m + 33 := by dsimp [u]; omega
  have hv_toNat : v.toNat = 2 * n + 33 := by dsimp [v]; omega
  rw [hu_toNat, hv_toNat] at hpair
  exact hpair hmid

private lemma checkChain_sound {lo hi : ℤ} {ws : List (ℤ × ℤ × ℤ × ℤ × ℤ)} {m n : ℕ}
    (hc : checkChain lo ws hi = true)
    (hv_ge1786 : (1786 : ℤ) ≤ ((2 * n + 33 : ℕ) : ℤ))
    (hv_lo : lo ≤ ((2 * n + 33 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 33 : ℕ) : ℤ) < hi)
    (hmn : n < m)
    (hmid : P32 (2 * m + 33) = 25 * P32 (2 * n + 33)) : False := by
  induction ws generalizing lo with
  | nil =>
    simp only [checkChain, decide_eq_true_eq] at hc
    omega
  | cons w rest ih =>
    rcases w with ⟨pk, qk, pk1, qk1, det⟩
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hle : ((2 * n + 33 : ℕ) : ℤ) ≤ qk1
    · exact checkWindow_sound hc.1.2 hv_ge1786 (le_trans hc.1.1 hv_lo) hle hmn hmid
    · exact ih hc.2 (by omega)

/-! ## 3. Exact Square Completion, Modular Divisibility, and Level-1 Asymptotic Bound -/

private lemma P32Z_eq (x : ℤ) : P32Z x = Q32Z x ^ 2 + R32Z x := by
  dsimp only [P32Z, Q32Z, R32Z]
  ring

private lemma Q32Z_shift33 (y : ℤ) :
    Q32Z (33 + y) = y ^ 16 + 528 * y ^ 15 + 127952 * y ^ 14 + 18864384 * y ^ 13 + 1890919008 * y ^ 12 + 136400647680 * y ^ 11 + 7309485334272 * y ^ 10 + 296128927936512 * y ^ 9 + 9140506289426688 * y ^ 8 + 214951163849478144 * y ^ 7 + 3822620584349933568 * y ^ 6 + 50606812512912015360 * y ^ 5 + 485689856559033679872 * y ^ 4 + 3237378004244770062336 * y ^ 3 + 13951126521281412857856 * y ^ 2 + 34010175609638347603968 * y + 33865439724886932062208 := by
  dsimp only [Q32Z]
  ring

private lemma negR32Z_shift33 (y : ℤ) :
    -R32Z (33 + y) = 82747982211764142997504 * y ^ 14 + 38229567781835034064846848 * y ^ 13 + 8050919155601089360788717568 * y ^ 12 + 1023300021268277077848184848384 * y ^ 11 + 87598966258440111895368725168128 * y ^ 10 + 5335892635340071118860498715541504 * y ^ 9 + 238166214025401883189714219136188416 * y ^ 8 + 7900903234574512264045801957836718080 * y ^ 7 + 195411592999846534192466500358252789760 * y ^ 6 + 3578736005894342211146613740078528200704 * y ^ 5 + 47666388517617186981224381149837717929984 * y ^ 4 + 446635347337668059908402788427643844820992 * y ^ 3 + 2775438296224262734926478060024268712837120 * y ^ 2 + 10208594372524681101650880620715136084082688 * y + 16729668560627252205771959654826216221835264 := by
  dsimp only [R32Z]
  ring

private lemma Q32Z_pos {v : ℤ} (hv : 33 ≤ v) : 0 < Q32Z v := by
  set y := v - 33
  have hy0 : 0 ≤ y := by omega
  have hsh := Q32Z_shift33 y
  rw [show 33 + y = v by omega] at hsh
  rw [hsh]
  positivity

private lemma R32Z_lt_of_lt {v u : ℤ} (hv : 33 ≤ v) (hvu : v < u) : R32Z u < R32Z v := by
  set xlo := v - 33
  set xhi := u - 33
  have hx0 : 0 ≤ xlo := by omega
  have hlt : xlo < xhi := by omega
  have h1 := negR32Z_shift33 xlo
  have h2 := negR32Z_shift33 xhi
  rw [show 33 + xlo = v by omega] at h1
  rw [show 33 + xhi = u by omega] at h2
  have hneg : -R32Z v < -R32Z u := by
    rw [h1, h2]
    have hpow14 : xlo ^ 14 ≤ xhi ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 14
    have hm14 : (82747982211764142997504 : ℤ) * xlo ^ 14 ≤ (82747982211764142997504 : ℤ) * xhi ^ 14 := by linarith only [hpow14]
    have hpow13 : xlo ^ 13 ≤ xhi ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 13
    have hm13 : (38229567781835034064846848 : ℤ) * xlo ^ 13 ≤ (38229567781835034064846848 : ℤ) * xhi ^ 13 := by linarith only [hpow13]
    have hpow12 : xlo ^ 12 ≤ xhi ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 12
    have hm12 : (8050919155601089360788717568 : ℤ) * xlo ^ 12 ≤ (8050919155601089360788717568 : ℤ) * xhi ^ 12 := by linarith only [hpow12]
    have hpow11 : xlo ^ 11 ≤ xhi ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 11
    have hm11 : (1023300021268277077848184848384 : ℤ) * xlo ^ 11 ≤ (1023300021268277077848184848384 : ℤ) * xhi ^ 11 := by linarith only [hpow11]
    have hpow10 : xlo ^ 10 ≤ xhi ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 10
    have hm10 : (87598966258440111895368725168128 : ℤ) * xlo ^ 10 ≤ (87598966258440111895368725168128 : ℤ) * xhi ^ 10 := by linarith only [hpow10]
    have hpow9 : xlo ^ 9 ≤ xhi ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 9
    have hm9 : (5335892635340071118860498715541504 : ℤ) * xlo ^ 9 ≤ (5335892635340071118860498715541504 : ℤ) * xhi ^ 9 := by linarith only [hpow9]
    have hpow8 : xlo ^ 8 ≤ xhi ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 8
    have hm8 : (238166214025401883189714219136188416 : ℤ) * xlo ^ 8 ≤ (238166214025401883189714219136188416 : ℤ) * xhi ^ 8 := by linarith only [hpow8]
    have hpow7 : xlo ^ 7 ≤ xhi ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 7
    have hm7 : (7900903234574512264045801957836718080 : ℤ) * xlo ^ 7 ≤ (7900903234574512264045801957836718080 : ℤ) * xhi ^ 7 := by linarith only [hpow7]
    have hpow6 : xlo ^ 6 ≤ xhi ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 6
    have hm6 : (195411592999846534192466500358252789760 : ℤ) * xlo ^ 6 ≤ (195411592999846534192466500358252789760 : ℤ) * xhi ^ 6 := by linarith only [hpow6]
    have hpow5 : xlo ^ 5 ≤ xhi ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 5
    have hm5 : (3578736005894342211146613740078528200704 : ℤ) * xlo ^ 5 ≤ (3578736005894342211146613740078528200704 : ℤ) * xhi ^ 5 := by linarith only [hpow5]
    have hpow4 : xlo ^ 4 ≤ xhi ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 4
    have hm4 : (47666388517617186981224381149837717929984 : ℤ) * xlo ^ 4 ≤ (47666388517617186981224381149837717929984 : ℤ) * xhi ^ 4 := by linarith only [hpow4]
    have hpow3 : xlo ^ 3 ≤ xhi ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 3
    have hm3 : (446635347337668059908402788427643844820992 : ℤ) * xlo ^ 3 ≤ (446635347337668059908402788427643844820992 : ℤ) * xhi ^ 3 := by linarith only [hpow3]
    have hpow2 : xlo ^ 2 ≤ xhi ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 2
    have hm2 : (2775438296224262734926478060024268712837120 : ℤ) * xlo ^ 2 ≤ (2775438296224262734926478060024268712837120 : ℤ) * xhi ^ 2 := by linarith only [hpow2]
    have hlt1 : (10208594372524681101650880620715136084082688 : ℤ) * xlo < (10208594372524681101650880620715136084082688 : ℤ) * xhi := by linarith only [hlt]
    linarith only [hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]
  omega

private lemma negR32_s5_strictMono {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    negR32_s5 a < negR32_s5 b := by
  have hx0 : 0 ≤ a := ha
  dsimp only [negR32_s5]
  have hpow14 : a ^ 14 ≤ b ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hab) 14
  have hm14 : (82747982211764142997504 : ℤ) * a ^ 14 ≤ (82747982211764142997504 : ℤ) * b ^ 14 := by linarith only [hpow14]
  have hpow13 : a ^ 13 ≤ b ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hab) 13
  have hm13 : (191147838909175170324234240 : ℤ) * a ^ 13 ≤ (191147838909175170324234240 : ℤ) * b ^ 13 := by linarith only [hpow13]
  have hpow12 : a ^ 12 ≤ b ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hab) 12
  have hm12 : (201272978890027234019717939200 : ℤ) * a ^ 12 ≤ (201272978890027234019717939200 : ℤ) * b ^ 12 := by linarith only [hpow12]
  have hpow11 : a ^ 11 ≤ b ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hab) 11
  have hm11 : (127912502658534634731023106048000 : ℤ) * a ^ 11 ≤ (127912502658534634731023106048000 : ℤ) * b ^ 11 := by linarith only [hpow11]
  have hpow10 : a ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hab) 10
  have hm10 : (54749353911525069934605453230080000 : ℤ) * a ^ 10 ≤ (54749353911525069934605453230080000 : ℤ) * b ^ 10 := by linarith only [hpow10]
  have hpow9 : a ^ 9 ≤ b ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hab) 9
  have hm9 : (16674664485437722246439058486067200000 : ℤ) * a ^ 9 ≤ (16674664485437722246439058486067200000 : ℤ) * b ^ 9 := by linarith only [hpow9]
  have hpow8 : a ^ 8 ≤ b ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hab) 8
  have hm8 : (3721347094146904424839284674002944000000 : ℤ) * a ^ 8 ≤ (3721347094146904424839284674002944000000 : ℤ) * b ^ 8 := by linarith only [hpow8]
  have hpow7 : a ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hab) 7
  have hm7 : (617258065201133770628578277955993600000000 : ℤ) * a ^ 7 ≤ (617258065201133770628578277955993600000000 : ℤ) * b ^ 7 := by linarith only [hpow7]
  have hpow6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hab) 6
  have hm6 : (76332653515565052418932226702442496000000000 : ℤ) * a ^ 6 ≤ (76332653515565052418932226702442496000000000 : ℤ) * b ^ 6 := by linarith only [hpow6]
  have hpow5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hab) 5
  have hm5 : (6989718761512387131145729961090875392000000000 : ℤ) * a ^ 5 ≤ (6989718761512387131145729961090875392000000000 : ℤ) * b ^ 5 := by linarith only [hpow5]
  have hpow4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hab) 4
  have hm4 : (465492075367355341613519347166383964160000000000 : ℤ) * a ^ 4 ≤ (465492075367355341613519347166383964160000000000 : ℤ) * b ^ 4 := by linarith only [hpow4]
  have hpow3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hab) 3
  have hm3 : (21808366569222073237714979903693547110400000000000 : ℤ) * a ^ 3 ≤ (21808366569222073237714979903693547110400000000000 : ℤ) * b ^ 3 := by linarith only [hpow3]
  have hpow2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hab) 2
  have hm2 : (677597240289126644269159682623112478720000000000000 : ℤ) * a ^ 2 ≤ (677597240289126644269159682623112478720000000000000 : ℤ) * b ^ 2 := by linarith only [hpow2]
  have hlt1 : (12461663052398292360413672632708906352640000000000000 : ℤ) * a < (12461663052398292360413672632708906352640000000000000 : ℤ) * b := by linarith only [hab]
  linarith only [hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]

private lemma negR32_s5_eval (u : ℤ) : -5 ^ 14 * R32Z u = negR32_s5 (5 * u - 165) := by
  dsimp only [R32Z, negR32_s5]
  ring

private lemma Q32Z_pow30_odd (a : ℤ) : ∃ k : ℤ, Q32Z (2 * a + 1) = 1073741824 * (2 * k + 1) := by
  set c := a / 16
  have ha_cases : 2 * a + 1 = 32 * c + 1 ∨ 2 * a + 1 = 32 * c + 3 ∨ 2 * a + 1 = 32 * c + 5 ∨ 2 * a + 1 = 32 * c + 7 ∨ 2 * a + 1 = 32 * c + 9 ∨ 2 * a + 1 = 32 * c + 11 ∨ 2 * a + 1 = 32 * c + 13 ∨ 2 * a + 1 = 32 * c + 15 ∨ 2 * a + 1 = 32 * c + 17 ∨ 2 * a + 1 = 32 * c + 19 ∨ 2 * a + 1 = 32 * c + 21 ∨ 2 * a + 1 = 32 * c + 23 ∨ 2 * a + 1 = 32 * c + 25 ∨ 2 * a + 1 = 32 * c + 27 ∨ 2 * a + 1 = 32 * c + 29 ∨ 2 * a + 1 = 32 * c + 31 := by omega
  rcases ha_cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    refine ⟨562949953421312 * c ^ 16 + 281474976710656 * c ^ 15 - 1433763162619904 * c ^ 14 - 646512837132288 * c ^ 13 + 1416497394089984 * c ^ 12 + 564212673806336 * c ^ 11 - 692705344618496 * c ^ 10 - 236910463156224 * c ^ 9 + 177276681584640 * c ^ 8 + 49968049094656 * c ^ 7 - 23156983853056 * c ^ 6 - 5040650696704 * c ^ 5 + 1353047219232 * c ^ 4 + 202866143248 * c ^ 3 - 51966477506 * c ^ 2 - 3657460189 * c - 20751798164, ?_⟩
    dsimp only [Q32Z]; ring
  · rw [h]
    refine ⟨562949953421312 * c ^ 16 + 844424930131968 * c ^ 15 - 905997581287424 * c ^ 14 - 1708641069563904 * c ^ 13 + 428448757579776 * c ^ 12 + 1310394522009600 * c ^ 11 - 5585202315264 * c ^ 10 - 482235270561792 * c ^ 9 - 45364539162624 * c ^ 8 + 88823743709184 * c ^ 7 + 11336985022464 * c ^ 6 - 7804352747520 * c ^ 5 - 998975226336 * c ^ 4 + 265839921936 * c ^ 3 + 1434563358 * c ^ 2 - 6946132653 * c - 21119173772, ?_⟩
    dsimp only [Q32Z]; ring
  · rw [h]
    refine ⟨562949953421312 * c ^ 16 + 1407374883553280 * c ^ 15 + 149533581377536 * c ^ 14 - 2078076976496640 * c ^ 13 - 1172440172462080 * c ^ 12 + 1050549000601600 * c ^ 11 + 875314737577984 * c ^ 10 - 201278776934400 * c ^ 9 - 263818034675712 * c ^ 8 + 4900496015360 * c ^ 7 + 35917601755136 * c ^ 6 + 2221442621440 * c ^ 5 - 2119396553952 * c ^ 4 - 190756468720 * c ^ 3 + 13046813710 * c ^ 2 - 5122906325 * c - 21504497816, ?_⟩
    dsimp only [Q32Z]; ring
  · rw [h]
    refine ⟨562949953421312 * c ^ 16 + 1970324836974592 * c ^ 15 + 1732830325374976 * c ^ 14 - 1293025674264576 * c ^ 13 - 2635752710078464 * c ^ 12 - 416998374768640 * c ^ 11 + 1156780587483136 * c ^ 10 + 486581408366592 * c ^ 9 - 192197905219584 * c ^ 8 - 125473418706944 * c ^ 7 + 8268719181824 * c ^ 6 + 12333886423040 * c ^ 5 + 427342565664 * c ^ 4 - 470504239856 * c ^ 3 - 59108262482 * c ^ 2 - 7428302917 * c - 21848412032, ?_⟩
    dsimp only [Q32Z]; ring
  · rw [h]
    refine ⟨562949953421312 * c ^ 16 + 2533274790395904 * c ^ 15 + 3843892650704896 * c ^ 14 + 1108307720798208 * c ^ 13 - 2835863826333696 * c ^ 12 - 2590406445367296 * c ^ 11 + 132658520653824 * c ^ 10 + 968224275431424 * c ^ 9 + 246910390763520 * c ^ 8 - 123454421139456 * c ^ 7 - 54297900527616 * c ^ 6 + 3708127309824 * c ^ 5 + 3560847596832 * c ^ 4 + 84152511792 * c ^ 3 - 108064141626 * c ^ 2 - 18981813321 * c - 22640169794, ?_⟩
    dsimp only [Q32Z]; ring
  · rw [h]
    refine ⟨562949953421312 * c ^ 16 + 3096224743817216 * c ^ 15 + 6482720557367296 * c ^ 14 + 5587718092357632 * c ^ 13 - 271940149313536 * c ^ 12 - 3982912152141824 * c ^ 11 - 2235744823279616 * c ^ 10 + 362496682622976 * c ^ 9 + 691196750069760 * c ^ 8 + 125024496582656 * c ^ 7 - 62309689962496 * c ^ 6 - 21590830198784 * c ^ 5 + 861449209632 * c ^ 4 + 806140106288 * c ^ 3 - 14134301786 * c ^ 2 - 28096196249 * c - 24173867834, ?_⟩
    dsimp only [Q32Z]; ring
  · rw [h]
    refine ⟨562949953421312 * c ^ 16 + 3659174697238528 * c ^ 15 + 9649314045362176 * c ^ 14 + 12607000324079616 * c ^ 13 + 6932060035874816 * c ^ 12 - 1841424278487040 * c ^ 11 - 4545795130916864 * c ^ 10 - 1830866745556992 * c ^ 9 + 347695181070336 * c ^ 8 + 436496810573824 * c ^ 7 + 66528730517504 * c ^ 6 - 25200070604800 * c ^ 5 - 7719330810336 * c ^ 4 - 21788555984 * c ^ 3 + 93913097398 * c ^ 2 - 21505401073 * c - 25798810862, ?_⟩
    dsimp only [Q32Z]; ring
  · rw [h]
    refine ⟨562949953421312 * c ^ 16 + 4222124650659840 * c ^ 15 + 13343673114689536 * c ^ 14 + 22627949299630080 * c ^ 13 + 21027386787102720 * c ^ 12 + 8134882806988800 * c ^ 11 - 2986196405846016 * c ^ 10 - 4538198340403200 * c ^ 9 - 1485762706931712 * c ^ 8 + 217083127726080 * c ^ 7 + 243069937422336 * c ^ 6 + 35669530552320 * c ^ 5 - 7873201961952 * c ^ 4 - 2370712286160 * c ^ 3 - 128362558890 * c ^ 2 - 18913968225 * c - 26917548566, ?_⟩
    dsimp only [Q32Z]; ring
  · rw [h]
    refine ⟨562949953421312 * c ^ 16 + 4785074604081152 * c ^ 15 + 17565797765349376 * c ^ 14 + 36112359902674944 * c ^ 13 + 44640498505220096 * c ^ 12 + 32075975407697920 * c ^ 11 + 9823809842446336 * c ^ 10 - 3253809979588608 * c ^ 9 - 4046631118700544 * c ^ 8 - 1192132558127104 * c ^ 7 + 77797762371584 * c ^ 6 + 115165595023360 * c ^ 5 + 17213868485664 * c ^ 4 - 1745890937776 * c ^ 3 - 613445280122 * c ^ 2 - 66281072387 * c - 29251110767, ?_⟩
    dsimp only [Q32Z]; ring
  · rw [h]
    refine ⟨562949953421312 * c ^ 16 + 5348024557502464 * c ^ 15 + 22315687997341696 * c ^ 14 + 53522027016880128 * c ^ 13 + 80773061934055424 * c ^ 12 + 78222366756306944 * c ^ 11 + 46188712211513344 * c ^ 10 + 12604053204762624 * c ^ 9 - 2473176357273600 * c ^ 8 - 3186049946157056 * c ^ 7 - 904775508914176 * c ^ 6 - 11645943801856 * c ^ 5 + 43029578022432 * c ^ 4 + 6572808618832 * c ^ 3 - 269310789146 * c ^ 2 - 138002404531 * c - 35844480599, ?_⟩
    dsimp only [Q32Z]; ring
  · rw [h]
    refine ⟨562949953421312 * c ^ 16 + 5910974510923776 * c ^ 15 + 27593343810666496 * c ^ 14 + 75318745525911552 * c ^ 13 + 132801952160415744 * c ^ 12 + 157206523271970816 * c ^ 11 + 124884463820734464 * c ^ 10 + 63244134751666176 * c ^ 9 + 16566663730298880 * c ^ 8 - 836350838636544 * c ^ 7 - 2123418588327936 * c ^ 6 - 608363331416064 * c ^ 5 - 41291422111968 * c ^ 4 + 10710850037328 * c ^ 3 + 1670384280534 * c ^ 2 - 60054818859 * c - 43337607179, ?_⟩
    dsimp only [Q32Z]; ring
  · rw [h]
    refine ⟨562949953421312 * c ^ 16 + 6473924464345088 * c ^ 15 + 33398765205323776 * c ^ 14 + 101964310313435136 * c ^ 13 + 204479252614086656 * c ^ 12 + 282334270817566720 * c ^ 11 + 272899683527950336 * c ^ 10 + 183080881181687808 * c ^ 9 + 81527212525879296 * c ^ 8 + 20899381896740864 * c ^ 7 + 1096908660690944 * c ^ 6 - 1090403970682880 * c ^ 5 - 335903313306336 * c ^ 4 - 32927394633904 * c ^ 3 + 760450139638 * c ^ 2 + 175669737157 * c - 39286159427, ?_⟩
    dsimp only [Q32Z]; ring
  · rw [h]
    refine ⟨562949953421312 * c ^ 16 + 7036874417766400 * c ^ 15 + 39731952181313536 * c ^ 14 + 133920516263116800 * c ^ 13 + 299932255067832320 * c ^ 12 + 469866200956928000 * c ^ 11 + 527370323947945984 * c ^ 10 + 426461865443328000 * c ^ 9 + 245529920684556288 * c ^ 8 + 96990822198476800 * c ^ 7 + 23922813482356736 * c ^ 6 + 2575956170547200 * c ^ 5 - 320931354377952 * c ^ 4 - 137575460243600 * c ^ 3 - 15114957329090 * c ^ 2 - 508511215375 * c - 39375426941, ?_⟩
    dsimp only [Q32Z]; ring
  · rw [h]
    refine ⟨562949953421312 * c ^ 16 + 7599824371187712 * c ^ 15 + 46592904738635776 * c ^ 14 + 171649158258622464 * c ^ 13 + 423663459637395456 * c ^ 12 + 739299077212078080 * c ^ 11 + 937707806272782336 * c ^ 10 + 874664836246536192 * c ^ 9 + 599481322175594496 * c ^ 8 + 297784007347470336 * c ^ 7 + 103871235038367744 * c ^ 6 + 23820668608020480 * c ^ 5 + 3035275177253664 * c ^ 4 + 66927006344304 * c ^ 3 - 34252395614562 * c ^ 2 - 3941325155007 * c - 164377229477, ?_⟩
    dsimp only [Q32Z]; ring
  · rw [h]
    refine ⟨562949953421312 * c ^ 16 + 8162774324609024 * c ^ 15 + 53981622877290496 * c ^ 14 + 215612031183618048 * c ^ 13 + 580550574781497344 * c ^ 12 + 1113647241320464384 * c ^ 11 + 1567920621893976064 * c ^ 10 + 1644285310034509824 * c ^ 9 + 1289512252717793280 * c ^ 8 + 752057147279212544 * c ^ 7 + 321012407211659264 * c ^ 6 + 97324663543281664 * c ^ 5 + 19868094602176032 * c ^ 4 + 2459302262037872 * c ^ 3 + 138457853109934 * c ^ 2 - 1918620981191 * c - 451683345329, ?_⟩
    dsimp only [Q32Z]; ring
  · rw [h]
    refine ⟨562949953421312 * c ^ 16 + 8725724278030336 * c ^ 15 + 61898106597277696 * c ^ 14 + 266270929921769472 * c ^ 13 + 775846517301837824 * c ^ 12 + 1619724019492192256 * c ^ 11 + 2499129400826527744 * c ^ 10 + 2897135622344933376 * c ^ 9 + 2539554518679552000 * c ^ 8 + 1680044980900397056 * c ^ 7 + 830346726865178624 * c ^ 6 + 300597127526291456 * c ^ 5 + 77113636025574432 * c ^ 4 + 13275001414496368 * c ^ 3 + 1393769991189454 * c ^ 2 + 73229023885481 * c + 987909638551, ?_⟩
    dsimp only [Q32Z]; ring

private lemma Q32Z_3_dvd (x : ℤ) : (3 : ℤ) ∣ Q32Z x := by
  set q := x / 3
  set r := x % 3
  have hx_eq : x = 3 * q + r := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with h | h | h
  · refine ⟨14348907 * q ^ 16 - 4349313144 * q ^ 14 + 511044294420 * q ^ 12 - 29699848603656 * q ^ 10 + 902628658152738 * q ^ 8 - 13986118347311304 * q ^ 6 + 97356763851978708 * q ^ 4 - 389293759755050040 * q ^ 2 - 14812643765790742773, ?_⟩
    rw [hx_eq, h]; dsimp only [Q32Z]; ring
  · refine ⟨14348907 * q ^ 16 + 76527504 * q ^ 15 - 4157994384 * q ^ 14 - 19999187712 * q ^ 13 + 467390313504 * q ^ 12 + 1985799919104 * q ^ 11 - 26005781742336 * q ^ 10 - 94871188279296 * q ^ 9 + 757234575440640 * q ^ 8 + 2276669236875264 * q ^ 7 - 11254294152585216 * q ^ 6 - 26130733211713536 * q ^ 5 + 74818099034652672 * q ^ 4 + 119655320075108352 * q ^ 3 - 326944806703988736 * q ^ 2 - 245447998409015296 * q - 14854715740904226816, ?_⟩
    rw [hx_eq, h]; dsimp only [Q32Z]; ring
  · refine ⟨14348907 * q ^ 16 + 153055008 * q ^ 15 - 3584038104 * q ^ 14 - 38212733664 * q ^ 13 + 340297261236 * q ^ 12 + 3627526511520 * q ^ 11 - 15559110901224 * q ^ 10 - 165823509928032 * q ^ 9 + 357461023476546 * q ^ 8 + 3810455557010784 * q ^ 7 - 3944451926883816 * q ^ 6 - 41929655649950880 * q ^ 5 + 16059008505637044 * q ^ 4 + 183188072424777696 * q ^ 3 - 168948832144659672 * q ^ 2 - 414308337376290848 * q - 14967625403066016149, ?_⟩
    rw [hx_eq, h]; dsimp only [Q32Z]; ring

private lemma Q32Z_diff_6442450944_dvd (a b : ℤ) :
    (6442450944 : ℤ) ∣ 5 * Q32Z (2 * b + 1) - Q32Z (2 * a + 1) := by
  obtain ⟨ka, hka⟩ := Q32Z_pow30_odd a
  obtain ⟨kb, hkb⟩ := Q32Z_pow30_odd b
  obtain ⟨q3a, hq3a⟩ := Q32Z_3_dvd (2 * a + 1)
  obtain ⟨q3b, hq3b⟩ := Q32Z_3_dvd (2 * b + 1)
  set Z := 5 * Q32Z (2 * b + 1) - Q32Z (2 * a + 1)
  have h2_31 : Z = 2147483648 * (5 * kb - ka + 2) := by linarith only [hka, hkb]
  have h3 : Z = 3 * (5 * q3b - q3a) := by linarith only [hq3a, hq3b]
  refine ⟨2 * (5 * q3b - q3a) - 1431655765 * (5 * kb - ka + 2), ?_⟩
  calc Z = (2 * 2147483648 - 1431655765 * 3) * Z := by ring
    _ = 2 * 2147483648 * Z - 1431655765 * 3 * Z := by ring
    _ = 2 * 2147483648 * (3 * (5 * q3b - q3a)) - 1431655765 * 3 * (2147483648 * (5 * kb - ka + 2)) := by
        rw [← h3, ← h2_31]
    _ = 6442450944 * (2 * (5 * q3b - q3a) - 1431655765 * (5 * kb - ka + 2)) := by ring

private lemma P32Z_prod_scaled5 (u : ℤ) :
    5 ^ 32 * P32Z u =
      ∏ j ∈ Finset.Icc (1 : ℕ) 16, ((5 * u) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
  have hIcc : Finset.Icc (1 : ℕ) 16 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  dsimp only [P32Z]
  ring

private lemma P32Z_hom65_gt {v : ℤ} (hv : 5552121 ≤ v) :
    25 * 5 ^ 32 * P32Z v <
      ∏ j ∈ Finset.Icc (1 : ℕ) 16, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
  set y := v - 5552121
  have hy0 : 0 ≤ y := by omega
  have hprod : (∏ j ∈ Finset.Icc (1 : ℕ) 16, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 5 ^ 32 * P32Z v = 7376584500811726812126311 * y ^ 32 + 1310582070887401775355825470580192 * y ^ 31 + 112785908688933217829380127298639827705696 * y ^ 30 + 6262010121356090085979041449710006032902874524160 * y ^ 29 + 252063924753023414798940695833634106087015549090065207360 * y ^ 28 + 7837140695789115587899063957307423949203823620587549269393985536 * y ^ 27 + 195807390466469932923221831013254131536963091439670745782368465124644352 * y ^ 26 + 4037972062660815394742641198845648455732548716899023524858102286003736238022656 * y ^ 25 + 70060342145234030450803224878612990073260486974096802468805432439373066552236728076800 * y ^ 24 + 1037289325042652116650793611500226517135543549963544615815925767367853127879701410803311820800 * y ^ 23 + 13246058442655293424792165574378125675327229076951454343182464560995026224717272515294359651690864640 * y ^ 22 + 147087438493035663922267571222993695024957603792322932698690186949591423246829251141670800806307146716282880 * y ^ 21 + 1429132698159675037526230475640255368952892744241462463004510103533822355586471093821728500974212342216916326563840 * y ^ 20 + 12207257946486487809630548684521182990047048358528655541040765389162925494118580289271232879489393007708575265733319065600 * y ^ 19 + 91981949338641512676478852252593149326999644286885154487442469183080413385432759634348305537419790863316969236756033509120409600 * y ^ 18 + 612833895050756905103977972103248216220808142485635121171915823857806256211443918298476429896009265917180986703288230021402889205841920 * y ^ 17 + 3615185934349076022793184982059110064691699975754759823665354770202938979058038700405805206031709011347908926670485314931077782091503997091840 * y ^ 16 + 18891246818755111664910882485311211268090490548289669470067055207849222964402531068826511026287984243349504247694642808604979723748623584965395742720 * y ^ 15 + 87405406815139112031324916888529772908503468104312973696813618863244207875766139709193405670068818447392324324673151069432833191242148186335475481581977600 * y ^ 14 + 357578711876685537436864882171525820128625436147945443475561314553842356074918481098976820246281112576221564608867381593119640711333075845030172990957269588377600 * y ^ 13 + 1290458178980406932898139315661161665825951384589272159321069455129894481999218163934165423812832903962765634638952407375938168624776023561466985398898243643777525514240 * y ^ 12 + 4094159974345485287676027736332504532848248099532070989850481656721573005672362373546778161507987058862492915043282735325096507548650308998238072386445077099057009427076218880 * y ^ 11 + 11365635785404422599223697995148757769890996904992059199891613752709856786332736072863825343555229432282725451492162061257887918951591207776856452072754192849512655101230266642186240 * y ^ 10 + 27436254400940569332558306133760723229345096124043558789902065050174605534656546914020033831121154297999447828135371084464480435866034262808086634708345390536425644418175163972232330444800 * y ^ 9 + 57123526582487433934572729431951307201726397167863329494723852701145791233900830654848363911178747040761246046057485080545206569860086056773260329130857067389957684964981171094134904997725772800 * y ^ 8 + 101490154089877107743849353165397446203182793203196298780318448192913044452347721985233580992926215462826016321906224016617032626635017289458825481467337700415413838002050059354483557695226080341385216 * y ^ 7 + 151707665795611934064850700895667255934695175512070647317764956156568639841660187450864117288927321913742109760248884714455902470415473948246884532664473450164272897045450677116312924814494861972293221553152 * y ^ 6 + 187177626026568943121758816816599591445273323487823248357742787198631550218587071464339128246170590251592866523458775752271500011465224807406627451962584744394085246134242486575324964938191117076838205780426520576 * y ^ 5 + 185577290747419309870192749518965515595491164849430653448681676391140979401057697539953126542578653993834022103923951099458094437238090343945434828605769201569686567114388468047558091838366103355623784713585325843980160 * y ^ 4 + 142116906631027795553286246662471119638144194724043136507085567486739462796858910951481545569384981418342803566113876738504932634408003912880402800399104282120675811563634913292698587924527709787400694788873769324507706191360 * y ^ 3 + 78905026175569513393979354185395085830393505413447695176668006372883300373260447143497781570776680182610831932701084984119482574151506432696386392824039808376595960629482010122838015306182954563386104531103401065885557665495441856 * y ^ 2 + 28263887279470026684281302771419756259966852708447613442631147940641436894523246954365183097401672157371301135074595479517511551236131620247836366493614791600628394447576681416980325903978747620701098847677401841354513701648871737707392 * y + 4903891315775461409008356769814879591286073543604008236034531628874343516647014736198767667656187170594998773971911362691830912620081438959698364981011984854361475985739495707754659866850546815284690909715436937641069325203640133481294220801 := by
    have hIcc : Finset.Icc (1 : ℕ) 16 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16} := by decide
    rw [hIcc]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have hv_eq : v = 5552121 + y := by omega
    rw [hv_eq]
    dsimp only [P32Z]
    ring
  have hpos : 0 < (∏ j ∈ Finset.Icc (1 : ℕ) 16, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 5 ^ 32 * P32Z v := by
    rw [hprod]
    positivity
  omega

private lemma negR32_s5_upper65 {v : ℤ} (hv : 5552121 ≤ v) :
    negR32_s5 (6 * v - 165) < 25 * 5 ^ 14 * (-R32Z v) := by
  set y := v - 5552121
  have hy0 : 0 ≤ y := by omega
  have hdiff : 25 * 5 ^ 14 * (-R32Z v) - negR32_s5 (6 * v - 165) =
      6141863602512538316494787225583616 * y ^ 14 + 477405178413037234504414963639723443093504 * y ^ 13 + 17228973557727850769591894151105426332712850948096 * y ^ 12 + 382629383592570950587616498517373352123103288052955480064 * y ^ 11 + 5842112748603851893919813877665918256283456067429356688581328896 * y ^ 10 + 64872233751561554468051598405349152917928659699709239841928675099410432 * y ^ 9 + 540267736991132173572275718321195307964866135855824514524768946535597403537408 * y ^ 8 + 3428150683606432941962348098278716926898918241074814146500324853629118454843825979392 * y ^ 7 + 16654318976314488946636089902614046114474662475590008528313988679613310143054057708430819328 * y ^ 6 + 61644529418976529236236623271173551578771193123927159935937845686071616361795650500525887682772992 * y ^ 5 + 171128943159798289628406920121040847139476291049613555973488056632057231010161558929830573556371151650816 * y ^ 4 + 345501308733541283329152837327872563629564885315648477640033881285601849993770399558548370456309713553435131904 * y ^ 3 + 479566267932256205984900278540378530749780738260071005457807939920867437161689882448434774399722448042360649648439296 * y ^ 2 + 409632299546326361325446053038437745304115338956005734995761735162722991121132545940127631798544797275501631547206233227264 * y + 162452006611735243710032659630761796336829543269314790106813324105180063274564906700639333924137273807682431956982803427382788096 := by
    have hv_eq : v = 5552121 + y := by omega
    rw [hv_eq]
    dsimp only [R32Z, negR32_s5]
    ring
  have hpos : 0 < 25 * 5 ^ 14 * (-R32Z v) - negR32_s5 (6 * v - 165) := by
    rw [hdiff]
    positivity
  omega

private lemma thresh_32_pos {v : ℤ} (hv : 5552121 ≤ v) :
    0 < 6442450944 * (10 * Q32Z v - 6442450944) + 24 * R32Z v := by
  set y := v - 5552121
  have hy0 : 0 ≤ y := by omega
  have heq : 6442450944 * (10 * Q32Z v - 6442450944) + 24 * R32Z v =
      64424509440 * y ^ 16 + 5723082748424355840 * y ^ 15 + 236328407768726282786832384 * y ^ 14 + 6020333334397992324013098528669696 * y ^ 13 + 105847795965438541284035226453944750309376 * y ^ 12 + 1360942664358605304038675376903301001090433024000 * y ^ 11 + 13223207598120386062369300338952779211549108109460897792 * y ^ 10 + 98888005047397972202080854437102006461370808591982403537338368 * y ^ 9 + 573994487788261963757547013311185040109328457200349450646814856314880 * y ^ 8 + 2586459122321916774820330085725699967079720900916184404497667417997108576256 * y ^ 7 + 8975209856585794161248344482733484717262218890146427177801153602428163676579037184 * y ^ 6 + 23556690135948824774078398011384148827129407107538637788422601488823298577389888504594432 * y ^ 5 + 45273333183387934104177248785466887110572418441109109007738001654646079359468244657791934922752 * y ^ 4 + 60155280920114219498417411311412246318828659835196825058858062035929056798634623203351689710111031296 * y ^ 3 + 49416844050235633923169822087110965294795987792003074643341360101867855147162676917020270930011049372418048 * y ^ 2 + 18922003861573681406401038200286443577373222077284175671744938568068432842852913159817937173979551962211492560896 * y + 37595294819960387728512503703669586334483990642060148968145310848389566280487131706625905607351909671253907079168 := by
    have hv_eq : v = 5552121 + y := by omega
    rw [hv_eq]
    dsimp only [Q32Z, R32Z]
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

private lemma asymp32_excl {m n : ℕ} (hmn : n < m) (hv_ge : (5552121 : ℤ) ≤ ((2 * n + 33 : ℕ) : ℤ))
    (hmid : P32 (2 * m + 33) = 25 * P32 (2 * n + 33)) : False := by
  set u : ℤ := ((2 * m + 33 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 33 : ℕ) : ℤ)
  have hv33 : 33 ≤ v := by omega
  have hvu : v < u := by omega
  have hPeq : P32Z u = 25 * P32Z v := by
    have hzm : (P32 (2 * m + 33) : ℤ) = P32Z u := P32_cast (by omega)
    have hzn : (P32 (2 * n + 33) : ℤ) = P32Z v := P32_cast (by omega)
    have hmidz : (P32 (2 * m + 33) : ℤ) = 25 * (P32 (2 * n + 33) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  have hu65 : 5 * u < 6 * v := by
    by_contra hge
    have h65 : 6 * v ≤ 5 * u := by omega
    have hprod_le : (∏ j ∈ Finset.Icc (1 : ℕ) 16, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) ≤
        ∏ j ∈ Finset.Icc (1 : ℕ) 16, ((5 * u) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
      refine finset_prod_le_prod_int ?_ ?_
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have h2j : 2 * (j : ℤ) - 1 ≤ 31 := by omega
        have h1 : 0 ≤ 2 * (j : ℤ) - 1 := by omega
        have hsq : (2 * (j : ℤ) - 1) ^ 2 ≤ 961 := by nlinarith
        nlinarith
      · intro j _
        have hsq : (6 * v) ^ 2 ≤ (5 * u) ^ 2 := by nlinarith
        omega
    have hgt := P32Z_hom65_gt hv_ge
    rw [← P32Z_prod_scaled5 u] at hprod_le
    linarith only [hPeq, hgt, hprod_le]
  have hR_bound : 25 * R32Z v < R32Z u := by
    have hs5_lt : negR32_s5 (5 * u - 165) < negR32_s5 (6 * v - 165) :=
      negR32_s5_strictMono (by omega) (by omega)
    have hup65 := negR32_s5_upper65 hv_ge
    rw [← negR32_s5_eval u] at hs5_lt
    linarith only [hs5_lt, hup65]
  have hQu_lt_5Qv : Q32Z u < 5 * Q32Z v := by
    have hsq_eq : Q32Z u ^ 2 + R32Z u = 25 * Q32Z v ^ 2 + 25 * R32Z v := by
      linarith only [P32Z_eq u, P32Z_eq v, hPeq]
    have hsq_lt : Q32Z u ^ 2 < (5 * Q32Z v) ^ 2 := by linarith only [hsq_eq, hR_bound]
    have hQv_pos := Q32Z_pos hv33
    nlinarith only [hsq_lt, hQv_pos]
  obtain ⟨d, hd⟩ := Q32Z_diff_6442450944_dvd ((m : ℤ) + 16) ((n : ℤ) + 16)
  have hu_eq : 2 * ((m : ℤ) + 16) + 1 = u := by dsimp [u]; ring
  have hv_eq : 2 * ((n : ℤ) + 16) + 1 = v := by dsimp [v]; ring
  rw [hu_eq, hv_eq] at hd
  have hd_pos : 1 ≤ d := by nlinarith only [hd, hQu_lt_5Qv]
  have hQu_le : Q32Z u ≤ 5 * Q32Z v - 6442450944 := by nlinarith only [hd, hd_pos]
  have hQu_nonneg : 0 ≤ Q32Z u := le_of_lt (Q32Z_pos (by omega))
  have hsq_le : Q32Z u ^ 2 ≤ (5 * Q32Z v - 6442450944) ^ 2 := by nlinarith only [hQu_le, hQu_nonneg]
  have hRu_lt : R32Z u < R32Z v := R32Z_lt_of_lt hv33 hvu
  have hsq_eq : Q32Z u ^ 2 + R32Z u = 25 * Q32Z v ^ 2 + 25 * R32Z v := by
    linarith only [P32Z_eq u, P32Z_eq v, hPeq]
  have hneg_t : 6442450944 * (10 * Q32Z v - 6442450944) + 24 * R32Z v < 0 := by
    linarith only [hsq_le, hRu_lt, hsq_eq]
  exact absurd (thresh_32_pos hv_ge) (not_lt.mpr (le_of_lt hneg_t))

/-! ## 4. Main Theorems -/

/-- No integers `m ≥ n + 32` satisfy `∏_{i=1}^{32} (m + i) = 25 * ∏_{i=1}^{32} (n + i)`. -/
theorem no_sol_twenty_five_thirty_two_Icc :
    ¬ ∃ (m n : ℕ), m ≥ n + 32 ∧
      (∏ i ∈ Finset.Icc 1 32, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 32, (n + i)) := by
  rintro ⟨m, n, hmn, heq⟩
  have hmid : P32 (2 * m + 33) = 25 * P32 (2 * n + 33) := by
    have hm := prod32_midpoint m
    have hn := prod32_midpoint n
    have hmul : 2 ^ 32 * (∏ i ∈ Finset.Icc 1 32, (m + i)) =
        25 * (2 ^ 32 * (∏ i ∈ Finset.Icc 1 32, (n + i))) := by
      calc 2 ^ 32 * (∏ i ∈ Finset.Icc 1 32, (m + i))
          = 2 ^ 32 * (25 * (∏ i ∈ Finset.Icc 1 32, (n + i))) := by rw [heq]
        _ = 25 * (2 ^ 32 * (∏ i ∈ Finset.Icc 1 32, (n + i))) := by ring
    linarith only [hm, hn, hmul]
  by_cases hn_base : n < 877
  · exact base32_excl n hn_base m hmid
  · by_cases hv_cut : ((2 * n + 33 : ℕ) : ℤ) < 5552121
    · exact checkChain_sound cf_chain32_ok (by omega) (by omega) hv_cut (by omega) hmid
    · exact asymp32_excl (by omega) (by omega) hmid

/-- Official `Finset.range 32` formulation matching Erdős #686 (`N = 25`, `k = 32`). -/
theorem no_sol_twenty_five_thirty_two :
    ¬ ∃ (m n : ℕ), m ≥ n + 32 ∧
      (∏ i ∈ Finset.range 32, (m + i + 1)) = 25 * (∏ i ∈ Finset.range 32, (n + i + 1)) := by
  rintro ⟨m, n, hmn, heq⟩
  rw [prod32_range_eq_Icc m, prod32_range_eq_Icc n] at heq
  exact no_sol_twenty_five_thirty_two_Icc ⟨m, n, hmn, heq⟩

private lemma prod32_pos (n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 32, (n + i) := by
  apply Nat.pos_of_ne_zero
  intro h0
  obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.mp h0
  rw [Finset.mem_Icc] at hi
  omega

/-- Full unrestricted length-32 exclusion (`m, n : ℕ`, no disjointness assumption needed). -/
theorem length_thirty_two (m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 32, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 32, (n + i)) := by
  intro heq
  by_cases hmn : m ≥ n + 32
  · exact no_sol_twenty_five_thirty_two_Icc ⟨m, n, hmn, heq⟩
  · by_cases hn_base : n < 877
    · have hmid : P32 (2 * m + 33) = 25 * P32 (2 * n + 33) := by
        have hm := prod32_midpoint m
        have hn := prod32_midpoint n
        have hmul : 2 ^ 32 * (∏ i ∈ Finset.Icc 1 32, (m + i)) =
            25 * (2 ^ 32 * (∏ i ∈ Finset.Icc 1 32, (n + i))) := by
          calc 2 ^ 32 * (∏ i ∈ Finset.Icc 1 32, (m + i))
              = 2 ^ 32 * (25 * (∏ i ∈ Finset.Icc 1 32, (n + i))) := by rw [heq]
            _ = 25 * (2 ^ 32 * (∏ i ∈ Finset.Icc 1 32, (n + i))) := by ring
        linarith only [hm, hn, hmul]
      exact base32_excl n hn_base m hmid
    · have h_pt : ∀ i ∈ Finset.Icc 1 32, 10 * (m + i) ≤ 11 * (n + i) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        omega
      have hprod : ∏ i ∈ Finset.Icc 1 32, (10 * (m + i)) ≤
          ∏ i ∈ Finset.Icc 1 32, (11 * (n + i)) := finset_prod_le_prod_nat h_pt
      have hcard : (Finset.Icc 1 32).card = 32 := by simp [Nat.card_Icc]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard,
          Finset.prod_mul_distrib, Finset.prod_const, hcard, heq] at hprod
      have hP : 0 < ∏ i ∈ Finset.Icc 1 32, (n + i) := prod32_pos n
      have hpow : 11 ^ 32 < 10 ^ 32 * 25 := by norm_num
      nlinarith

/-- Direct interface to the `k = 32` case of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem no_ratio_twenty_five_thirty_two (m n : ℕ) :
    (25 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 32, (m + i)) / (∏ i ∈ Finset.Icc 1 32, (n + i)) := by
  intro h
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 32, (n + i) := prod32_pos n
  have hd : ((∏ i ∈ Finset.Icc 1 32, (n + i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hz := (eq_div_iff hd).mp h
  have hn : 25 * (∏ i ∈ Finset.Icc 1 32, (n + i)) = ∏ i ∈ Finset.Icc 1 32, (m + i) := by
    exact_mod_cast hz
  exact length_thirty_two m n hn.symm

/-- Bridge theorem discharging the `k = 32` branch of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem erdos_686_variants_twenty_five_k32_bridge :
    ¬ ∃ (n : ℕ), ∃ m ≥ n + 32,
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 32, (m + i)) / (∏ i ∈ Finset.Icc 1 32, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  exact no_ratio_twenty_five_thirty_two m n h

end Contribution.Erdos686ThirtyTwoTwentyFive
