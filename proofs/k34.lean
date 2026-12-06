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
# Unconditional Exclusion of k = 34 for Erdős Problem #686 (N = 25)

Proves via exact scaled polynomial square-completion (`1073741824 * P_34(x) = Q_34(x)^2 + R_34(x)`,
`S = 32768`), modular congruence (`510 ∣ 5 * Q_34(2*b + 1) - Q_34(2*a + 1)` from oddness
and `3 ∣ Q_34(x)`, `5 ∣ Q_34(x)`, `17 ∣ Q_34(x)`), Level-1 Taylor-shift positivity above
`v_0 = 633469532714284427047962197`, an exact 17th-power sandwich (`(x^2 - 386)^17 < P_34(x) < (x^2 - 385)^17`)
feeding a 43-window continued-fraction lattice elimination across `715 ≤ v < 633469532714284427047962197`
(`decide +kernel`), and finite bracket verification over `0 ≤ n < 340` (`decide +kernel`),
that no integers `m, n : ℕ` satisfy `∏ i ∈ Finset.Icc 1 34, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 34, (n + i)`
(nor `Finset.range 34`, nor rational quotient `25`).
-/

namespace Contribution.Erdos686ThirtyFourTwentyFive

def P34 (x : ℕ) : ℕ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) * (x2 - 529) *
    (x2 - 625) * (x2 - 729) * (x2 - 841) * (x2 - 961) * (x2 - 1089)

def P34Z (x : ℤ) : ℤ :=
  let x2 := x * x
  (x2 - 1) * (x2 - 9) * (x2 - 25) * (x2 - 49) * (x2 - 81) * (x2 - 121) *
    (x2 - 169) * (x2 - 225) * (x2 - 289) * (x2 - 361) * (x2 - 441) * (x2 - 529) *
    (x2 - 625) * (x2 - 729) * (x2 - 841) * (x2 - 961) * (x2 - 1089)

def Q34Z (x : ℤ) : ℤ :=
  32768 * x ^ 17 - 107233280 * x ^ 15 + 138347016192 * x ^ 13 - 90309675878400 * x ^ 11 + 31848227666492160 * x ^ 9 - 6011911697344560000 * x ^ 7 + 560674005275951418720 * x ^ 5 - 24591131788638194749200 * x ^ 3 - 2499702665908840744763565 * x

def R34Z (x : ℤ) : ℤ :=
  -188162318421570695167361039564800 * x ^ 16 + 418277219326432035609386045121683456 * x ^ 14 - 355112951803087021691963050989007851520 * x ^ 12 + 145416610719040056025863733589878259378688 * x ^ 10 - 30030139305654728954541450450697253054119680 * x ^ 8 + 2941934212708913345403325077351367100877157056 * x ^ 6 - 133087748486446581630323940907556685285382020000 * x ^ 4 - 6196023546417819924059149028354564884327242069225 * x ^ 2 - 43059818511676890588734928728241890918400000000

def negR34_s5 (t : ℤ) : ℤ :=
  188162318421570695167361039564800 * t ^ 16 + 526854491580397946468610910781440000 * t ^ 15 + 681039589716111503849817169272597913600 * t ^ 14 + 539102678478995086689967424730152888320000 * t ^ 13 + 292265514909676006452990103040911440371200000 * t ^ 12 + 114964580582184712128360050339231822129920000000 * t ^ 11 + 33908847650171882905399586802844511539685208000000 * t ^ 10 + 7641613102927607524780872977809569259449114000000000 * t ^ 9 + 1328135323017676604984629735721872052756476540500000000 * t ^ 8 + 178374783523328583017547775300220326510440366700000000000 * t ^ 7 + 18422080330995269464656679575055869102332071631513125000000 * t ^ 6 + 1445106683477184052170547556899142922187549232963781250000000 * t ^ 5 + 84238835289688942429894607330722360519487761249295898437500000 * t ^ 4 + 3519498880530313921179629814931353550200495255755957031250000000 * t ^ 3 + 99138272251466163907198112501651883935386490561655695953369140625 * t ^ 2 + 1677519865144563252550233152488970643891116612557105888366699218750 * t + 12813212420775419911547853236118117050234546231144149875640869140625

def D2 : ℤ := 100000000000000000000000000000000000000000000000000000000000000
def M2_lo : ℤ := 120845856800746464979819054336037930824338580791549345180450676
def M2_hi : ℤ := 120845856800746464979819054336037930824338580791549345180450677
def D1 : ℤ := 100000000000000000000000000000000000000000000000000000000000000
def A_lo : ℤ := 109929912581037953347842224248094167824315397712390325734272478
def A_hi : ℤ := 109929912581037953347842224248094167824315397712390325734272479

private lemma mul_lt_mul_nat {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hd : 0 < d) :
    a * c < b * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt hcd))
    (Nat.mul_lt_mul_of_pos_right hab hd)

private lemma P34_strictMono {a b : ℕ} (ha : 33 ≤ a) (hab : a < b) : P34 a < P34 b := by
  have hb : 33 ≤ b := by omega
  have hab2 : a * a < b * b := mul_lt_mul_nat hab hab (by omega)
  have ha2 : 1089 ≤ a * a := Nat.mul_le_mul ha ha
  dsimp only [P34]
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
  exact mul_lt_mul_nat p15 (by omega : a * a - 1089 < b * b - 1089) (by omega)

private lemma P34_mono {a b : ℕ} (ha : 33 ≤ a) (hab : a ≤ b) : P34 a ≤ P34 b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (P34_strictMono ha hlt)

private lemma P34_cast {x : ℕ} (hx : 33 ≤ x) : (P34 x : ℤ) = P34Z (x : ℤ) := by
  have h1089 : 1089 ≤ x * x := Nat.mul_le_mul hx hx
  dsimp only [P34, P34Z]
  zify [show 1 ≤ x * x by omega, show 9 ≤ x * x by omega, show 25 ≤ x * x by omega, show 49 ≤ x * x by omega, show 81 ≤ x * x by omega, show 121 ≤ x * x by omega, show 169 ≤ x * x by omega, show 225 ≤ x * x by omega, show 289 ≤ x * x by omega, show 361 ≤ x * x by omega, show 441 ≤ x * x by omega, show 529 ≤ x * x by omega, show 625 ≤ x * x by omega, show 729 ≤ x * x by omega, show 841 ≤ x * x by omega, show 961 ≤ x * x by omega, h1089]

private lemma prod34_midpoint (m : ℕ) :
    2 ^ 34 * (∏ i ∈ Finset.Icc 1 34, (m + i)) = P34 (2 * m + 35) := by
  have hIcc : Finset.Icc 1 34 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  zify
  rw [P34_cast (by omega)]
  dsimp only [P34Z]
  push_cast
  ring

private lemma prod34_range_eq_Icc (m : ℕ) :
    (∏ i ∈ Finset.range 34, (m + i + 1)) = ∏ i ∈ Finset.Icc 1 34, (m + i) := by
  have hIcc : Finset.Icc 1 34 = (Finset.range 34).image (· + 1) := by decide
  rw [hIcc, Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-! ## 1. Finite Bracket Verification for 0 ≤ n < 340 -/

def advanceBracket34 (rhs u : ℕ) : ℕ → ℕ
  | 0 => u
  | fuel + 1 => if P34 u < rhs then advanceBracket34 rhs (u + 2) fuel else u

def findBracket34 (v : ℕ) : ℕ :=
  let rhs := 25 * P34 v
  let u0 := if v < 250 then v + 2 else 2 * ((v * 10992991258) / 20000000000) - 1
  advanceBracket34 rhs u0 40

def check34_v (v : ℕ) : Bool :=
  let rhs := 25 * P34 v
  let u := findBracket34 v
  decide (u ≥ 35 ∧ u % 2 = 1 ∧ P34 (u - 2) < rhs ∧ rhs < P34 u)

def stepBase34 (n : ℕ) : Bool := check34_v (2 * n + 35)

def checkBlock (stepFn : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepFn (start + k) && checkBlock stepFn start k

theorem base34_ok : checkBlock stepBase34 0 340 = true := by
  decide +kernel

private lemma check34_v_sound {v : ℕ} (hc : check34_v v = true) :
    ∀ m : ℕ, P34 (2 * m + 35) ≠ 25 * P34 v := by
  simp only [check34_v, decide_eq_true_eq] at hc
  rcases hc with ⟨hu35, hu_odd, hlo, hhi⟩
  intro m heq
  set u := findBracket34 v
  set x := 2 * m + 35
  by_cases hxu : x < u
  · have hle : x ≤ u - 2 := by omega
    have hpm : P34 x ≤ P34 (u - 2) := P34_mono (by omega) hle
    omega
  · have hge : u ≤ x := by omega
    have hpm : P34 u ≤ P34 x := P34_mono (by omega) hge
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

private lemma base34_excl : ∀ n < 340, ∀ m : ℕ, P34 (2 * m + 35) ≠ 25 * P34 (2 * n + 35) := by
  intro n hn m
  have hcell := checkBlock_sound base34_ok n hn
  simp only [Nat.zero_add, stepBase34] at hcell
  exact check34_v_sound hcell m

/-! ## 2. Exact 17th-Power Sandwich & Continued-Fraction Lattice Exclusion (715 ≤ v < 633469532714284427047962197) -/

def checkPair34 (v u : ℤ) : Bool :=
  if v < 715 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1 then true
  else if ¬ (M2_lo * (v * v - 386) < D2 * (u * u - 385) ∧
             D2 * (u * u - 386) < M2_hi * (v * v - 385)) then true
  else decide (P34 u.toNat ≠ 25 * P34 v.toNat)

def checkRangeA (pk qk pk1 qk1 B A_lo_w : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let A := A_lo_w + (k : ℤ)
    checkPair34 (A * qk + B * qk1) (A * pk + B * pk1) && checkRangeA pk qk pk1 qk1 B A_lo_w k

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
  checkRangeB pk qk pk1 qk1 det 40

def checkChain (lo : ℤ) : List (ℤ × ℤ × ℤ × ℤ × ℤ) → ℤ → Bool
  | [], hi => decide (hi ≤ lo)
  | (pk, qk, pk1, qk1, det) :: rest, hi =>
    decide (qk ≤ lo) && checkWindow pk qk pk1 qk1 det && checkChain qk1 rest hi

def cfWindows34 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (786, 715, 941, 856, -1),
  (941, 856, 20547, 18691, 1),
  (20547, 18691, 21488, 19547, -1),
  (21488, 19547, 85011, 77332, 1),
  (85011, 77332, 361532, 328875, -1),
  (361532, 328875, 1169607, 1063957, 1),
  (1169607, 1063957, 6209567, 5648660, -1),
  (6209567, 5648660, 13588741, 12361277, 1),
  (13588741, 12361277, 19798308, 18009937, -1),
  (19798308, 18009937, 112580281, 102410962, 1),
  (112580281, 102410962, 357539151, 325242823, -1),
  (357539151, 325242823, 470119432, 427653785, 1),
  (470119432, 427653785, 4588614039, 4174126888, -1),
  (4588614039, 4174126888, 5058733471, 4601780673, 1),
  (5058733471, 4601780673, 24823547923, 22581249580, -1),
  (24823547923, 22581249580, 5019415413917, 4566014195833, 1),
  (5019415413917, 4566014195833, 5044238961840, 4588595445413, -1),
  (5044238961840, 4588595445413, 15107893337597, 13743205086659, 1),
  (15107893337597, 13743205086659, 20152132299437, 18331800532072, -1),
  (20152132299437, 18331800532072, 659976126919581, 600360822112963, 1),
  (659976126919581, 600360822112963, 1340104386138599, 1219053444757998, -1),
  (1340104386138599, 1219053444757998, 6020393671473977, 5476574601144955, 1),
  (6020393671473977, 5476574601144955, 19401285400560530, 17648777248192863, -1),
  (19401285400560530, 17648777248192863, 25421679072034507, 23125351849337818, 1),
  (25421679072034507, 23125351849337818, 70244643544629544, 63899480946868499, -1),
  (70244643544629544, 63899480946868499, 1360069906419995843, 1237215489839839299, 1),
  (1360069906419995843, 1237215489839839299, 1430314549964625387, 1301114970786707798, -1),
  (1430314549964625387, 1301114970786707798, 5651013556313872004, 5140560402199962693, 1),
  (5651013556313872004, 5140560402199962693, 7081328106278497391, 6441675372986670491, -1),
  (7081328106278497391, 6441675372986670491, 862491714416012056315, 784583280533587092104, 1),
  (862491714416012056315, 784583280533587092104, 869573042522290553706, 791024955906573762595, -1),
  (869573042522290553706, 791024955906573762595, 10427795182161208147081, 9485857795505898480649, 1),
  (10427795182161208147081, 9485857795505898480649, 11297368224683498700787, 10276882751412472243244, -1),
  (11297368224683498700787, 10276882751412472243244, 55617268080895202950229, 50593388801155787453625, 1),
  (55617268080895202950229, 50593388801155787453625, 66914636305578701651016, 60870271552568259696869, -1),
  (66914636305578701651016, 60870271552568259696869, 189446540692052606252261, 172333931906292306847363, 1),
  (189446540692052606252261, 172333931906292306847363, 445807717689683914155538, 405538135365152873391595, -1),
  (445807717689683914155538, 405538135365152873391595, 1081061976071420434563337, 983410202636598053630553, 1),
  (1081061976071420434563337, 983410202636598053630553, 3688993645903945217845549, 3355768743274947034283254, -1),
  (3688993645903945217845549, 3355768743274947034283254, 4770055621975365652408886, 4339178945911545087913807, 1),
  (4770055621975365652408886, 4339178945911545087913807, 8459049267879310870254435, 7694947689186492122197061, -1),
  (8459049267879310870254435, 7694947689186492122197061, 13229104889854676522663321, 12034126635098037210110868, 1),
  (13229104889854676522663321, 12034126635098037210110868, 696372503540322490048747127, 633469532714284427047962197, -1)
]

theorem cf_chain34_ok : checkChain 715 cfWindows34 633469532714284427047962197 = true := by
  decide +kernel

private lemma P34Z_lt_pow17 {x : ℤ} (hx : 35 ≤ x) : P34Z x < (x ^ 2 - 385) ^ 17 := by
  set y := x - 35
  have hy0 : 0 ≤ y := by omega
  have heq : (x ^ 2 - 385) ^ 17 - P34Z x =
      1005312 * y ^ 30 + 1055577600 * y ^ 29 + 530045486080 * y ^ 28 + 169450230118400 * y ^ 27 + 38736634216935424 * y ^ 26 + 6742604543911075840 * y ^ 25 + 929148198747264204800 * y ^ 24 + 104056577502272991232000 * y ^ 23 + 9647524214420126556815360 * y ^ 22 + 750540479628323239621427200 * y ^ 21 + 49484831482953192933628313600 * y ^ 20 + 2785600297152267368998174720000 * y ^ 19 + 134604910500390660379386435338240 * y ^ 18 + 5604666212796222359746007479091200 * y ^ 17 + 201581277817876986682027805035724800 * y ^ 16 + 6270596765647837788980058398916608000 * y ^ 15 + 168729873612138056158517150106932740096 * y ^ 14 + 3923715652438078156266777387235058647040 * y ^ 13 + 78694400212098786322193387373606291374080 * y ^ 12 + 1356852871754141530670442517001032800665600 * y ^ 11 + 20020865212749831087371893804247978122149888 * y ^ 10 + 251259532115807942735231570945674157280460800 * y ^ 9 + 2660273759745768938830656195446627262340792320 * y ^ 8 + 23510533532205939272269603639506285635410329600 * y ^ 7 + 170999831592454912951006543299927346681170886656 * y ^ 6 + 1004229320490936089413902021489841432549927157760 * y ^ 5 + 4636360209668166418525416662721450120346337280000 * y ^ 4 + 16178287463813306728977086931395362269859676160000 * y ^ 3 + 40060846905795097589217540253030901922335293440000 * y ^ 2 + 62672618431396809626312997316937758527612518400000 * y + 46539603343548843039597549164534765526712320000000 := by
    have hx_eq : x = 35 + y := by omega
    rw [hx_eq]
    dsimp only [P34Z]
    ring
  have hpos : 0 < (x ^ 2 - 385) ^ 17 - P34Z x := by
    rw [heq]
    positivity
  omega

private lemma pow17_lt_P34Z {x : ℤ} (hx : 245 ≤ x) : (x ^ 2 - 386) ^ 17 < P34Z x := by
  set y := x - 245
  have hy0 : 0 ≤ y := by omega
  have heq : P34Z x - (x ^ 2 - 386) ^ 17 =
      17 * y ^ 32 + 133280 * y ^ 31 + 505020632 * y ^ 30 + 1231860725200 * y ^ 29 + 2173604847509000 * y ^ 28 + 2955704715961620000 * y ^ 27 + 3222215221810429742996 * y ^ 26 + 2892478897395469874284520 * y ^ 25 + 2179133122883786282365303788 * y ^ 24 + 1397318078586045909747323673440 * y ^ 23 + 770712398401465385016920021496904 * y ^ 22 + 368599756248188045059272883691840560 * y ^ 21 + 153785151728619373962877219096488955608 * y ^ 20 + 56224041266352297065462896646332426919200 * y ^ 19 + 18070184159242160839585425338136104238972650 * y ^ 18 + 5115952820168762916792185917511265175258866500 * y ^ 17 + 1277187245611636586177324986832585679919549907910 * y ^ 16 + 281163126309562972318936577404026391428075788007200 * y ^ 15 + 54528161682255775134456575258278519622557224065319656 * y ^ 14 + 9297710536704108108535494168418451726995462155683820080 * y ^ 13 + 1389522244065151744163915506815947704728988926839455937656 * y ^ 12 + 181203511716832677586600776558144676125592879294106917004640 * y ^ 11 + 20496583000824733810816049188608451112708078842508280361454964 * y ^ 10 + 1995123393637489110548568366338234010021541082725425699408141800 * y ^ 9 + 165384318670530197244612802196366989533491018991242516147153376460 * y ^ 8 + 11513929896652618204964022379221194646544314523489421020476131181600 * y ^ 7 + 660667242963530586422716411666769648212789417675475559455736066737464 * y ^ 6 + 30431824231252769071184924311971468509650136983136871731725088642112080 * y ^ 5 + 1082468456739943200441067764689526569380540940557063549055582403009066536 * y ^ 4 + 27953210737158760250623115494671096272527209804314120776173842765486525280 * y ^ 3 + 468476406113420556824470171427393531232781897523373029818230268509375371663 * y ^ 2 + 3909325862674212493000219005981487368822483514934885823826536937741799050870 * y + 2620108745241688258932576456415996827136975329552054636616321723423013091721 := by
    have hx_eq : x = 245 + y := by omega
    rw [hx_eq]
    dsimp only [P34Z]
    ring
  have hpos : 0 < P34Z x - (x ^ 2 - 386) ^ 17 := by
    rw [heq]
    positivity
  omega

private lemma quad_and_lin_bounds {u v : ℤ} (hv : 245 ≤ v) (hvu : v < u)
    (hPeq : P34Z u = 25 * P34Z v) :
    M2_lo * (v * v - 386) < D2 * (u * u - 385) ∧
    D2 * (u * u - 386) < M2_hi * (v * v - 385) ∧
    A_lo * v ^ 2 - 39 * D1 < D1 * u * v ∧
    D1 * u < A_hi * v := by
  have hu_lo_bnd : 245 ≤ u := by omega
  have hM2_lo_pow : M2_lo ^ 17 < 25 * D2 ^ 17 := by dsimp [M2_lo, D2]; norm_num
  have hM2_hi_pow : 25 * D2 ^ 17 < M2_hi ^ 17 := by dsimp [M2_hi, D2]; norm_num
  have hv_lo_pos : 0 < v ^ 2 - 386 := by nlinarith
  have hv_hi_pos : 0 < v ^ 2 - 385 := by nlinarith
  have hu_lo_pos : 0 < u ^ 2 - 386 := by nlinarith
  have hu_hi_pos : 0 < u ^ 2 - 385 := by nlinarith
  have hD2_pos : 0 < D2 := by dsimp [D2]; norm_num
  have hM2_lo_pos : 0 < M2_lo := by dsimp [M2_lo]; norm_num
  have hM2_hi_pos : 0 < M2_hi := by dsimp [M2_hi]; norm_num
  have hquad_lo : M2_lo * (v ^ 2 - 386) < D2 * (u ^ 2 - 385) := by
    have hpow : (M2_lo * (v ^ 2 - 386)) ^ 17 < (D2 * (u ^ 2 - 385)) ^ 17 := by
      rw [mul_pow, mul_pow]
      have h1 : (v ^ 2 - 386) ^ 17 < P34Z v := pow17_lt_P34Z hv
      have h2 : P34Z u < (u ^ 2 - 385) ^ 17 := P34Z_lt_pow17 (by omega)
      have h3 : 25 * (v ^ 2 - 386) ^ 17 < (u ^ 2 - 385) ^ 17 := by linarith only [h1, h2, hPeq]
      have hD2_r_pos : 0 < D2 ^ 17 := pow_pos hD2_pos 17
      have hv_r_pos : 0 < (v ^ 2 - 386) ^ 17 := pow_pos hv_lo_pos 17
      calc M2_lo ^ 17 * (v ^ 2 - 386) ^ 17
          < (25 * D2 ^ 17) * (v ^ 2 - 386) ^ 17 := mul_lt_mul_of_pos_right hM2_lo_pow hv_r_pos
        _ = D2 ^ 17 * (25 * (v ^ 2 - 386) ^ 17) := by ring
        _ < D2 ^ 17 * (u ^ 2 - 385) ^ 17 := mul_lt_mul_of_pos_left h3 hD2_r_pos
    exact lt_of_pow_lt_pow_left₀ 17 (mul_nonneg (le_of_lt hD2_pos) (le_of_lt hu_hi_pos)) hpow
  have hquad_hi : D2 * (u ^ 2 - 386) < M2_hi * (v ^ 2 - 385) := by
    have hpow : (D2 * (u ^ 2 - 386)) ^ 17 < (M2_hi * (v ^ 2 - 385)) ^ 17 := by
      rw [mul_pow, mul_pow]
      have h1 : (u ^ 2 - 386) ^ 17 < P34Z u := pow17_lt_P34Z hu_lo_bnd
      have h2 : P34Z v < (v ^ 2 - 385) ^ 17 := P34Z_lt_pow17 (by omega)
      have h3 : (u ^ 2 - 386) ^ 17 < 25 * (v ^ 2 - 385) ^ 17 := by linarith only [h1, h2, hPeq]
      have hD2_r_pos : 0 < D2 ^ 17 := pow_pos hD2_pos 17
      have hv_r_pos : 0 < (v ^ 2 - 385) ^ 17 := pow_pos hv_hi_pos 17
      calc D2 ^ 17 * (u ^ 2 - 386) ^ 17
          < D2 ^ 17 * (25 * (v ^ 2 - 385) ^ 17) := mul_lt_mul_of_pos_left h3 hD2_r_pos
        _ = (25 * D2 ^ 17) * (v ^ 2 - 385) ^ 17 := by ring
        _ < M2_hi ^ 17 * (v ^ 2 - 385) ^ 17 := mul_lt_mul_of_pos_right hM2_hi_pow hv_r_pos
    exact lt_of_pow_lt_pow_left₀ 17 (mul_nonneg (le_of_lt hM2_hi_pos) (le_of_lt hv_hi_pos)) hpow
  have hlin_hi : D1 * u < A_hi * v := by
    have hc_cmp : 386 * D2 < 385 * M2_hi := by dsimp [D2, M2_hi]; norm_num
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
  have hlin_lo : A_lo * v ^ 2 - 39 * D1 < D1 * u * v := by
    have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
    have hA_lo_pos : 0 < A_lo := by dsimp [A_lo]; norm_num
    have hc4 : 0 < D1 ^ 2 * M2_lo - D2 * A_lo ^ 2 := by dsimp [D1, M2_lo, D2, A_lo]; norm_num
    have hc2 : 0 < (D1 ^ 2 * (385 * D2 - 386 * M2_lo) + 78 * D1 * D2 * A_lo) * 245 ^ 2 - 1521 * D1 ^ 2 * D2 := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hc2_pos : 0 < D1 ^ 2 * (385 * D2 - 386 * M2_lo) + 78 * D1 * D2 * A_lo := by
      dsimp [D1, D2, M2_lo, A_lo]; norm_num
    have hv_sq_ge : 245 ^ 2 ≤ v ^ 2 := by nlinarith only [hv]
    have hv_sq_pos : 0 < v ^ 2 := by positivity
    have hpoly_pos : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
        (D1 ^ 2 * (385 * D2 - 386 * M2_lo) + 78 * D1 * D2 * A_lo) * v ^ 2 - 1521 * D1 ^ 2 * D2 := by
      have hv4_pos : 0 < v ^ 4 := by positivity
      have h1 : 0 < (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 := mul_pos hc4 hv4_pos
      have h2 : (D1 ^ 2 * (385 * D2 - 386 * M2_lo) + 78 * D1 * D2 * A_lo) * 245 ^ 2 ≤
          (D1 ^ 2 * (385 * D2 - 386 * M2_lo) + 78 * D1 * D2 * A_lo) * v ^ 2 :=
        mul_le_mul_of_nonneg_left hv_sq_ge (le_of_lt hc2_pos)
      linarith only [h1, h2, hc2]
    have hsq_le : D2 * (A_lo * v ^ 2 - 39 * D1) ^ 2 <
        D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 386) + 385 * D2) := by
      have hid : D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 386) + 385 * D2) -
          D2 * (A_lo * v ^ 2 - 39 * D1) ^ 2 =
          (D1 ^ 2 * M2_lo - D2 * A_lo ^ 2) * v ^ 4 +
          (D1 ^ 2 * (385 * D2 - 386 * M2_lo) + 78 * D1 * D2 * A_lo) * v ^ 2 - 1521 * D1 ^ 2 * D2 := by
        ring
      linarith only [hid, hpoly_pos]
    have hmul_u2 : M2_lo * (v ^ 2 - 386) + 385 * D2 < D2 * u ^ 2 := by linarith only [hquad_lo]
    have hD1v_sq_pos : 0 < D1 ^ 2 * v ^ 2 := mul_pos (pow_pos hD1_pos 2) hv_sq_pos
    have hsq_lt : D2 * (A_lo * v ^ 2 - 39 * D1) ^ 2 < D2 * (D1 * u * v) ^ 2 := by
      calc D2 * (A_lo * v ^ 2 - 39 * D1) ^ 2
          < D1 ^ 2 * v ^ 2 * (M2_lo * (v ^ 2 - 386) + 385 * D2) := hsq_le
        _ < D1 ^ 2 * v ^ 2 * (D2 * u ^ 2) := mul_lt_mul_of_pos_left hmul_u2 hD1v_sq_pos
        _ = D2 * (D1 * u * v) ^ 2 := by ring
    have hsq' : (A_lo * v ^ 2 - 39 * D1) ^ 2 < (D1 * u * v) ^ 2 :=
      lt_of_mul_lt_mul_left hsq_lt (le_of_lt hD2_pos)
    have hrhs_pos : 0 < D1 * u * v := mul_pos (mul_pos hD1_pos (by omega)) (by omega)
    nlinarith only [hsq', hrhs_pos]
  refine ⟨?_, ?_, hlin_lo, hlin_hi⟩
  · simpa [sq] using hquad_lo
  · simpa [sq] using hquad_hi

private lemma checkRangeA_sound {pk qk pk1 qk1 B A_lo_w : ℤ} {k : ℕ}
    (h : checkRangeA pk qk pk1 qk1 B A_lo_w k = true) :
    ∀ t < k, checkPair34 ((A_lo_w + (t : ℤ)) * qk + B * qk1) ((A_lo_w + (t : ℤ)) * pk + B * pk1) = true := by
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
    (hv_ge : (715 : ℤ) ≤ ((2 * n + 35 : ℕ) : ℤ))
    (hv_lo : qk ≤ ((2 * n + 35 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 35 : ℕ) : ℤ) ≤ qk1)
    (hmn : n < m)
    (hmid : P34 (2 * m + 35) = 25 * P34 (2 * n + 35)) : False := by
  simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hqk_pos, hqk_lt, hdet_pm, hdet_eq, herr_lo, herr_hi⟩, hRB⟩
  set u : ℤ := ((2 * m + 35 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 35 : ℕ) : ℤ)
  have hPeq : P34Z u = 25 * P34Z v := by
    have hzm : (P34 (2 * m + 35) : ℤ) = P34Z u := P34_cast (by omega)
    have hzn : (P34 (2 * n + 35) : ℤ) = P34Z v := P34_cast (by omega)
    have hmidz : (P34 (2 * m + 35) : ℤ) = 25 * (P34 (2 * n + 35) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  obtain ⟨hquad_lo, hquad_hi, hlin_lo, hlin_hi⟩ :=
    quad_and_lin_bounds (by omega) (by omega) hPeq
  set b : ℤ := qk * u - pk * v
  have hD1_pos : 0 < D1 := by dsimp [D1]; norm_num
  have hv_pos : 0 < v := by omega
  have hb_lo : -39 ≤ b := by
    have hmul : qk * (A_lo * v ^ 2 - 39 * D1) < qk * (D1 * u * v) :=
      mul_lt_mul_of_pos_left hlin_lo hqk_pos
    have h1 : (qk * A_lo - D1 * pk) * v ^ 2 - 39 * D1 * qk < (D1 * v) * b := by
      have hrhs : (D1 * v) * b = qk * (D1 * u * v) - D1 * pk * v ^ 2 := by dsimp [b]; ring
      have hlhs : (qk * A_lo - D1 * pk) * v ^ 2 - 39 * D1 * qk =
          qk * (A_lo * v ^ 2 - 39 * D1) - D1 * pk * v ^ 2 := by ring
      linarith only [hmul, hrhs, hlhs]
    have h2 : -(D1 * v) < (qk * A_lo - D1 * pk) * v ^ 2 := by
      by_cases hneg : qk * A_lo - D1 * pk < 0
      · have hle : (qk * A_lo - D1 * pk) * qk1 ≤ (qk * A_lo - D1 * pk) * v := by
          nlinarith only [hneg, hv_hi]
        have hlt : -D1 < (qk * A_lo - D1 * pk) * v := lt_of_lt_of_le herr_lo hle
        nlinarith only [hlt, hv_pos]
      · have hnn : 0 ≤ (qk * A_lo - D1 * pk) * v ^ 2 := by nlinarith only [hneg, hv_pos]
        nlinarith only [hnn, hD1_pos, hv_pos]
    have h3 : -39 * (D1 * v) ≤ -39 * D1 * qk := by nlinarith only [hv_lo, hD1_pos]
    have h4 : (D1 * v) * (-40) < (D1 * v) * b := by linarith only [h1, h2, h3]
    have h5 : -40 < b := lt_of_mul_lt_mul_left h4 (mul_nonneg (le_of_lt hD1_pos) (le_of_lt hv_pos))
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
  have hj_lt : j < 40 := by omega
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
  dsimp only [checkPair34] at hpair
  have hcond1 : ¬ (v < 715 ∨ v % 2 ≠ 1 ∨ u % 2 ≠ 1) := by omega
  have hcond2 : ¬ ¬ (M2_lo * (v * v - 386) < D2 * (u * u - 385) ∧
      D2 * (u * u - 386) < M2_hi * (v * v - 385)) := not_not.mpr ⟨hquad_lo, hquad_hi⟩
  simp only [hcond1, hcond2, ↓reduceIte, decide_eq_true_eq] at hpair
  have hu_toNat : u.toNat = 2 * m + 35 := by dsimp [u]; omega
  have hv_toNat : v.toNat = 2 * n + 35 := by dsimp [v]; omega
  rw [hu_toNat, hv_toNat] at hpair
  exact hpair hmid

private lemma checkChain_sound {lo hi : ℤ} {ws : List (ℤ × ℤ × ℤ × ℤ × ℤ)} {m n : ℕ}
    (hc : checkChain lo ws hi = true)
    (hv_ge : (715 : ℤ) ≤ ((2 * n + 35 : ℕ) : ℤ))
    (hv_lo : lo ≤ ((2 * n + 35 : ℕ) : ℤ))
    (hv_hi : ((2 * n + 35 : ℕ) : ℤ) < hi)
    (hmn : n < m)
    (hmid : P34 (2 * m + 35) = 25 * P34 (2 * n + 35)) : False := by
  induction ws generalizing lo with
  | nil =>
    simp only [checkChain, decide_eq_true_eq] at hc
    omega
  | cons w rest ih =>
    rcases w with ⟨pk, qk, pk1, qk1, det⟩
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hle : ((2 * n + 35 : ℕ) : ℤ) ≤ qk1
    · exact checkWindow_sound hc.1.2 hv_ge (le_trans hc.1.1 hv_lo) hle hmn hmid
    · exact ih hc.2 (by omega)

/-! ## 3. Exact Square Completion, Modular Divisibility, and Level-1 Asymptotic Bound -/

private lemma P34Z_eq (x : ℤ) : 1073741824 * P34Z x = Q34Z x ^ 2 + R34Z x := by
  dsimp only [P34Z, Q34Z, R34Z]
  ring

private lemma Q34Z_shift35 (y : ℤ) :
    Q34Z (35 + y) = 32768 * y ^ 17 + 19496960 * y ^ 16 + 5351915520 * y ^ 15 + 899053568000 * y ^ 14 + 103375968776192 * y ^ 13 + 8620803380367360 * y ^ 12 + 538961423817267200 * y ^ 11 + 25750137927143168000 * y ^ 10 + 949605951409740092160 * y ^ 9 + 27109475970887879430400 * y ^ 8 + 597134441866312591696000 * y ^ 7 + 10049905244596528337040000 * y ^ 6 + 127009346932630147243018720 * y ^ 5 + 1172285422171752778564276000 * y ^ 4 + 7563928801121458147474570800 * y ^ 3 + 31740245400742841798677534000 * y ^ 2 + 75769017687791484492385426435 * y + 74364350027209237210395825225 := by
  dsimp only [Q34Z]
  ring

private lemma negR34Z_shift35 (y : ℤ) :
    -R34Z (35 + y) = 188162318421570695167361039564800 * y ^ 16 + 105370898316079589293722182156288000 * y ^ 15 + 27241583588644460153992686770903916544 * y ^ 14 + 4312821427831960693519739397841223106560 * y ^ 13 + 467624823855481610324784164865458304593920 * y ^ 12 + 36788665786299107881075216108554183081574400 * y ^ 11 + 2170166249611000505945573555382048738539853312 * y ^ 10 + 97812647717473376317195174115962486520948659200 * y ^ 9 + 3400026426925252108760652123447992455056579943680 * y ^ 8 + 91327889163944234504984460953712807173345467750400 * y ^ 7 + 1886421025893915593180843988485720996078804135066944 * y ^ 6 + 29595784877612729388452813965294447046401008291098240 * y ^ 5 + 345042269346565908192848311626638788687821870077116000 * y ^ 4 + 2883173482930433164230352744391764828324245713515280000 * y ^ 3 + 16242814525680216294555338752270644663973722613621669225 * y ^ 2 + 54968970941057048659566039940758590059024109160271245750 * y + 83972668920793791932320010968223691900417122180426300625 := by
  dsimp only [R34Z]
  ring

private lemma Q34Z_pos {v : ℤ} (hv : 35 ≤ v) : 0 < Q34Z v := by
  set y := v - 35
  have hy0 : 0 ≤ y := by omega
  have hsh := Q34Z_shift35 y
  rw [show 35 + y = v by omega] at hsh
  rw [hsh]
  positivity

private lemma R34Z_lt_of_lt {v u : ℤ} (hv : 35 ≤ v) (hvu : v < u) : R34Z u < R34Z v := by
  set xlo := v - 35
  set xhi := u - 35
  have hx0 : 0 ≤ xlo := by omega
  have hlt : xlo < xhi := by omega
  have h1 := negR34Z_shift35 xlo
  have h2 := negR34Z_shift35 xhi
  rw [show 35 + xlo = v by omega] at h1
  rw [show 35 + xhi = u by omega] at h2
  have hneg : -R34Z v < -R34Z u := by
    rw [h1, h2]
    have hpow16 : xlo ^ 16 ≤ xhi ^ 16 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 16
    have hm16 : (188162318421570695167361039564800 : ℤ) * xlo ^ 16 ≤ (188162318421570695167361039564800 : ℤ) * xhi ^ 16 := by linarith only [hpow16]
    have hpow15 : xlo ^ 15 ≤ xhi ^ 15 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 15
    have hm15 : (105370898316079589293722182156288000 : ℤ) * xlo ^ 15 ≤ (105370898316079589293722182156288000 : ℤ) * xhi ^ 15 := by linarith only [hpow15]
    have hpow14 : xlo ^ 14 ≤ xhi ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 14
    have hm14 : (27241583588644460153992686770903916544 : ℤ) * xlo ^ 14 ≤ (27241583588644460153992686770903916544 : ℤ) * xhi ^ 14 := by linarith only [hpow14]
    have hpow13 : xlo ^ 13 ≤ xhi ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 13
    have hm13 : (4312821427831960693519739397841223106560 : ℤ) * xlo ^ 13 ≤ (4312821427831960693519739397841223106560 : ℤ) * xhi ^ 13 := by linarith only [hpow13]
    have hpow12 : xlo ^ 12 ≤ xhi ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 12
    have hm12 : (467624823855481610324784164865458304593920 : ℤ) * xlo ^ 12 ≤ (467624823855481610324784164865458304593920 : ℤ) * xhi ^ 12 := by linarith only [hpow12]
    have hpow11 : xlo ^ 11 ≤ xhi ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 11
    have hm11 : (36788665786299107881075216108554183081574400 : ℤ) * xlo ^ 11 ≤ (36788665786299107881075216108554183081574400 : ℤ) * xhi ^ 11 := by linarith only [hpow11]
    have hpow10 : xlo ^ 10 ≤ xhi ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 10
    have hm10 : (2170166249611000505945573555382048738539853312 : ℤ) * xlo ^ 10 ≤ (2170166249611000505945573555382048738539853312 : ℤ) * xhi ^ 10 := by linarith only [hpow10]
    have hpow9 : xlo ^ 9 ≤ xhi ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 9
    have hm9 : (97812647717473376317195174115962486520948659200 : ℤ) * xlo ^ 9 ≤ (97812647717473376317195174115962486520948659200 : ℤ) * xhi ^ 9 := by linarith only [hpow9]
    have hpow8 : xlo ^ 8 ≤ xhi ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 8
    have hm8 : (3400026426925252108760652123447992455056579943680 : ℤ) * xlo ^ 8 ≤ (3400026426925252108760652123447992455056579943680 : ℤ) * xhi ^ 8 := by linarith only [hpow8]
    have hpow7 : xlo ^ 7 ≤ xhi ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 7
    have hm7 : (91327889163944234504984460953712807173345467750400 : ℤ) * xlo ^ 7 ≤ (91327889163944234504984460953712807173345467750400 : ℤ) * xhi ^ 7 := by linarith only [hpow7]
    have hpow6 : xlo ^ 6 ≤ xhi ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 6
    have hm6 : (1886421025893915593180843988485720996078804135066944 : ℤ) * xlo ^ 6 ≤ (1886421025893915593180843988485720996078804135066944 : ℤ) * xhi ^ 6 := by linarith only [hpow6]
    have hpow5 : xlo ^ 5 ≤ xhi ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 5
    have hm5 : (29595784877612729388452813965294447046401008291098240 : ℤ) * xlo ^ 5 ≤ (29595784877612729388452813965294447046401008291098240 : ℤ) * xhi ^ 5 := by linarith only [hpow5]
    have hpow4 : xlo ^ 4 ≤ xhi ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 4
    have hm4 : (345042269346565908192848311626638788687821870077116000 : ℤ) * xlo ^ 4 ≤ (345042269346565908192848311626638788687821870077116000 : ℤ) * xhi ^ 4 := by linarith only [hpow4]
    have hpow3 : xlo ^ 3 ≤ xhi ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 3
    have hm3 : (2883173482930433164230352744391764828324245713515280000 : ℤ) * xlo ^ 3 ≤ (2883173482930433164230352744391764828324245713515280000 : ℤ) * xhi ^ 3 := by linarith only [hpow3]
    have hpow2 : xlo ^ 2 ≤ xhi ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hlt) 2
    have hm2 : (16242814525680216294555338752270644663973722613621669225 : ℤ) * xlo ^ 2 ≤ (16242814525680216294555338752270644663973722613621669225 : ℤ) * xhi ^ 2 := by linarith only [hpow2]
    have hlt1 : (54968970941057048659566039940758590059024109160271245750 : ℤ) * xlo < (54968970941057048659566039940758590059024109160271245750 : ℤ) * xhi := by linarith only [hlt]
    linarith only [hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]
  omega

private lemma negR34_s5_strictMono {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    negR34_s5 a < negR34_s5 b := by
  have hx0 : 0 ≤ a := ha
  dsimp only [negR34_s5]
  have hpow16 : a ^ 16 ≤ b ^ 16 := pow_le_pow_left₀ hx0 (le_of_lt hab) 16
  have hm16 : (188162318421570695167361039564800 : ℤ) * a ^ 16 ≤ (188162318421570695167361039564800 : ℤ) * b ^ 16 := by linarith only [hpow16]
  have hpow15 : a ^ 15 ≤ b ^ 15 := pow_le_pow_left₀ hx0 (le_of_lt hab) 15
  have hm15 : (526854491580397946468610910781440000 : ℤ) * a ^ 15 ≤ (526854491580397946468610910781440000 : ℤ) * b ^ 15 := by linarith only [hpow15]
  have hpow14 : a ^ 14 ≤ b ^ 14 := pow_le_pow_left₀ hx0 (le_of_lt hab) 14
  have hm14 : (681039589716111503849817169272597913600 : ℤ) * a ^ 14 ≤ (681039589716111503849817169272597913600 : ℤ) * b ^ 14 := by linarith only [hpow14]
  have hpow13 : a ^ 13 ≤ b ^ 13 := pow_le_pow_left₀ hx0 (le_of_lt hab) 13
  have hm13 : (539102678478995086689967424730152888320000 : ℤ) * a ^ 13 ≤ (539102678478995086689967424730152888320000 : ℤ) * b ^ 13 := by linarith only [hpow13]
  have hpow12 : a ^ 12 ≤ b ^ 12 := pow_le_pow_left₀ hx0 (le_of_lt hab) 12
  have hm12 : (292265514909676006452990103040911440371200000 : ℤ) * a ^ 12 ≤ (292265514909676006452990103040911440371200000 : ℤ) * b ^ 12 := by linarith only [hpow12]
  have hpow11 : a ^ 11 ≤ b ^ 11 := pow_le_pow_left₀ hx0 (le_of_lt hab) 11
  have hm11 : (114964580582184712128360050339231822129920000000 : ℤ) * a ^ 11 ≤ (114964580582184712128360050339231822129920000000 : ℤ) * b ^ 11 := by linarith only [hpow11]
  have hpow10 : a ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ hx0 (le_of_lt hab) 10
  have hm10 : (33908847650171882905399586802844511539685208000000 : ℤ) * a ^ 10 ≤ (33908847650171882905399586802844511539685208000000 : ℤ) * b ^ 10 := by linarith only [hpow10]
  have hpow9 : a ^ 9 ≤ b ^ 9 := pow_le_pow_left₀ hx0 (le_of_lt hab) 9
  have hm9 : (7641613102927607524780872977809569259449114000000000 : ℤ) * a ^ 9 ≤ (7641613102927607524780872977809569259449114000000000 : ℤ) * b ^ 9 := by linarith only [hpow9]
  have hpow8 : a ^ 8 ≤ b ^ 8 := pow_le_pow_left₀ hx0 (le_of_lt hab) 8
  have hm8 : (1328135323017676604984629735721872052756476540500000000 : ℤ) * a ^ 8 ≤ (1328135323017676604984629735721872052756476540500000000 : ℤ) * b ^ 8 := by linarith only [hpow8]
  have hpow7 : a ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ hx0 (le_of_lt hab) 7
  have hm7 : (178374783523328583017547775300220326510440366700000000000 : ℤ) * a ^ 7 ≤ (178374783523328583017547775300220326510440366700000000000 : ℤ) * b ^ 7 := by linarith only [hpow7]
  have hpow6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ hx0 (le_of_lt hab) 6
  have hm6 : (18422080330995269464656679575055869102332071631513125000000 : ℤ) * a ^ 6 ≤ (18422080330995269464656679575055869102332071631513125000000 : ℤ) * b ^ 6 := by linarith only [hpow6]
  have hpow5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ hx0 (le_of_lt hab) 5
  have hm5 : (1445106683477184052170547556899142922187549232963781250000000 : ℤ) * a ^ 5 ≤ (1445106683477184052170547556899142922187549232963781250000000 : ℤ) * b ^ 5 := by linarith only [hpow5]
  have hpow4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hx0 (le_of_lt hab) 4
  have hm4 : (84238835289688942429894607330722360519487761249295898437500000 : ℤ) * a ^ 4 ≤ (84238835289688942429894607330722360519487761249295898437500000 : ℤ) * b ^ 4 := by linarith only [hpow4]
  have hpow3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hx0 (le_of_lt hab) 3
  have hm3 : (3519498880530313921179629814931353550200495255755957031250000000 : ℤ) * a ^ 3 ≤ (3519498880530313921179629814931353550200495255755957031250000000 : ℤ) * b ^ 3 := by linarith only [hpow3]
  have hpow2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0 (le_of_lt hab) 2
  have hm2 : (99138272251466163907198112501651883935386490561655695953369140625 : ℤ) * a ^ 2 ≤ (99138272251466163907198112501651883935386490561655695953369140625 : ℤ) * b ^ 2 := by linarith only [hpow2]
  have hlt1 : (1677519865144563252550233152488970643891116612557105888366699218750 : ℤ) * a < (1677519865144563252550233152488970643891116612557105888366699218750 : ℤ) * b := by linarith only [hab]
  linarith only [hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hlt1]

private lemma negR34_s5_eval (u : ℤ) : -5 ^ 16 * R34Z u = negR34_s5 (5 * u - 175) := by
  dsimp only [R34Z, negR34_s5]
  ring

private lemma Q34Z_odd (a : ℤ) : ∃ m : ℤ, Q34Z (2 * a + 1) = 2 * m + 1 := by
  refine ⟨2147483648 * a ^ 17 + 18253611008 * a ^ 16 - 1683895615488 * a ^ 15 - 12994289336320 * a ^ 14 + 520869927452672 * a ^ 13 + 3583841969111040 * a ^ 12 - 81576526341996544 * a ^ 11 - 488530213017223168 * a ^ 10 + 6906771892167966720 * a ^ 9 + 34804520427362025472 * a ^ 8 - 313276222740468064256 * a ^ 7 - 1262387742735988592640 * a ^ 6 + 7014323055651662683648 * a ^ 5 + 20775490321899654173440 * a ^ 4 - 76768593022959187943232 * a ^ 3 - 136583527757711346379232 * a ^ 2 - 2570714488987817516802173 * a - 1261869551922922051112303, ?_⟩
  dsimp only [Q34Z]
  ring

private lemma Q34Z_modEq {m x y : ℤ} (h : x ≡ y [ZMOD m]) : Q34Z x ≡ Q34Z y [ZMOD m] := by
  dsimp only [Q34Z]
  have ht0 : (32768 : ℤ) * x ^ 17 ≡ (32768 : ℤ) * y ^ 17 [ZMOD m] := (h.pow 17).mul_left 32768
  have ht1 : (107233280 : ℤ) * x ^ 15 ≡ (107233280 : ℤ) * y ^ 15 [ZMOD m] := (h.pow 15).mul_left 107233280
  have ht2 : (138347016192 : ℤ) * x ^ 13 ≡ (138347016192 : ℤ) * y ^ 13 [ZMOD m] := (h.pow 13).mul_left 138347016192
  have ht3 : (90309675878400 : ℤ) * x ^ 11 ≡ (90309675878400 : ℤ) * y ^ 11 [ZMOD m] := (h.pow 11).mul_left 90309675878400
  have ht4 : (31848227666492160 : ℤ) * x ^ 9 ≡ (31848227666492160 : ℤ) * y ^ 9 [ZMOD m] := (h.pow 9).mul_left 31848227666492160
  have ht5 : (6011911697344560000 : ℤ) * x ^ 7 ≡ (6011911697344560000 : ℤ) * y ^ 7 [ZMOD m] := (h.pow 7).mul_left 6011911697344560000
  have ht6 : (560674005275951418720 : ℤ) * x ^ 5 ≡ (560674005275951418720 : ℤ) * y ^ 5 [ZMOD m] := (h.pow 5).mul_left 560674005275951418720
  have ht7 : (24591131788638194749200 : ℤ) * x ^ 3 ≡ (24591131788638194749200 : ℤ) * y ^ 3 [ZMOD m] := (h.pow 3).mul_left 24591131788638194749200
  have ht8 : (2499702665908840744763565 : ℤ) * x ≡ (2499702665908840744763565 : ℤ) * y [ZMOD m] := h.mul_left 2499702665908840744763565
  have ha1 := ht0.sub ht1
  have ha2 := ha1.add ht2
  have ha3 := ha2.sub ht3
  have ha4 := ha3.add ht4
  have ha5 := ha4.sub ht5
  have ha6 := ha5.add ht6
  have ha7 := ha6.sub ht7
  have ha8 := ha7.sub ht8
  exact ha8

private lemma Q34Z_255_dvd (x : ℤ) : (255 : ℤ) ∣ Q34Z x := by
  have hcheck : ∀ r : Fin 255, Q34Z (r : ℤ) % 255 = 0 := by decide +kernel
  have hmod : Q34Z x ≡ Q34Z (x % 255) [ZMOD 255] :=
    Q34Z_modEq (Int.mod_modEq x 255).symm
  have hr0 : 0 ≤ x % 255 := Int.emod_nonneg x (by norm_num)
  have hrlt : x % 255 < 255 := Int.emod_lt_of_pos x (by norm_num)
  have hval := hcheck ⟨(x % 255).toNat, by omega⟩
  have hcast : ((⟨(x % 255).toNat, by omega⟩ : Fin 255) : ℤ) = x % 255 := by
    simp only; omega
  rw [hcast] at hval
  rw [Int.ModEq] at hmod
  exact Int.dvd_of_emod_eq_zero (by omega)

private lemma Q34Z_diff_510_dvd (a b : ℤ) :
    (510 : ℤ) ∣ 5 * Q34Z (2 * b + 1) - Q34Z (2 * a + 1) := by
  obtain ⟨ka, hka⟩ := Q34Z_odd a
  obtain ⟨kb, hkb⟩ := Q34Z_odd b
  obtain ⟨qa, hqa⟩ := Q34Z_255_dvd (2 * a + 1)
  obtain ⟨qb, hqb⟩ := Q34Z_255_dvd (2 * b + 1)
  set Z := 5 * Q34Z (2 * b + 1) - Q34Z (2 * a + 1)
  have h2 : Z = 2 * (5 * kb - ka + 2) := by linarith only [hka, hkb]
  have hodd : Z = 255 * (5 * qb - qa) := by linarith only [hqa, hqb]
  refine ⟨128 * (5 * qb - qa) - (5 * kb - ka + 2), ?_⟩
  calc Z = (2 * 128 - 255) * Z := by ring
    _ = 2 * 128 * Z - 255 * Z := by ring
    _ = 2 * 128 * (255 * (5 * qb - qa)) - 255 * (2 * (5 * kb - ka + 2)) := by
        rw [← hodd, ← h2]
    _ = 510 * (128 * (5 * qb - qa) - (5 * kb - ka + 2)) := by ring

private lemma P34Z_prod_scaled5 (u : ℤ) :
    5 ^ 34 * P34Z u =
      ∏ j ∈ Finset.Icc (1 : ℕ) 17, ((5 * u) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
  have hIcc : Finset.Icc (1 : ℕ) 17 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  dsimp only [P34Z]
  ring

private lemma P34Z_hom65_gt {v : ℤ} (hv : 633469532714284427047962197 ≤ v) :
    25 * 5 ^ 34 * P34Z v <
      ∏ j ∈ Finset.Icc (1 : ℕ) 17, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
  set y := v - 633469532714284427047962197
  have hy0 : 0 ≤ y := by omega
  have hprod : (∏ j ∈ Finset.Icc (1 : ℕ) 17, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 5 ^ 34 * P34Z v = 271959884729703580031469071 * y ^ 34 + 5857462237289703448705144374825137562954084694612105558 * y ^ 33 + 61223643794733344928095143123316308654305650677939898756285727222995262903232612904 * y ^ 32 + 413688672274299001665116131523187456964712322944315879748580089794356290627118503004208672563965972963389486272 * y ^ 31 + 2030958566839645288600248576264532179739757220165859748137549712246055482869198906941195129098515742663811227215598818401629511941235795776 * y ^ 30 + 7719302245787897377732865228535830575171968197665983283310004978455116829699980216398437574403860999587523329262190106591389339206805555645109925785135871043523823232 * y ^ 29 + 23634723468177997574065753889326478731697617935825538711453300546526613198598830074829565524013722824411546527544938476091262967761485847341239596093549577267584942108154035950082154310704116736 * y ^ 28 + 59887508924872191707380461790876190820999570620455683220062623815911972824573465182820400704137388026000363903261239572837595623680957281290080666343867571799112461401744032659711624901403831754531311198441398737947859968 * y ^ 27 + 128037078992456973361419653518125543728225445231088831942132359396871108239361751299765375426940614397996737029063811663576526583337530640613925461323296629240798800869291719727227594580675145760120194168586576912334360162632077074308966399470324224 * y ^ 26 + 234310811509532743712759589310825718668324355631847660026778069514832500321215254699761229930709993837378629735032625833250349707767807897497922619460756945783727238973758598817633257919252712057496311533600567074355127505388825484550492768052211439931062930178094911890670592 * y ^ 25 + 371071900692121211121568554126743458024818632445850644801854666877469642170059922342712565650229641150100157142887520419243137678608389899894331007163919108410288379953014198396346034011421055557967544383396084028673069930437096949337711304919467680542149790704789908255989458733391499082461591850946560 * y ^ 24 + 512864167712376828383832771035477286415361894647944301790914474349382033839416380045705502496122384256206325314360558896505703032357828990260305548033168274177062618400763277803569107379375081666570282583026991776589926046362467541860523814611065018027961804088070348685566719030746892816635256570830270906110055668010408807546880 * y ^ 23 + 622693997277764517520980547354918643475308525200255441552810534346955428956040671973744306492026277288709638754226700061001014146231041944078488058392663925903060282414887774444293942755463851014835747321532879063233363188527653427445013847764522370550803538250143041317230377981506308290041822342663635350621064282953777653891461040644729584578191774269440 * y ^ 22 + 667543758503829118140264890327140135320573252308612681984241890911327185944335980818372709702168492876894649837653622861889376002682831109908215988961497925816061471318833556734108664625451840909647761434649367618884370612365404694719793340772636684505729261566085339669675198423121291770305988593051770722425457254037422967605989023690558521806982112679551966281680483632343894097920 * y ^ 21 + 634302949148636644122955701959670417981088500779799754954620906780527290416296643443495796781394217268347363976267484824810516431764285520247943919627972047897533266106282052837665343770320538526025427770502447302095488513987798110207643679242121475887518053948253236281621392358477635909877049920889458268755963508911982717062605939191870843283300118451532260570995850906729166487735351931115420792835195535360 * y ^ 20 + 535748790395305829330781233547253502240286096874262093575563407096581606092414519133129210410315506964904059264327270406514524995978556747725292598064984770493634485235174608448694190034641204350811980575502221193551454124747209765360490839981162700128745363698001307347235217654509066074360408962909939247048503534601949448309948564078226731109045002220665794158470491460741991862547331210047897399828398980038052264138358708927428034560 * y ^ 19 + 403014386385949527084477617660992660542363082971497921308510385361556843948558733857437977421308653516324885658885320488730952486100047216151686457849890331061711414760463172746104148183253354454473733653923964119752943181800719045944789831559907189567033052838688281577036254835303619882908505333384660477847285921330793197685292332885158835712109342160342310522716786162783590590096421202741290088771583297355891513960187783152382915035878558648853598377505914880 * y ^ 18 + 270314825316396901803105220717748534440159816522326787236764279999870826432957133716864961198940904054944756345676537191920487240544238014796295313519622083288979106667466367327512863372269643821348168919414313256148170023183375604623515452313489300012628722738518863425050827569731215539517819826668996466817025551074023282540443436834037034915422799283208067965536227764883446753358562749457923449169314873577531108557928429729903218033353431511098604784674001610560579251014976004344381440 * y ^ 17 + 161723083518981291466535814153920720744324668913739027177123237375776931357611944954985909293851225150454565535206720260420791423787721721963936617260459410995236351580681245750778422142960990018125618488496827423648776719084401029809753945987693339582031285553062564605841902158899166581084754417012187658800497433401475374029843520567277176555939686749229726268339331919798166106697235945762729120153821140512900983542725029204676044916577376508694770813566531025716049588218708713502786552025663884397696234223697920 * y ^ 16 + 86270859912321913156924063699707362158782485152954835477423920822427102609687854123265339457151203034094158018579613993777220480455590617260242166801830957817947869800585091563037972011470469817807399170931152586151248811869909540772999562764526553942409596071653777864916292149566090299680172191934529862939593300691391505467378619915262131535103707615836010103780407804398126087949034159008652685963585700236862417008439630053049987557236853772368833855810261977132809675723039647111996245724313335920918490863165536720498786535004273492623360 * y ^ 15 + 40987470986638541328201897861527447619138530748084428510854832489501705476816134570473906012649789390078496514629530352077154749733937393508448137497336932323461388243113111966629652525116844119629876252679757201610678381536783766501415986565985783219661317670275237146661472547329873332278222097060585475030891462854883930831090338140020346659829883484900161656781560988519423708828971477936409510190523852999645761009204773106494744215532730397241109284466835578861864669663901354724183747213848877391464986950635991935161754714256020105144099101225839665928640514621440 * y ^ 14 + 17309542728697471505449865964384697793173145776382653613614648675209138428009109054937440200197696018074021191993920548681726500331509229067080495927714340930415306325391540660496406474770236703101052652780869591297332405690269904942223574482664077743130433325395880892911560425537686867343279825233038010011517794656273417086595026261622962569958889965705240147017615901901653843872363519195890790847304650963000393009422014637199108613573726782789152694386263682713022470738133540131366430838005485640026423215925493533259585682777546339074846130946126326298588062302386974365704265086845217669120 * y ^ 13 + 6479358330454411441337146509152991760386523725189407113612297076788320817959614077989852644519732150967587390807005290150080502481477797393644540900053899862520317944214456441675351654000285557525676143761044657039474461544388015630040551619657356951063604013906286662234665022428147335739878171132817765146818481601484901172999988063985036398834784460202609110750587338934627659994846154232635178493062858417242769948911814658725795121620503813389459942906990300761499025156998720524063711721742242853944400907950889394317361839532689475743396441057835977455522916390184331309201210876826508560396187028255437517478249922560 * y ^ 12 + 2141465788112015016932012786110524937056922676084815328842369505136932358915792034344583458044044591751529409567763350999825396404339942321347478627635461507558132547531526385309551420946190239207843174909851722514599177938674268019497881144803785325440156156928974435986959092811799052829798882993985169401782356438817646191225752716331877310398813815611639331663814495212840895580326106757873011570593654080847752500369909391818997328783687979570486764941103493727716808647350595487059365207338771511168999812392923500476630029339926769735574188030773971786313500988826879583093581552361184467812335501683502726851103804214149561651410344726628270080 * y ^ 11 + 621753610554516449101261435575062006616210678035563363700064549499419358733702774749206028692839077124120747881326412697628728895323615103767005442594758771322070235103268759928104611996675326758986480179047131353824901010796342719672055479829324885546336523662928171080404961016388130024771245031109842545971899420744760335678649588325887682497771633559602853052766151279630550904026615176919275338380559173458467947063202660247827651561027937893967577992977613142992374206688570115817207908558486835006782293205361930462704924127729779302461652969533361271440059125083479153534109546640692381882570111481754548550778518614359531821612415857158060312875543541395456215735152640 * y ^ 10 + 157544787656555486791365002186651546744247054654190000929944425845210945531346690339839533455785959648621608929466584977599897150767137912224839161817845226790045909685800833994144358624867229710349754955913930221411464400713974804198903371019835066959395742419662463696978160743176076236935413030356530013009988335058674975965727008370938161857061383026452666731586980000716148321106696917182370764534239241733837659183599394109589324254864462276156147284290197164924441484221408351682206440893494317745634385014276219382764873364219689254268401108235921753171716630047829178873507422596298088792799167892116776032754779882404328575835382796569477374346048761847949826085640926909617537276666224392364032 * y ^ 9 + 34546092583281704769950921213563927048898814918286597307071606925229275290452980521542093794299056389836341373410398363168540134046253215181263488276480022103096230630539541437529116391329610634565450721383748532941997876182889666674787786959167572110328298865666902362827755629369828863587213344398537861290822502384241256318228550750205717804489180570108493322524252482120766118243226363687017305738954017366094749255506212921317681177550080800880399977057688680048778216786187251309084686992451936222643311355574632693205791549611407210794834998902722821742459155296109669673150823169640788674278316531860087253266790001639580521231974889503594283033574186581969333951969386660655802826744308634710226030025359019210607728526336 * y ^ 8 + 6484117666914331405149098220258479860021615829692012135377786126980290265960438313009606331956680957903284323650707700783419496828932097874919025604994850637692853311725708799455783515114284204432321386047822892796238954475952483942016206206468782383098259803668110436442929209435597205299007190498611066611592192226295349514440540085730441388756680790895071761322613906501826774420529366842347199603213844423877811748959680732090528456110015802921670348911706271115603018415692033688475353772182218090914295171902599715793274470069765587570370355644950396938461654847592717805901418403087281310842715216592853829439786466729050188463448756823664013018997752011160515138065973410621434238772174427594648728674856582499611620230824526242550071874518407815168 * y ^ 7 + 1026872747131164417984043558633981543190103607859438779411479901824710815373470912725476702783982606490924330354354713566162160489328205004946318944187524118992467369824593328035463153873062129761750118525495204011677828883592190019858823731227672020181740125597443520882280467053555364432954080065802729695532010160739023647534026227740639969188941812396731488813019394413781379590323512106792872274472085889645426846713665926104250414683245164189387046208892402152526391492968459517974167934076019355374264871990407335106097657141974911918068816993668494411826436540212630219542609247044132381582021419666251305191625318564554550441045112411879099396342923273588890571984045967190539748819915333983288755094620283103158920370767503139914188410064599625847980679176138959825276865024 * y ^ 6 + 134584675713561161029894179246173790731985138377406791913093022729823585601153829771981949316292429597206807746725842300185507097917508444551018907686101415023977039264210902692953956924667904439642581839307800859728578481381444926272594140516176906373481364761702437297155035736954580156073498767648996867989244001371255869279917936221807606212391345917717021460716228550621107345816962336150205463718215246974076284577711223041996329803386125156658879721679478143131071209398558345052051133274462678071665659537448115597827367211782994441153641060254128785227080129755616149953497582233272526602135447564690210592859382546250233178795841356367708714490523360151813883119880156907649057722108641825593331253172181854013935698346580462676421316271996917268266431750125851831671153770732875297347041575318203392 * y ^ 5 + 14209215272462182118746755083674242279334934768077214181725308104171803671366826838890267192732221934839648955073567899970242430314840840725206669644295029856769971353765040228584986221371305065802954927618277922446983094310326418696592057751537337319148851767188840721472368327934329577242780045340435948453722956229394542497176085870421841648025789084987293484050751958450782765591629022220817269910772048252805936554073419764501784281234030159489994531993875796171588513962405746181127986644903658315756509232334931791381188721446794245563640104643320388682385929020076894884517830890641730234983235786607676502093313494232682481578197900853419305821935220930814595170003383754628693720024109509624109680909223967804731054426506367921864448008145780634111437017217323203568282925434870262590859398878146747614185397064935571552696704 * y ^ 4 + 1161432897920424797955236023915568369551705401338356051344243168310918465431472126765124317327164443688049088372190393388175765792703013737513869809555648445864291262117590094753726263572022172455776196226963331122607323794304182066470664503992716343161721117058255016819825628266428687620973062979253428345720192790063146761957142151245581066952228531941959828753133817792471480215257871445485298601045259728403718669038932946725209608066779070700956647201245548422031361164671462565203929189284107697046652702670819923137497568255477215701553062969838485001051696549759798917177037768428151214077654105177211109317857057612534961663021904302230941483100426640755167822299969373950960808139118189004797462197560405383370494061024856447301965647311602310937570566655855759233911479740822570310368856196343116348652602529280494300084384790580452303966814571924992 * y ^ 3 + 68974908292935815816966523082099007067133701278698075577539019623234582830875633503728863808901877580520798500334838481784935796924527557999455431653342196344507782457002223033230928452830982640468962096282020708175824355320556453924555253079209649094894309471693190411094410897308732942588780123531263294529073860614217924960215172264697361190509296983936302030765027673792235128747196314780123459024674153129793196358519988823330278515441117220886746748618988356874523569161310695702297276825772185807524802869053602789240626456765955887154517944826599439700789173717495651188545520300114589121978894987658624844842852443392578209860356798742110612615544431778300854100063987036016450234157255654339193776312044833280894571099326961939888642874053955769087830910673320973038833820064525239975192486657757259826173337084593513745986202435908609046317408695934047789841450966252872036196 * y ^ 2 + 2648091086384040788019234940890099800541230658977567881299753654005259880498191496738264256928371454693707006652803804899884077571001507826507743665377832868546701118431235076630498781636282865533508345254212962814628536167597993939184366813763732348437106181674128099267478903679471283015851135889214196446383459885262604853102768556750297630693254029988525819697161648532612584268086217528964350973954605629290900776706734894732356484969241471365303656665503070810086592324361339655192232265558663342763711584433112525556412434915505357660059739786893208689394975130433996623786647722666649381820074283400233447050572068484173475445330665666515690272258962892676108981768521496103446905890171577182947154781615859217285169150488421052030435478830593109969785618000003836997711495039926151126215845188320634639435326987949274013158470428446866837431891566245008132058283990583977761586170540465117856951436545128 * y + 49337794796369415137179303164051242963094833066859764295154047430172558944875636424660683207587809304499485272122880092219011429046710199918910803668167630783113141488848760089978903806828665047031209692474987677423709970438803701065013013961046454618393696836721696127897959307141551958857084294584866486322873577267518720565029781700064520148328175485562411670631529602348808018487712697664924970548503143314768237942649919473961509706366409479791265904429495970447559978931016437362669659952474727184627080818138653962652975725823441237063088006143796339683038174755486899222168809915012048631444302313749042590882849127452155188874437285117617216628499825720307958686961225148964088343713059230940822251199165106987460295438336579639543716543188246995857031528497594730303292852900805789688237278354976650551797598616696537762632632600823718923922265257926596489381912700581280298792678650743241490368441920422916163957820981287043499 := by
    have hIcc : Finset.Icc (1 : ℕ) 17 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17} := by decide
    rw [hIcc]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have hv_eq : v = 633469532714284427047962197 + y := by omega
    rw [hv_eq]
    dsimp only [P34Z]
    ring
  have hpos : 0 < (∏ j ∈ Finset.Icc (1 : ℕ) 17, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) -
      25 * 5 ^ 34 * P34Z v := by
    rw [hprod]
    positivity
  omega

private lemma negR34_s5_upper65 {v : ℤ} (hv : 633469532714284427047962197 ≤ v) :
    negR34_s5 (6 * v - 175) < 25 * 5 ^ 16 * (-R34Z v) := by
  set y := v - 633469532714284427047962197
  have hy0 : 0 ≤ y := by omega
  have hdiff : 25 * 5 ^ 16 * (-R34Z v) - negR34_s5 (6 * v - 175) =
      186955700867442589034807070616607117484851200 * y ^ 16 + 1894891847468326345443184088851105055574510638853338281802767644321382400 * y ^ 15 + 9002671898699008593434491633051609234789379670285223547596686247960945029144066194988212398668390400 * y ^ 14 + 26613619017294776700846372709638809613838181276088167869629247799215719384817773669136969536053560385100370416022732897954611200 * y ^ 13 + 54791479608845576071055119592039703756796158068265128074243374740112761374985335747572986355539628065715844737495974868806928111239852208274483785328537600 * y ^ 12 + 83300959162895161808438523668382897382923094257136276292772619934838861735608454541131241443825909671987998967847027934703490187828998987158263919720645548616836980161560882669568000 * y ^ 11 + 96742469405213294307461836371098935257967952852220769534448373076461271985641818921045018815826778904466594850746312199929116725869832910351614797338870099706261275276794587449264658933427159650493457967244800 * y ^ 10 + 87547724125352033193477005295610961869792691230506389948070135570909849446052636626546896384716355094784373656166558467582167687002636171936071390987128418034589390797735827287779811661417848294329909334457524157735019296461301935385600 * y ^ 9 + 62391167878371567489619288190619398376024314033832612090634264374891175702043899512530852128419663116374081693649720146224548873211188323389533505197285993728130134036843251410549525685941285991109584995190209579646289302857579094715588955026120603294274574316800 * y ^ 8 + 35131470187920452782765692098259438179468481538608416455793556199225799535802328924300288597715185940957606572228256279163902443410755637792372171349792454766807717693845823120741383872203679414436000846801205226231154077338645291910643483966520908851203835080526022902377135906496921446400 * y ^ 7 + 15578301202455448332440604249498063965343495484944168386918893819242404857229067423550694699790342321135278448727490910790198863864030749776555522896398713334292007615480784804790668607010119839506759102101632176972764499359324245397449653494985396799924576661099229616590107864311957384189076401171050645644873505600 * y ^ 6 + 5382752281746451666242436608048925870670474025272660024713655061579266824524169967917030479998047267060168105822375858350305831626662791871425511254370616857981185218777992901513074658024959964570879016352182236849132872186763518426068205819781158284480692050448818031611812175224489885877571416101210758575232850948643322405562793029236054400 * y ^ 5 + 1420753988597780420493163304035382249553194293691756207403488292904989131140855987469081624356273478000577416291450599925571313277971816665864562402934424061757834931922771373672928579222691481902293503272893041178658479441192244058924685861763086777066265349457004546033503801591701067566565801986414071660146228508862969552140223726206004239589559971532957826486069600 * y ^ 4 + 276924420079689768593919991144710157352721517452115912727302227253122202668689320496633995241453131795549186930114597729124034128479600926529680860800618392425325021086246639992165444504414153396865258701422404021801992821526920998336218236613290252667268704035217808369187177789547282360199476878898336964570014847745021958805276261026669289645791383281985515933525684219827597984693429492668800 * y ^ 3 + 37590682068226131674697685526512984412722549506430901377220008437777423078971012711333118009108964711245283206274788951253973146138028658307779013983168449300663268401339966399142499080877563479022734835174631699911166387706572209701791960580090228192815864234731293539165735861199713438545160272147060939640354639499360336169286862725320327414949384333993200473516472506730155348336648316090663556705002534392145025210525 * y ^ 2 + 3175006907222725134078150421382929293374927862620494347986714684026569226109939334468236845511205929823267436218216278539144340755573700550163896087115958639299471359410066683519578832447610754951466322688118639593407642618710297307060243556390453547171475168502348537717703867680533552725791283221593141676973065163772610401027114757303168275022558233078551468555565244910375738516757052054669921860237234727094014134396520128790803264190959050050 * y + 125704383867687818753001868087070870311133007217111784935668074209957149068093095984988139795208494422962592804445744493892387170854837281363682899530084738020337917080408224005912143854197759994254806056984622637009295398825677857303906363898094916622037546293739888535382338825573766812563276022188676633530469270023819271711728653686771152390667874970512835775299898529353489621632734767178932288544610728671727416863107654531018198083483952582001323867764068692901251925 := by
    have hv_eq : v = 633469532714284427047962197 + y := by omega
    rw [hv_eq]
    dsimp only [R34Z, negR34_s5]
    ring
  have hpos : 0 < 25 * 5 ^ 16 * (-R34Z v) - negR34_s5 (6 * v - 175) := by
    rw [hdiff]
    positivity
  omega

private lemma thresh_34_pos {v : ℤ} (hv : 633469532714284427047962197 ≤ v) :
    0 < 510 * (10 * Q34Z v - 510) + 24 * R34Z v := by
  set y := v - 633469532714284427047962197
  have hy0 : 0 ≤ y := by omega
  have heq : 510 * (10 * Q34Z v - 510) + 24 * R34Z v =
      167116800 * y ^ 17 + 1795161924837893274863494446071808000 * y ^ 16 + 9074557626970694919169570794415915567186098983139631212129484800 * y ^ 15 + 28669792694481144269678041735520943308144144580194759259954628256576296688520382542892498944 * y ^ 14 + 63404328329608628814868104992351191420846523608100348130098326112131277426795085635222887615082077927444449710950858752 * y ^ 13 + 104163550115443220568638030504746562073288575464425272118732790072885033887912452034041665868802104402476021449195402972234808698483676774389497856 * y ^ 12 + 131633516491035754354501837378724943000131443120206628681804301289229659250503830202833267868666184166103467568069698007647748856956945619778000606245359073553722554303848448 * y ^ 11 + 130701034233882258108616818818969186236030843869187799739808835838045800377001694995044085502912106972116725150250310095377598747298344292937743049561014330379225158312847327724182325750686376304889856 * y ^ 10 + 103229565572681825333520049748287470672310247776788995261532318750496095384120468554206883191359156951101577690356642675265745336647283948023461524563207578626418808717930748763574964669342405925509882538227575185986093365421056 * y ^ 9 + 65225334419496746004005190309628151164782543907619576733696815188564158122693183433778207717986276097762297728410531161953301496473967799553411279561222182027137413703810113697306348787649376570628813778396050672252766500493713083950493994432189833837568 * y ^ 8 + 32969749989346851428066856497706283771188607649262131110180147388126060151108812700460270519701361750985672559804874314557172208241689083809091287541776676503071702419441793561896609491125328594481927089838228313856880780924681173395654231538577043116464705979059857180868873270784 * y ^ 7 + 13256457507262348340994535228749427174111014840814647866307113444765749134353566720895708907723039577017085751693175468974705586657827343969990788241948215600801311520565076053533728881095496738478231619098109425198511439564896644198530293063982063892697449353092210608814071221278961914189919283663877661696 * y ^ 6 + 4187945985841731893155075920946367536233455047491451920781614212592245154550640425553634598389255359272528196228856515928930241373760765290825700781856836032560578439312720983379218421351966272652932578614268291272780782944779263871846314244985857431048806104669893624277411444853421182006902171049740411663190982325064396300374562432 * y ^ 5 + 1017720212891307740561717568373787388270067973339807572430678488956244989747261626813920627483027672649589270965953143951637928211513290716388093864539598461800393391054421725567417460924684333614993042453827913641778014199236212040398147216381603850664348917613854594404810416483366591550082459743756679876582450668087742859806318708475047708709820422666555776 * y ^ 4 + 183720707858253111950928890404683414993073223243519903887190334696242096954203784578981510638214066395421446676958009849137363195948509869534967154074879336489057830318173430097118145205684993703178885040250849737548700610682045111080363728156209181199077639768077476084797296302826618918944437931088913081862621480267486981428333983484139477653397829214766353359172930687555442354786368 * y ^ 3 + 23215760921895802350530166974696198606850905994764344562162899680284205499808081181313693366896245709298975242502421316110943704773508276927726018440067684491330022005754545015571416479996967811453895475331110718822669663959602642194092993412922529128378600765415093264469937833068702174912198678516427908912051803693744295451438113028542777111212661247470564111475506958655449611598213021190447718658060394774504 * y ^ 2 + 1833516405108175307555763254418576713845528231362783317108139507133020024538844114596763818886864996137312511917818803746492172999550626922765180271505698371473022665988929659637243599260769125315262983868289404092190862254952721871668985032192441546258580523879714733909397785944683376646556643183197171281916909610820883019709775572580656010707576523276472886499893447871456355391088394022849603595676811329479718422203497992996936306260 * y + 68143553174156619651512905467685024945295062681837570404299178232969669856179477835245993516682051052740173078378914783379975397623298764996397528900684168588025107098692048466222278565932038453612008149875682975800524920864727926846450175160808627720130129996360665168951888103130628379348590685321891225529412864884864838164402728162603318603585184825546500250111932525946279688113017671271121768324944011165162350929449284887217533037076685765434617998425435000 := by
    have hv_eq : v = 633469532714284427047962197 + y := by omega
    rw [hv_eq]
    dsimp only [Q34Z, R34Z]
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

private lemma asymp34_excl {m n : ℕ} (hmn : n < m) (hv_ge : (633469532714284427047962197 : ℤ) ≤ ((2 * n + 35 : ℕ) : ℤ))
    (hmid : P34 (2 * m + 35) = 25 * P34 (2 * n + 35)) : False := by
  set u : ℤ := ((2 * m + 35 : ℕ) : ℤ)
  set v : ℤ := ((2 * n + 35 : ℕ) : ℤ)
  have hv35 : 35 ≤ v := by omega
  have hvu : v < u := by omega
  have hPeq : P34Z u = 25 * P34Z v := by
    have hzm : (P34 (2 * m + 35) : ℤ) = P34Z u := P34_cast (by omega)
    have hzn : (P34 (2 * n + 35) : ℤ) = P34Z v := P34_cast (by omega)
    have hmidz : (P34 (2 * m + 35) : ℤ) = 25 * (P34 (2 * n + 35) : ℤ) := by exact_mod_cast hmid
    linarith only [hzm, hzn, hmidz]
  have hu65 : 5 * u < 6 * v := by
    by_contra hge
    have h65 : 6 * v ≤ 5 * u := by omega
    have hprod_le : (∏ j ∈ Finset.Icc (1 : ℕ) 17, ((6 * v) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2)) ≤
        ∏ j ∈ Finset.Icc (1 : ℕ) 17, ((5 * u) ^ 2 - 25 * (2 * (j : ℤ) - 1) ^ 2) := by
      refine finset_prod_le_prod_int ?_ ?_
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have h2j : 2 * (j : ℤ) - 1 ≤ 33 := by omega
        have h1 : 0 ≤ 2 * (j : ℤ) - 1 := by omega
        have hsq : (2 * (j : ℤ) - 1) ^ 2 ≤ 1089 := by nlinarith
        nlinarith
      · intro j _
        have hsq : (6 * v) ^ 2 ≤ (5 * u) ^ 2 := by nlinarith
        omega
    have hgt := P34Z_hom65_gt hv_ge
    rw [← P34Z_prod_scaled5 u] at hprod_le
    linarith only [hPeq, hgt, hprod_le]
  have hR_bound : 25 * R34Z v < R34Z u := by
    have hs5_lt : negR34_s5 (5 * u - 175) < negR34_s5 (6 * v - 175) :=
      negR34_s5_strictMono (by omega) (by omega)
    have hup65 := negR34_s5_upper65 hv_ge
    rw [← negR34_s5_eval u] at hs5_lt
    linarith only [hs5_lt, hup65]
  have hQu_lt_5Qv : Q34Z u < 5 * Q34Z v := by
    have hsq_eq : Q34Z u ^ 2 + R34Z u = 25 * Q34Z v ^ 2 + 25 * R34Z v := by
      linarith only [P34Z_eq u, P34Z_eq v, hPeq]
    have hsq_lt : Q34Z u ^ 2 < (5 * Q34Z v) ^ 2 := by linarith only [hsq_eq, hR_bound]
    have hQv_pos := Q34Z_pos hv35
    nlinarith only [hsq_lt, hQv_pos]
  obtain ⟨d, hd⟩ := Q34Z_diff_510_dvd ((m : ℤ) + 17) ((n : ℤ) + 17)
  have hu_eq : 2 * ((m : ℤ) + 17) + 1 = u := by dsimp [u]; ring
  have hv_eq : 2 * ((n : ℤ) + 17) + 1 = v := by dsimp [v]; ring
  rw [hu_eq, hv_eq] at hd
  have hd_pos : 1 ≤ d := by nlinarith only [hd, hQu_lt_5Qv]
  have hQu_le : Q34Z u ≤ 5 * Q34Z v - 510 := by nlinarith only [hd, hd_pos]
  have hQu_nonneg : 0 ≤ Q34Z u := le_of_lt (Q34Z_pos (by omega))
  have hsq_le : Q34Z u ^ 2 ≤ (5 * Q34Z v - 510) ^ 2 := by nlinarith only [hQu_le, hQu_nonneg]
  have hRu_lt : R34Z u < R34Z v := R34Z_lt_of_lt hv35 hvu
  have hsq_eq : Q34Z u ^ 2 + R34Z u = 25 * Q34Z v ^ 2 + 25 * R34Z v := by
    linarith only [P34Z_eq u, P34Z_eq v, hPeq]
  have hneg_t : 510 * (10 * Q34Z v - 510) + 24 * R34Z v < 0 := by
    linarith only [hsq_le, hRu_lt, hsq_eq]
  exact absurd (thresh_34_pos hv_ge) (not_lt.mpr (le_of_lt hneg_t))

/-! ## 4. Main Theorems -/

/-- No integers `m ≥ n + 34` satisfy `∏_{i=1}^{34} (m + i) = 25 * ∏_{i=1}^{34} (n + i)`. -/
theorem no_sol_twenty_five_thirty_four_Icc :
    ¬ ∃ (m n : ℕ), m ≥ n + 34 ∧
      (∏ i ∈ Finset.Icc 1 34, (m + i)) = 25 * (∏ i ∈ Finset.Icc 1 34, (n + i)) := by
  rintro ⟨m, n, hmn, heq⟩
  have hmid : P34 (2 * m + 35) = 25 * P34 (2 * n + 35) := by
    have hm := prod34_midpoint m
    have hn := prod34_midpoint n
    have hmul : 2 ^ 34 * (∏ i ∈ Finset.Icc 1 34, (m + i)) =
        25 * (2 ^ 34 * (∏ i ∈ Finset.Icc 1 34, (n + i))) := by
      calc 2 ^ 34 * (∏ i ∈ Finset.Icc 1 34, (m + i))
          = 2 ^ 34 * (25 * (∏ i ∈ Finset.Icc 1 34, (n + i))) := by rw [heq]
        _ = 25 * (2 ^ 34 * (∏ i ∈ Finset.Icc 1 34, (n + i))) := by ring
    linarith only [hm, hn, hmul]
  by_cases hn_base : n < 340
  · exact base34_excl n hn_base m hmid
  · by_cases hv_cut : ((2 * n + 35 : ℕ) : ℤ) < 633469532714284427047962197
    · exact checkChain_sound cf_chain34_ok (by omega) (by omega) hv_cut (by omega) hmid
    · exact asymp34_excl (by omega) (by omega) hmid

/-- Official `Finset.range 34` formulation matching Erdős #686 (`N = 25`, `k = 34`). -/
theorem no_sol_twenty_five_thirty_four :
    ¬ ∃ (m n : ℕ), m ≥ n + 34 ∧
      (∏ i ∈ Finset.range 34, (m + i + 1)) = 25 * (∏ i ∈ Finset.range 34, (n + i + 1)) := by
  rintro ⟨m, n, hmn, heq⟩
  rw [prod34_range_eq_Icc m, prod34_range_eq_Icc n] at heq
  exact no_sol_twenty_five_thirty_four_Icc ⟨m, n, hmn, heq⟩

private lemma prod34_pos (n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 34, (n + i) := by
  apply Nat.pos_of_ne_zero
  intro h0
  obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.mp h0
  rw [Finset.mem_Icc] at hi
  omega

/-- Full unrestricted length-34 exclusion (`m, n : ℕ`, no disjointness assumption needed). -/
theorem length_thirty_four (m n : ℕ) :
    (∏ i ∈ Finset.Icc 1 34, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 34, (n + i)) := by
  intro heq
  by_cases hmn : m ≥ n + 34
  · exact no_sol_twenty_five_thirty_four_Icc ⟨m, n, hmn, heq⟩
  · by_cases hn_base : n < 340
    · have hmid : P34 (2 * m + 35) = 25 * P34 (2 * n + 35) := by
        have hm := prod34_midpoint m
        have hn := prod34_midpoint n
        have hmul : 2 ^ 34 * (∏ i ∈ Finset.Icc 1 34, (m + i)) =
            25 * (2 ^ 34 * (∏ i ∈ Finset.Icc 1 34, (n + i))) := by
          calc 2 ^ 34 * (∏ i ∈ Finset.Icc 1 34, (m + i))
              = 2 ^ 34 * (25 * (∏ i ∈ Finset.Icc 1 34, (n + i))) := by rw [heq]
            _ = 25 * (2 ^ 34 * (∏ i ∈ Finset.Icc 1 34, (n + i))) := by ring
        linarith only [hm, hn, hmul]
      exact base34_excl n hn_base m hmid
    · have h_pt : ∀ i ∈ Finset.Icc 1 34, 341 * (m + i) ≤ 374 * (n + i) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        omega
      have hprod : ∏ i ∈ Finset.Icc 1 34, (341 * (m + i)) ≤
          ∏ i ∈ Finset.Icc 1 34, (374 * (n + i)) := finset_prod_le_prod_nat h_pt
      have hcard : (Finset.Icc 1 34).card = 34 := by simp [Nat.card_Icc]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard,
          Finset.prod_mul_distrib, Finset.prod_const, hcard, heq] at hprod
      have hP : 0 < ∏ i ∈ Finset.Icc 1 34, (n + i) := prod34_pos n
      have hpow : 374 ^ 34 < 341 ^ 34 * 25 := by norm_num
      nlinarith

/-- Direct interface to the `k = 34` case of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem no_ratio_twenty_five_thirty_four (m n : ℕ) :
    (25 : ℚ) ≠ (∏ i ∈ Finset.Icc 1 34, (m + i)) / (∏ i ∈ Finset.Icc 1 34, (n + i)) := by
  intro h
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 34, (n + i) := prod34_pos n
  have hd : ((∏ i ∈ Finset.Icc 1 34, (n + i) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hz := (eq_div_iff hd).mp h
  have hn : 25 * (∏ i ∈ Finset.Icc 1 34, (n + i)) = ∏ i ∈ Finset.Icc 1 34, (m + i) := by
    exact_mod_cast hz
  exact length_thirty_four m n hn.symm

/-- Bridge theorem discharging the `k = 34` branch of `Erdos686.erdos_686.variants.twenty_five`. -/
theorem erdos_686_variants_twenty_five_k34_bridge :
    ¬ ∃ (n : ℕ), ∃ m ≥ n + 34,
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 34, (m + i)) / (∏ i ∈ Finset.Icc 1 34, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  exact no_ratio_twenty_five_thirty_four m n h

end Contribution.Erdos686ThirtyFourTwentyFive
