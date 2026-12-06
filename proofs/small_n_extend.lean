import proofs.small_n_all_k
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extended Unconditional Small-`n` Exclusion (`0 ≤ n ≤ 500`) for All `k ≥ 2` (Erdős #686, `N = 25`)

Extends `proofs/small_n_all_k.lean` (`0 ≤ n ≤ 200`) unconditionally to **`0 ≤ n ≤ 500`**
for **every** block length `k ≥ 2` (both even and odd):
no `k ≥ 2`, `0 ≤ n ≤ 500`, and `m ≥ n + k` satisfy
  `∏ i ∈ Finset.Icc 1 k, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 k, (n + i)`.

## Proof Architecture
1. **Pure-Integer Upper Bound on `k` (`k_le_42_of_n_le_500`):**
   By `ratio_pow_le_25` from `small_n_all_k.lean`, `(n + 2 * k) ^ k ≤ 25 * (n + k) ^ k`.
   For `n ≤ 500` and `k ≥ 43`, `586 * (n + k) ≤ 543 * (n + 2 * k)` (since `43 * n ≤ 21500 ≤ 500 * k`),
   yielding `586 ^ k ≤ 25 * 543 ^ k`, contradicting `25 * 543 ^ k < 586 ^ k` (valid for all `k ≥ 43`).
   Hence **`2 ≤ k ≤ 42`** unconditionally.
2. **Hinted Linear-Bracket Reflective Checker (`checkPair500`, `checkNRange500`):**
   Uses an untrusted `⌊25^(1/k) * 10000⌋` lookup table to land within `≤ 3` steps of the exact
   bracket `blockProdFast m0 k < 25 * blockProdFast n k < blockProdFast (m0 + 1) k`, verified
   purely in the Lean kernel (`decide +kernel`) across `201 ≤ n ≤ 500`, `2 ≤ k ≤ 42` in 15 chunks.
3. **Combination with `small_n_all_k.lean`:**
   Combines `0 ≤ n ≤ 200` (`erdos686_small_n_200_excluded_all_k`) with `201 ≤ n ≤ 500` to obtain
   `erdos686_small_n_500_excluded_all_k`.
-/

namespace Contribution.Erdos686SmallNExtendTwentyFive

open Contribution.Erdos686SmallNAllKTwentyFive

/-! ## 1. Pure-Integer Upper Bound `k ≤ 42` for `n ≤ 500` -/

private lemma pow_586_gt_25_mul_543 {k : ℕ} (hk : 43 ≤ k) : 25 * 543 ^ k < 586 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have h1 : 25 * 543 ^ (k + 1) = 543 * (25 * 543 ^ k) := by rw [pow_succ]; ring
    have h2 : 586 ^ (k + 1) = 586 * 586 ^ k := by rw [pow_succ]; ring
    omega

/-- Unconditional upper bound `k ≤ 42` for every disjoint solution with `n ≤ 500`. -/
theorem k_le_42_of_n_le_500 {k m n : ℕ} (hmn : n + k ≤ m) (hn : n ≤ 500)
    (heq : blockProd m k = 25 * blockProd n k) : k ≤ 42 := by
  by_contra hgt
  have hk43 : 43 ≤ k := by omega
  have hrat : (n + 2 * k) ^ k ≤ 25 * (n + k) ^ k := ratio_pow_le_25 hmn heq
  have hlin : 586 * (n + k) ≤ 543 * (n + 2 * k) := by omega
  have hpow : (586 * (n + k)) ^ k ≤ (543 * (n + 2 * k)) ^ k := Nat.pow_le_pow_left hlin k
  rw [mul_pow, mul_pow] at hpow
  have hchain : 586 ^ k * (n + k) ^ k ≤ (25 * 543 ^ k) * (n + k) ^ k := by
    calc 586 ^ k * (n + k) ^ k
        ≤ 543 ^ k * (n + 2 * k) ^ k := hpow
      _ ≤ 543 ^ k * (25 * (n + k) ^ k) := Nat.mul_le_mul_left _ hrat
      _ = (25 * 543 ^ k) * (n + k) ^ k := by ring
  have hnk_pos : 0 < (n + k) ^ k := Nat.pow_pos (by omega)
  have hle : 586 ^ k ≤ 25 * 543 ^ k := Nat.le_of_mul_le_mul_right hchain hnk_pos
  have hlt : 25 * 543 ^ k < 586 ^ k := pow_586_gt_25_mul_543 hk43
  omega

/-! ## 2. Hinted Linear-Bracket Checker & Soundness -/

private lemma blockProd_mono' {x y : ℕ} (hxy : x ≤ y) (k : ℕ) :
    blockProd x k ≤ blockProd y k := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · cases k with
    | zero => simp [blockProd]
    | succ k => exact le_of_lt (blockProd_strictMono (Nat.succ_pos k) hlt)

private lemma blockProdFastAux_eq' (x k acc : ℕ) :
    blockProdFastAux x k acc = acc * blockProd x k := by
  induction k generalizing acc with
  | zero => simp [blockProdFastAux, blockProd]
  | succ k ih =>
    rw [blockProdFastAux, ih]
    unfold blockProd
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.prod_insert hnot]
    ring

private lemma blockProdFast_eq' (x k : ℕ) : blockProdFast x k = blockProd x k := by
  rw [blockProdFast, blockProdFastAux_eq', one_mul]

/-- Untrusted `⌊25^(1/k) * 10000⌋` hint for `k ∈ [2, 42]`. -/
def ratioHint : ℕ → ℕ
  | 2 => 50000 | 3 => 29240 | 4 => 22360 | 5 => 19036 | 6 => 17099
  | 7 => 15838 | 8 => 14953 | 9 => 14299 | 10 => 13797 | 11 => 13399
  | 12 => 13076 | 13 => 12809 | 14 => 12584 | 15 => 12393 | 16 => 12228
  | 17 => 12084 | 18 => 11958 | 19 => 11846 | 20 => 11746 | 21 => 11656
  | 22 => 11575 | 23 => 11502 | 24 => 11435 | 25 => 11374 | 26 => 11317
  | 27 => 11266 | 28 => 11218 | 29 => 11173 | 30 => 11132 | 31 => 11094
  | 32 => 11058 | 33 => 11024 | 34 => 10992 | 35 => 10963 | 36 => 10935
  | 37 => 10908 | 38 => 10883 | 39 => 10860 | 40 => 10837 | 41 => 10816
  | 42 => 10796 | _ => 10000

/-- Advance `m` by 1 while `blockProdFast (m + 1) k ≤ rhs`. -/
def advanceLinear (rhs k : ℕ) : ℕ → ℕ → ℕ
  | m, 0 => m
  | m, fuel + 1 =>
    if blockProdFast (m + 1) k ≤ rhs then advanceLinear rhs k (m + 1) fuel else m

/-- Executable boolean exclusion check for `(n, k)` using the linear hint. -/
def checkPair500 (n k : ℕ) : Bool :=
  let rhs := 25 * blockProdFast n k
  if rhs < blockProdFast (n + k) k then
    true
  else
    let mStart := max (n + k) (((2 * n + k + 1) * ratioHint k) / 20000 - (k + 1) / 2 - 2)
    let m0 := advanceLinear rhs k mStart 4
    decide (blockProdFast m0 k < rhs ∧ rhs < blockProdFast (m0 + 1) k)

/-- Soundness of `checkPair500`. -/
theorem checkPair500_sound {n k : ℕ} (hchk : checkPair500 n k = true) :
    ∀ m : ℕ, n + k ≤ m → blockProd m k ≠ 25 * blockProd n k := by
  intro m hmn heq
  unfold checkPair500 at hchk
  dsimp only at hchk
  split_ifs at hchk with htriv
  · rw [blockProdFast_eq', blockProdFast_eq'] at htriv
    have hle : blockProd (n + k) k ≤ blockProd m k := blockProd_mono' hmn k
    omega
  · rw [decide_eq_true_eq] at hchk
    rcases hchk with ⟨hlo, hhi⟩
    set m0 := advanceLinear (25 * blockProdFast n k) k
      (max (n + k) (((2 * n + k + 1) * ratioHint k) / 20000 - (k + 1) / 2 - 2)) 4
    rw [blockProdFast_eq' m0 k, blockProdFast_eq' n k] at hlo
    rw [blockProdFast_eq' (m0 + 1) k, blockProdFast_eq' n k] at hhi
    rcases le_or_gt m m0 with hle | hgt
    · have hm : blockProd m k ≤ blockProd m0 k := blockProd_mono' hle k
      omega
    · have hm : blockProd (m0 + 1) k ≤ blockProd m k := blockProd_mono' hgt k
      omega

def checkKRange500 (n kLo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkPair500 n kLo && checkKRange500 n (kLo + 1) len

private lemma checkKRange500_sound {n kLo len : ℕ} (hchk : checkKRange500 n kLo len = true) :
    ∀ k : ℕ, kLo ≤ k → k < kLo + len → checkPair500 n k = true := by
  induction len generalizing kLo with
  | zero => intro k h1 h2; omega
  | succ len ih =>
    intro k h1 h2
    simp only [checkKRange500, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact hchk.1
    · exact ih hchk.2 k (by omega) (by omega)

/-- Checks all `n ∈ [nLo, nLo + nLen - 1]` and all `k ∈ [2, 42]`. -/
def checkNRange500 (nLo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkKRange500 nLo 2 41 && checkNRange500 (nLo + 1) len

private lemma checkNRange500_sound {nLo len : ℕ} (hchk : checkNRange500 nLo len = true) :
    ∀ n k : ℕ, nLo ≤ n → n < nLo + len → 2 ≤ k → k ≤ 42 → checkPair500 n k = true := by
  induction len generalizing nLo with
  | zero => intro n _ h1 h2; omega
  | succ len ih =>
    intro n k h1 h2 hk1 hk2
    simp only [checkNRange500, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact checkKRange500_sound hchk.1 k hk1 (by omega)
    · exact ih hchk.2 n k (by omega) (by omega) hk1 hk2

/-! ## 3. Chunked Kernel-Verified Exclusion for `201 ≤ n ≤ 500`, `2 ≤ k ≤ 42` -/

private lemma check500_chunk_0 : checkNRange500 201 20 = true := by decide +kernel
private lemma check500_chunk_1 : checkNRange500 221 20 = true := by decide +kernel
private lemma check500_chunk_2 : checkNRange500 241 20 = true := by decide +kernel
private lemma check500_chunk_3 : checkNRange500 261 20 = true := by decide +kernel
private lemma check500_chunk_4 : checkNRange500 281 20 = true := by decide +kernel
private lemma check500_chunk_5 : checkNRange500 301 20 = true := by decide +kernel
private lemma check500_chunk_6 : checkNRange500 321 20 = true := by decide +kernel
private lemma check500_chunk_7 : checkNRange500 341 20 = true := by decide +kernel
private lemma check500_chunk_8 : checkNRange500 361 20 = true := by decide +kernel
private lemma check500_chunk_9 : checkNRange500 381 20 = true := by decide +kernel
private lemma check500_chunk_10 : checkNRange500 401 20 = true := by decide +kernel
private lemma check500_chunk_11 : checkNRange500 421 20 = true := by decide +kernel
private lemma check500_chunk_12 : checkNRange500 441 20 = true := by decide +kernel
private lemma check500_chunk_13 : checkNRange500 461 20 = true := by decide +kernel
private lemma check500_chunk_14 : checkNRange500 481 20 = true := by decide +kernel

private lemma checkPair500_all {n k : ℕ} (hn1 : 201 ≤ n) (hn2 : n ≤ 500)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 42) : checkPair500 n k = true := by
  by_cases h0 : n < 221
  · exact checkNRange500_sound check500_chunk_0 n k hn1 h0 hk1 hk2
  by_cases h1 : n < 241
  · exact checkNRange500_sound check500_chunk_1 n k (by omega) h1 hk1 hk2
  by_cases h2 : n < 261
  · exact checkNRange500_sound check500_chunk_2 n k (by omega) h2 hk1 hk2
  by_cases h3 : n < 281
  · exact checkNRange500_sound check500_chunk_3 n k (by omega) h3 hk1 hk2
  by_cases h4 : n < 301
  · exact checkNRange500_sound check500_chunk_4 n k (by omega) h4 hk1 hk2
  by_cases h5 : n < 321
  · exact checkNRange500_sound check500_chunk_5 n k (by omega) h5 hk1 hk2
  by_cases h6 : n < 341
  · exact checkNRange500_sound check500_chunk_6 n k (by omega) h6 hk1 hk2
  by_cases h7 : n < 361
  · exact checkNRange500_sound check500_chunk_7 n k (by omega) h7 hk1 hk2
  by_cases h8 : n < 381
  · exact checkNRange500_sound check500_chunk_8 n k (by omega) h8 hk1 hk2
  by_cases h9 : n < 401
  · exact checkNRange500_sound check500_chunk_9 n k (by omega) h9 hk1 hk2
  by_cases h10 : n < 421
  · exact checkNRange500_sound check500_chunk_10 n k (by omega) h10 hk1 hk2
  by_cases h11 : n < 441
  · exact checkNRange500_sound check500_chunk_11 n k (by omega) h11 hk1 hk2
  by_cases h12 : n < 461
  · exact checkNRange500_sound check500_chunk_12 n k (by omega) h12 hk1 hk2
  by_cases h13 : n < 481
  · exact checkNRange500_sound check500_chunk_13 n k (by omega) h13 hk1 hk2
  exact checkNRange500_sound check500_chunk_14 n k (by omega) (by omega) hk1 hk2

/-! ## 4. Main Theorem -/

/-- **Extended Unconditional Small-`n` Exclusion (`0 ≤ n ≤ 500`) for All `k ≥ 2` (Even and Odd)**:
There are no `k ≥ 2`, `n ≤ 500`, and `m ≥ n + k` such that
`∏_{i=1}^k (m + i) = 25 * ∏_{i=1}^k (n + i)`. -/
theorem erdos686_small_n_500_excluded_all_k {k m n : ℕ}
    (hk : 2 ≤ k) (hmn : n + k ≤ m) (hn : n ≤ 500) :
    (∏ i ∈ Finset.Icc 1 k, (m + i)) ≠ 25 * (∏ i ∈ Finset.Icc 1 k, (n + i)) := by
  by_cases hn200 : n ≤ 200
  · exact erdos686_small_n_200_excluded_all_k hk hmn hn200
  · intro heq
    change blockProd m k = 25 * blockProd n k at heq
    have hk42 : k ≤ 42 := k_le_42_of_n_le_500 hmn hn heq
    have hchk : checkPair500 n k = true := checkPair500_all (by omega) hn hk hk42
    exact checkPair500_sound hchk m hmn heq

end Contribution.Erdos686SmallNExtendTwentyFive
