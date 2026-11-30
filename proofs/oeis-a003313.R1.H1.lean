import OMAReductions.R_oeis_a003313_R1
import Mathlib
-- Step oeis-a003313.R1.H1: hypothesis H1 of reduction oeis-a003313.R1
-- Credit: @ehsanmok
-- Idea: track the bitmask of chain values at most 31 (sums above 31 never feed smaller values since
-- all terms are positive); enumerate reachable masks to depth 6 and kernel-check that n first
-- appears at depth at least floor(log2 n) + ceil(log2 v(n)).

namespace OMA.AA003313

open OMA.S_oeis_a003313

/-- Successor bitmask states (bit v set: value v at most 31 seen so far). -/
def stepM (m : ℕ) : List ℕ :=
  m :: (List.range 32).flatMap (fun a => (List.range 32).filterMap (fun b =>
    if a + b ≤ 31 && m.testBit a && m.testBit b then some (m ||| 2 ^ (a + b)) else none))

/-- Accumulating deduplication. -/
def dd : List ℕ → List ℕ → List ℕ
  | acc, [] => acc
  | acc, x :: xs => dd (if x ∈ acc then acc else x :: acc) xs

lemma mem_dd (x : ℕ) : ∀ (xs acc : List ℕ), x ∈ xs ∨ x ∈ acc → x ∈ dd acc xs := by
  intro xs
  induction xs with
  | nil => intro acc h; simpa [dd] using h
  | cons y ys ih =>
    intro acc h
    simp only [dd]
    apply ih
    by_cases hy : y ∈ acc
    · rw [if_pos hy]
      rcases h with h | h
      · rcases List.mem_cons.mp h with h | h
        · right; rw [h]; exact hy
        · left; exact h
      · right; exact h
    · rw [if_neg hy]
      rcases h with h | h
      · rcases List.mem_cons.mp h with h | h
        · right; rw [h]; exact List.mem_cons_self
        · left; exact h
      · right; exact List.mem_cons_of_mem _ h

/-- Reachable bitmask states at depth `i`. -/
def S : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => dd [] ((S k).flatMap stepM)

/-- Lower bound table. -/
def Bt : List ℕ := [0, 0, 1, 2, 2, 3, 3, 4, 3, 4, 4, 5, 4, 5, 5, 5, 4, 5, 5, 6, 5, 6, 6, 6, 5, 6, 6,
  6, 6, 6, 6, 7]

def Btf (v : ℕ) : ℕ := Bt.getD v 0

def good (r : ℕ) : Bool :=
  (S r).all (fun m => (List.range 32).all (fun v => !m.testBit v || decide (Btf v ≤ r)))

theorem chk0 : good 0 = true := by decide +kernel
theorem chk1 : good 1 = true := by decide +kernel
theorem chk2 : good 2 = true := by decide +kernel
theorem chk3 : good 3 = true := by decide +kernel
theorem chk4 : good 4 = true := by decide +kernel
theorem chk5 : good 5 = true := by decide +kernel
theorem chk6' : (S 5).all (fun m0 => (stepM m0).all (fun m =>
    (List.range 32).all (fun v => !m.testBit v || decide (Btf v ≤ 6)))) = true := by
  decide +kernel

lemma mem_dd_rev (x : ℕ) : ∀ (xs acc : List ℕ), x ∈ dd acc xs → x ∈ xs ∨ x ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc h; right; simpa [dd] using h
  | cons y ys ih =>
    intro acc h
    simp only [dd] at h
    rcases ih _ h with h | h
    · left; exact List.mem_cons_of_mem _ h
    · by_cases hy : y ∈ acc
      · rw [if_pos hy] at h; right; exact h
      · rw [if_neg hy] at h
        rcases List.mem_cons.mp h with h | h
        · left; rw [h]; exact List.mem_cons_self
        · right; exact h

theorem chk6 : good 6 = true := by
  unfold good
  rw [List.all_eq_true]
  intro m hm
  simp only [S] at hm
  rcases mem_dd_rev m _ [] hm with h | h
  · obtain ⟨m0, hm0, hm⟩ := List.mem_flatMap.mp h
    exact List.all_eq_true.mp (List.all_eq_true.mp chk6' m0 hm0) m hm
  · simp at h

lemma chk_spec (r : ℕ) (hr : r ≤ 6) (m : ℕ) (hm : m ∈ S r) (v : ℕ) (hv31 : v ≤ 31)
    (hv : m.testBit v = true) : Btf v ≤ r := by
  have hg : good r = true := by
    interval_cases r
    exacts [chk0, chk1, chk2, chk3, chk4, chk5, chk6]
  have h2 := List.all_eq_true.mp hg m hm
  have h3 := List.all_eq_true.mp h2 v (List.mem_range.mpr (by omega))
  rw [hv] at h3
  simpa using h3

lemma pos {n r : ℕ} {c : ℕ → ℕ} (h : IsAdditionChain n r c) :
    ∀ i, i ≤ r → 1 ≤ c i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => rw [h.1]
    | succ i =>
      obtain ⟨j, hj, k, hk, he⟩ := h.2.2 (i + 1) (by omega) hi
      have := ih j hj (by omega)
      rw [he]
      omega

lemma testBit_or_pow (m s v : ℕ) (h : m.testBit v = true ∨ v = s) :
    (m ||| 2 ^ s).testBit v = true := by
  rw [Nat.testBit_or]
  rcases h with h | h
  · rw [h]; rfl
  · rw [h, Nat.testBit_two_pow_self]; simp

lemma inv {n r : ℕ} {c : ℕ → ℕ} (h : IsAdditionChain n r c) :
    ∀ i, i ≤ r → ∃ m ∈ S i, ∀ j, j ≤ i → c j ≤ 31 → m.testBit (c j) = true := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨2, by simp [S], fun j hj _ => ?_⟩
    have : j = 0 := by omega
    subst this
    rw [h.1]
    decide
  | succ i ih =>
    intro hi
    obtain ⟨m, hm, hc⟩ := ih (by omega)
    by_cases hb : c (i + 1) ≤ 31
    · obtain ⟨j, hj, k, hk, he⟩ := h.2.2 (i + 1) (by omega) hi
      have pj := pos h j (by omega)
      have pk := pos h k (by omega)
      have hjm : m.testBit (c j) = true := hc j (by omega) (by omega)
      have hkm : m.testBit (c k) = true := hc k (by omega) (by omega)
      refine ⟨m ||| 2 ^ (c j + c k), ?_, ?_⟩
      · simp only [S]
        apply mem_dd
        left
        rw [List.mem_flatMap]
        refine ⟨m, hm, ?_⟩
        simp only [stepM, List.mem_cons, List.mem_flatMap, List.mem_filterMap]
        right
        refine ⟨c j, List.mem_range.mpr (by omega), c k, List.mem_range.mpr (by omega), ?_⟩
        have hle : c j + c k ≤ 31 := by omega
        simp [hle, hjm, hkm]
      · intro j' hj' hb'
        rcases Nat.lt_or_ge j' (i + 1) with h1 | h1
        · exact testBit_or_pow _ _ _ (Or.inl (hc j' (by omega) hb'))
        · have : j' = i + 1 := by omega
          subst this
          exact testBit_or_pow _ _ _ (Or.inr he)
    · refine ⟨m, ?_, ?_⟩
      · simp only [S]
        apply mem_dd
        left
        rw [List.mem_flatMap]
        exact ⟨m, hm, by simp [stepM]⟩
      · intro j' hj' hb'
        rcases Nat.lt_or_ge j' (i + 1) with h1 | h1
        · exact hc j' (by omega) hb'
        · have : j' = i + 1 := by omega
          subst this
          exact absurd hb' hb

end OMA.AA003313

open OMA.S_oeis_a003313 OMA.AA003313 in
theorem OMA.solution : OMA.R_oeis_a003313_R1.H1 := by
  intro n h1 h31 r c hc
  have hB : Nat.log 2 n + Nat.clog 2 (binaryWeight n) ≤ Btf n := by
    interval_cases n <;> norm_num [binaryWeight, Btf, Bt]
  have h7 : Btf n ≤ 7 := by
    interval_cases n <;> simp [Btf, Bt]
  by_cases hr : r ≤ 6
  · obtain ⟨m, hm, hcm⟩ := inv hc r le_rfl
    have hn : m.testBit (c r) = true := hcm r le_rfl (by rw [hc.2.1]; exact h31)
    rw [hc.2.1] at hn
    have := chk_spec r hr m hm n h31 hn
    omega
  · omega
