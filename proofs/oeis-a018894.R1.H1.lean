import OMAReductions.R_oeis_a018894_R1
import Mathlib
-- Step oeis-a018894.R1.H1: hypothesis H1 of reduction oeis-a018894.R1
-- Credit: @ehsanmok
-- Idea: records up to 300 are 1,2,4,6,12,24,30,60,120,180,210; every other t is ruled out by
-- comparing with the previous record (kernel-computed sigma and totient), and each record has
-- an explicit prime p with t / p a record (checked by decide +kernel).

open OMA.S_oeis_a018894

namespace OMA.AA018894

lemma ratio_lt_iff {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ratio j < ratio k ↔ ArithmeticFunction.sigma 1 j * Nat.totient k <
      ArithmeticFunction.sigma 1 k * Nat.totient j := by
  unfold ratio
  have h1 : (0 : ℚ) < (Nat.totient j : ℚ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have h2 : (0 : ℚ) < (Nat.totient k : ℚ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  rw [div_lt_div_iff₀ h1 h2]
  norm_cast

/-- Strict comparison of ratios, cross-multiplied. -/
def ltB (j k : ℕ) : Bool :=
  decide (ArithmeticFunction.sigma 1 j * Nat.totient k < ArithmeticFunction.sigma 1 k * Nat.totient j)

/-- Record test. -/
def recB (k : ℕ) : Bool := (List.range' 1 (k - 1)).all (fun j => ltB j k)

lemma isRecord_of_recB {k : ℕ} (hk : 1 ≤ k) (h : recB k = true) : IsRecord k := by
  refine ⟨hk, fun j hj hjk => ?_⟩
  have hm : j ∈ List.range' 1 (k - 1) := by rw [List.mem_range'_1]; omega
  have := List.all_eq_true.mp h j hm
  rw [ratio_lt_iff hj hk]
  simpa [ltB] using this

/-- The records up to 300. -/
def R : List ℕ := [1, 2, 4, 6, 12, 24, 30, 60, 120, 180, 210]

/-- Largest record below t. -/
def prevRec (t : ℕ) : ℕ := (R.filter (fun r => decide (r < t))).foldl max 0

/-- Non-record certificate: an earlier index with ratio at least as large. -/
def nonRecB (t : ℕ) : Bool :=
  decide (1 ≤ prevRec t) && decide (prevRec t < t) &&
    decide (ArithmeticFunction.sigma 1 t * Nat.totient (prevRec t) ≤
      ArithmeticFunction.sigma 1 (prevRec t) * Nat.totient t)

lemma not_isRecord_of_nonRecB {t : ℕ} (ht : 1 ≤ t) (h : nonRecB t = true) : ¬ IsRecord t := by
  intro hr
  simp only [nonRecB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have := hr.2 _ h1 h2
  rw [ratio_lt_iff h1 ht] at this
  omega

theorem check : (List.range' 2 299).all (fun t => decide (t ∈ R) || nonRecB t) = true := by
  decide +kernel

theorem rec1 : IsRecord 1 := isRecord_of_recB (by norm_num) (by decide +kernel)
theorem rec2 : IsRecord 2 := isRecord_of_recB (by norm_num) (by decide +kernel)
theorem rec6 : IsRecord 6 := isRecord_of_recB (by norm_num) (by decide +kernel)
theorem rec12 : IsRecord 12 := isRecord_of_recB (by norm_num) (by decide +kernel)
theorem rec30 : IsRecord 30 := isRecord_of_recB (by norm_num) (by decide +kernel)
theorem rec60 : IsRecord 60 := isRecord_of_recB (by norm_num) (by decide +kernel)

end OMA.AA018894

open OMA.AA018894 in
theorem OMA.solution : OMA.R_oeis_a018894_R1.H1 := by
  intro t h300 hrec h1
  have hc := List.all_eq_true.mp check t (by rw [List.mem_range'_1]; omega)
  have hmem : t ∈ R := by
    by_contra hn
    have hn' : nonRecB t = true := by simpa [hn] using hc
    exact not_isRecord_of_nonRecB (by omega) hn' hrec
  simp only [R, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact ⟨2, Nat.prime_two, by norm_num, by show IsRecord 1; exact rec1⟩
  · exact ⟨2, Nat.prime_two, by norm_num, by show IsRecord 2; exact rec2⟩
  · exact ⟨3, Nat.prime_three, by norm_num, by show IsRecord 2; exact rec2⟩
  · exact ⟨2, Nat.prime_two, by norm_num, by show IsRecord 6; exact rec6⟩
  · exact ⟨2, Nat.prime_two, by norm_num, by show IsRecord 12; exact rec12⟩
  · exact ⟨5, by norm_num, by norm_num, by show IsRecord 6; exact rec6⟩
  · exact ⟨2, Nat.prime_two, by norm_num, by show IsRecord 30; exact rec30⟩
  · exact ⟨2, Nat.prime_two, by norm_num, by show IsRecord 60; exact rec60⟩
  · exact ⟨3, Nat.prime_three, by norm_num, by show IsRecord 60; exact rec60⟩
  · exact ⟨7, by norm_num, by norm_num, by show IsRecord 30; exact rec30⟩

