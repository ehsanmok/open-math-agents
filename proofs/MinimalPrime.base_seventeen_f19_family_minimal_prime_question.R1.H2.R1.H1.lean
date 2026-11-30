import OMAReductions.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1_H2_R1
import Mathlib.Tactic
-- Step MinimalPrime.base_seventeen_f19_family_minimal_prime_question.R1.H2.R1.H1: hypothesis H1 of reduction MinimalPrime.base_seventeen_f19_family_minimal_prime_question.R1.H2.R1
-- Credit: @ehsanmok
-- With S = sum of 17^i for i < m we have 17^m = 16 S + 1, so 256 * 17^m + 9 S = 4105 S + 256 and
-- (4105 * 17^m - 9) / 16 = (16 * (4105 S + 256)) / 16 = 4105 S + 256: the two numbers are equal for the same t.

namespace OMA.AMinPrime17

theorem geom (m : ℕ) : 16 * (∑ i ∈ Finset.range m, 17 ^ i) + 1 = 17 ^ m := by
  induction m with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem key (m : ℕ) :
    (4105 * 17 ^ m - 9) / 16 = 256 * 17 ^ m + 9 * ∑ i ∈ Finset.range m, 17 ^ i := by
  have h := geom m
  set S := ∑ i ∈ Finset.range m, 17 ^ i
  rw [← h]
  have : 4105 * (16 * S + 1) - 9 = 16 * (256 * (16 * S + 1) + 9 * S) := by omega
  rw [this, Nat.mul_div_cancel_left _ (by norm_num)]

end OMA.AMinPrime17

theorem OMA.solution : OMA.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1_H2_R1.H1 := by
  rintro ⟨t, ht⟩
  exact ⟨t, by rw [OMA.AMinPrime17.key]; exact ht⟩
