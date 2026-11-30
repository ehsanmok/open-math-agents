import OMAReductions.R_oeis_a128666_R1
import Mathlib
-- Step oeis-a128666.R1.H1: hypothesis H1 of reduction oeis-a128666.R1
-- Credit: @ehsanmok
-- Explicit generalized Wilson primes for orders 1..7: 5, 2, 7, 10429, 5, 11, 17. Primality by norm_num and the
-- divisibility p^2 | (n-1)! (p-n)! - (-1)^n by kernel evaluation.

open OMA.S_oeis_a128666

theorem OMA.solution : OMA.R_oeis_a128666_R1.H1 := by
  intro n h1 h7
  interval_cases n
  · exact ⟨5, by norm_num, by norm_num, by rw [Int.dvd_iff_emod_eq_zero]; decide +kernel⟩
  · exact ⟨2, by norm_num, by norm_num, by rw [Int.dvd_iff_emod_eq_zero]; decide +kernel⟩
  · exact ⟨7, by norm_num, by norm_num, by rw [Int.dvd_iff_emod_eq_zero]; decide +kernel⟩
  · exact ⟨10429, by norm_num, by norm_num, by rw [Int.dvd_iff_emod_eq_zero]; decide +kernel⟩
  · exact ⟨5, by norm_num, by norm_num, by rw [Int.dvd_iff_emod_eq_zero]; decide +kernel⟩
  · exact ⟨11, by norm_num, by norm_num, by rw [Int.dvd_iff_emod_eq_zero]; decide +kernel⟩
  · exact ⟨17, by norm_num, by norm_num, by rw [Int.dvd_iff_emod_eq_zero]; decide +kernel⟩
