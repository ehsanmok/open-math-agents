import OMAReductions.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2_H2_R1
import Mathlib.Tactic
-- Step EswarathasanLevineConjecture.eswarathasan_levine_harmonic_conjecture.R2.H2.R1.H1: hypothesis H1 of reduction EswarathasanLevineConjecture.eswarathasan_levine_harmonic_conjecture.R2.H2.R1
-- Credit: @ehsanmok
-- Every prime p in range is > 3, so p is not divisible by 2 or 3, i.e. p % 6 is 1 or 5. The hypothesis then gives
-- k with no n in [p^k, p^(k+1)) having p dividing the numerator of H_n, which is exactly the conclusion.

open EswarathasanLevineConjecture

theorem OMA.solution :
    OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2_H2_R1.H1 := by
  intro h p hp hbig
  have hp3 : 3 < p := by omega
  have h2 : ¬ 2 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 2 hd with h' | h' <;> omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
  have h6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  obtain ⟨k, -, hk⟩ := h p hp h6 hbig
  exact ⟨k, fun n hn hrange => hk n (Finset.mem_Ico.mpr hrange) hn.2⟩
