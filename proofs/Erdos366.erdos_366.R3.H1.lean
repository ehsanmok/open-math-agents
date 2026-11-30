import OMAReductions.R_Erdos366_erdos_366_R3
import Mathlib.Tactic
-- Step Erdos366.erdos_366.R3.H1: hypothesis H1 of reduction Erdos366.erdos_366.R3
-- Credit: @ehsanmok
-- A prime p dividing A^3 X^2 divides A or X, so p^2 divides A^3 X^2. A prime p dividing B^3 Y^2 divides B (then
-- p^3 | B^3) or else divides Y but not B; then B^2 Y being 2-full gives p^2 | B^2 Y, coprimality with B^2 gives
-- p^2 | Y, hence p^4 | Y^2 and p^3 | B^3 Y^2.

theorem OMA.solution : OMA.R_Erdos366_erdos_366_R3.H1 := by
  intro A B X Y hA hB hX hY hfull
  constructor
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    rcases (Nat.Prime.dvd_mul hpp).mp hd with h | h
    · have hpA := hpp.dvd_of_dvd_pow h
      exact Dvd.dvd.mul_right (dvd_trans (pow_dvd_pow_of_dvd hpA 2) (pow_dvd_pow A (by norm_num))) _
    · have hpX := hpp.dvd_of_dvd_pow h
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hpX 2) _
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    rcases (Nat.Prime.dvd_mul hpp).mp hd with h | h
    · have hpB := hpp.dvd_of_dvd_pow h
      exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hpB 3) _
    · have hpY := hpp.dvd_of_dvd_pow h
      by_cases hpB : p ∣ B
      · exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hpB 3) _
      · have hmem : p ∈ (B ^ 2 * Y).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpp, dvd_mul_of_dvd_right hpY _, (Nat.mul_pos (pow_pos hB 2) hY).ne'⟩
        have h2 := hfull p hmem
        have hcop : Nat.Coprime (p ^ 2) (B ^ 2) :=
          Nat.Coprime.pow 2 2 ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpB)
        have hY2 : p ^ 2 ∣ Y := hcop.dvd_of_dvd_mul_left h2
        have h4 : p ^ 4 ∣ Y ^ 2 := by
          have := pow_dvd_pow_of_dvd hY2 2
          rwa [← pow_mul] at this
        exact Dvd.dvd.mul_left (dvd_trans (pow_dvd_pow p (by norm_num)) h4) _
