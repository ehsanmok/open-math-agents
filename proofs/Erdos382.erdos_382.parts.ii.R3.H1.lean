import OMAReductions.R_Erdos382_erdos_382_parts_ii_R3
-- Step Erdos382.erdos_382.parts.ii.R3.H1: hypothesis H1 of reduction Erdos382.erdos_382.parts.ii.R3
-- Credit: @ehsanmok
-- The pair (48, 50) satisfies the condition (48 * 49 * 50 = 2^5 * 3 * 5^2 * 7^2); this is the statement file's
-- largestPrimeRepeated_48_50, and 0 <= 50 - 48 trivially.

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R3.H1 :=
  ⟨48, 50, Erdos382.largestPrimeRepeated_48_50, Nat.zero_le _⟩
