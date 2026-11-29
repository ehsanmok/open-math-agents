import OMAReductions.R_oeis_a063897_R1
import Mathlib.Tactic
-- Step oeis-a063897.R1.H1: hypothesis H1 of reduction oeis-a063897.R1
-- Credit: @ehsanmok
-- k = 65704 works for every n <= 4: k - F_j for j = 0..4 is 65701, 65699, 65687, 65447, 167, all prime.

open OMA.S_oeis_a063897

theorem OMA.solution : OMA.R_oeis_a063897_R1.H1 := by
  intro n hn
  refine ⟨65704, fun j hj => ?_⟩
  have hj4 : j ≤ 4 := le_trans hj hn
  interval_cases j <;> simp only [F] <;> norm_num
