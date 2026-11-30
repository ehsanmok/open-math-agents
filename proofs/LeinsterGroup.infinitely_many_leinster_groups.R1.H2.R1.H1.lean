import OMAReductions.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1
import Mathlib.Tactic
-- Step LeinsterGroup.infinitely_many_leinster_groups.R1.H2.R1.H1: hypothesis H1 of reduction LeinsterGroup.infinitely_many_leinster_groups.R1.H2.R1
-- Credit: @ehsanmok
-- For any bound a the hypothesis gives p > a with 2^p - 1 prime, so the set is unbounded and hence infinite
-- (Set.infinite_of_forall_exists_gt).

theorem OMA.solution : OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p, hp, -, -, hm⟩ := h a
  exact ⟨p, hm, hp⟩
