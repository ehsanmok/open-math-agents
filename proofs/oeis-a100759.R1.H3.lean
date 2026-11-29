import OMAReductions.R_oeis_a100759_R1

-- Step oeis-a100759.R1.H3: hypothesis H3 of reduction oeis-a100759.R1
-- Credit: @ehsanmok

open OMA.S_oeis_a100759

theorem OMA.solution : OMA.R_oeis_a100759_R1.H3 := by
  intro k m hkm
  induction m, hkm using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih =>
    rw [seqList]
    exact ih.trans (List.prefix_append _ _)
