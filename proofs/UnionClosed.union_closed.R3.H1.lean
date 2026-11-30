import OMAReductions.R_UnionClosed_union_closed_R3
-- Step UnionClosed.union_closed.R3.H1: hypothesis H1 of reduction UnionClosed.union_closed.R3
-- Credit: @ehsanmok
-- The reduction file already proves H1 as two_point_cover (by Lamb-Stephen); this step records that proof.

theorem OMA.solution : OMA.R_UnionClosed_union_closed_R3.H1 :=
  OMA.R_UnionClosed_union_closed_R3.two_point_cover
