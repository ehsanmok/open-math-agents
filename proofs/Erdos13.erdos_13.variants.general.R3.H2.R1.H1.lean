import OMAReductions.R_Erdos13_erdos_13_variants_general_R3_H2_R1
import Mathlib.Tactic
-- Step Erdos13.erdos_13.variants.general.R3.H2.R1.H1: hypothesis H1 of reduction Erdos13.erdos_13.variants.general.R3.H2.R1
-- Credit: @ehsanmok
-- Keep the same natural constant C: (r+1) |A| <= N + C gives |A| <= N/(r+1) + C/(r+1) <= N/(r+1) + C.

open Finset

theorem OMA.solution : OMA.R_Erdos13_erdos_13_variants_general_R3_H2_R1.H1 := by
  intro h r hr
  obtain ⟨C, hC⟩ := h r hr
  refine ⟨(C : ℝ), fun N A hA hfree => ?_⟩
  have key := hC N A hA hfree
  have key' : ((r : ℝ) + 1) * (A.card : ℝ) ≤ (N : ℝ) + C := by exact_mod_cast key
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hle : (A.card : ℝ) ≤ ((N : ℝ) + C) / ((r : ℝ) + 1) := by
    rw [le_div_iff₀ hr1]; linarith
  have hsplit : ((N : ℝ) + C) / ((r : ℝ) + 1) = (N : ℝ) / ((r : ℝ) + 1) + (C : ℝ) / ((r : ℝ) + 1) := by
    rw [add_div]
  have hCdiv : (C : ℝ) / ((r : ℝ) + 1) ≤ C := by
    rw [div_le_iff₀ hr1]; nlinarith
  linarith
