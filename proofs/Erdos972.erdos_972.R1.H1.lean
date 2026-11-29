import OMAReductions.R_Erdos972_erdos_972_R1
import Mathlib

-- Step Erdos972.erdos_972.R1.H1: hypothesis H1 of reduction Erdos972.erdos_972.R1
-- Credit: @ehsanmok
theorem OMA.solution : OMA.R_Erdos972_erdos_972_R1.H1 := by
  unfold OMA.R_Erdos972_erdos_972_R1.H1
  intro h α hα hirr
  have hne : ∀ (a : ℤ) (b : ℕ), 1 ≤ b → α * (b : ℝ) ≠ (a : ℝ) := by
    intro a b hb
    exact (hirr.mul_natCast (by omega)).ne_int a
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨p, hNp, hp, q, hq, h1, h2⟩ := h α hα hne (n + 1)
  refine ⟨p, ⟨hp, ?_⟩, by omega⟩
  have : ⌊α * (p : ℝ)⌋₊ = q := by
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨h1, h2⟩
  rw [this]; exact hq
