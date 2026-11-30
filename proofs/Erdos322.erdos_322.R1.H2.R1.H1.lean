import OMAReductions.R_Erdos322_erdos_322_R1_H2_R1
import Mathlib.Tactic
-- Step Erdos322.erdos_322.R1.H2.R1.H1: hypothesis H1 of reduction Erdos322.erdos_322.R1.H2.R1
-- Credit: @ehsanmok
-- Take c = 1/m. Whenever n < R^m (R the representation count) we get n^(1/m) < (R^m)^(1/m) = R, and the
-- hypothesis provides such n above every bound, so the set is infinite.

open Erdos322

theorem OMA.solution : OMA.R_Erdos322_erdos_322_R1_H2_R1.H1 := by
  intro h k hk
  obtain ⟨m, hm, hinf⟩ := h k hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨1 / (m : ℝ), one_div_pos.mpr hm', ?_⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hNn, hn⟩ := hinf (N + 1)
  refine ⟨n, ?_, by omega⟩
  show (n : ℝ) ^ (1 / (m : ℝ)) < (representationCount k n : ℝ)
  have hn' : (n : ℝ) < (representationCount k n : ℝ) ^ m := by exact_mod_cast hn
  calc (n : ℝ) ^ (1 / (m : ℝ)) < ((representationCount k n : ℝ) ^ m) ^ (1 / (m : ℝ)) :=
        Real.rpow_lt_rpow (Nat.cast_nonneg _) hn' (one_div_pos.mpr hm')
    _ = (representationCount k n : ℝ) := by
        rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)]
