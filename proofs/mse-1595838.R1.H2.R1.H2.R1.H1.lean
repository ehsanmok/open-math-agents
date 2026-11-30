import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1
import Mathlib.Tactic
-- Step mse-1595838.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mse-1595838.R1.H2.R1.H2.R1
-- Credit: @ehsanmok
-- Put k = m - n. Since n < m <= 2n and n does not divide m (so m /= 2n), 1 <= k < n, and the hypothesis gives
-- phi(F n) /= phi(F (n + k)) = phi(F m).

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R1_H2_R1.H1 := by
  intro h n m hn hnm hm2 hdvd
  have hm2' : m ≠ 2 * n := fun he => hdvd (he ▸ Dvd.intro_left 2 rfl)
  have hk := h n (m - n) hn (by omega) (by omega)
  rwa [show n + (m - n) = m by omega] at hk
