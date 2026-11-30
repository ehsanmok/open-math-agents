import OMAReductions.R_oeis_a073918_R1
import Mathlib
-- Step oeis-a073918.R1.H2: hypothesis H2 of reduction oeis-a073918.R1
-- Credit: @ehsanmok
-- Idea: Chebyshev bound pi(x) <= (log 4 + 1) x / log x (Mathlib) gives pi(m) (2C+2) <= m for
-- large m; with pi(p_n) >= n this forces p_n >= (2C+2) n > C n.

namespace OMA.AA073918

/-- Chebyshev: eventually `π(m) * (2C+2) ≤ m`. -/
theorem pi_small (C : ℕ) : ∃ M : ℕ, ∀ m ≥ M, (Nat.primeCounting m : ℝ) * (2 * C + 2) ≤ m := by
  have h1 := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have h2 := Real.tendsto_log_atTop.eventually_ge_atTop ((Real.log 4 + 1) * (2 * C + 2))
  have h3 := h1.and (h2.and (Filter.eventually_gt_atTop (1 : ℝ)))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually h3)
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨ha, hb, hc⟩ := hM m hm
  rw [Nat.floor_natCast] at ha
  have hlog : 0 < Real.log m := Real.log_pos hc
  rw [le_div_iff₀ hlog] at ha
  have hL : 0 < Real.log 4 + 1 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hπ : (0 : ℝ) ≤ Nat.primeCounting m := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h4 : (Nat.primeCounting m : ℝ) * ((Real.log 4 + 1) * (2 * C + 2)) ≤
      (Nat.primeCounting m : ℝ) * Real.log m := mul_le_mul_of_nonneg_left hb hπ
  have h5 : (Real.log 4 + 1) * ((Nat.primeCounting m : ℝ) * (2 * C + 2)) ≤
      (Real.log 4 + 1) * m := by nlinarith
  exact le_of_mul_le_mul_left h5 hL

theorem h2 : OMA.R_oeis_a073918_R1.H2 := by
  intro C
  obtain ⟨M, hM⟩ := pi_small C
  refine ⟨M, fun n hn => ?_⟩
  have hp : M ≤ Nat.nth Nat.Prime n := by
    have := Nat.add_two_le_nth_prime n
    omega
  have h := hM _ hp
  have hcount : n ≤ Nat.primeCounting (Nat.nth Nat.Prime n) := by
    calc n = Nat.primeCounting' (Nat.nth Nat.Prime n) := (Nat.primeCounting'_nth_eq n).symm
      _ ≤ Nat.primeCounting' (Nat.nth Nat.Prime n + 1) :=
          Nat.monotone_primeCounting' (Nat.le_succ _)
      _ = Nat.primeCounting (Nat.nth Nat.Prime n) :=
          (Nat.primeCounting_eq_primeCounting'_succ _).symm
  have hr : (n : ℝ) * (2 * C + 2) ≤ Nat.nth Nat.Prime n := by
    refine le_trans ?_ h
    gcongr
  have hn' : n * (2 * C + 2) ≤ Nat.nth Nat.Prime n := by exact_mod_cast hr
  nlinarith

end OMA.AA073918

theorem OMA.solution : OMA.R_oeis_a073918_R1.H2 := OMA.AA073918.h2
