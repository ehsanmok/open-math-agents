import OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R1
import Mathlib
-- Step Arxiv.2501.03234.conjecture_4_2.R1.H2.R1.H2: hypothesis H2 of reduction Arxiv.2501.03234.conjecture_4_2.R1.H2.R1
-- Credit: @ehsanmok
-- Termwise 1/(2k+1) >= 1/(2(k+1)), so the sum is at least H_n / 2. Mathlib gives log (n+1) <= H_n, and for
-- n >= 3072 we have log (n+1) >= log 3073 > 8 since exp 8 = (exp 1)^8 < 2.7182818286^8 < 3073. Hence the sum > 4.

open Finset

theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R1.H2 := by
  intro n hn
  have he : Real.exp 8 < 3073 := by
    have h1 := Real.exp_one_lt_d9
    have hx : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hx]
    calc Real.exp 1 ^ 8 < (2.7182818286 : ℝ) ^ 8 :=
          pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      _ < 3073 := by norm_num
  have hlog : (8 : ℝ) < Real.log ((n + 1 : ℕ) : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have : (3073 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3073 ≤ n + 1)
    linarith
  have hH : (8 : ℚ) < harmonic n := by
    have := log_add_one_le_harmonic n
    exact_mod_cast (lt_of_lt_of_le hlog this)
  have hcmp : harmonic n / 2 ≤ ∑ k ∈ Finset.range n, (1 : ℚ) / (2 * (k : ℚ) + 1) := by
    rw [harmonic, Finset.sum_div]
    apply Finset.sum_le_sum
    intro k _
    have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    push_cast
    rw [inv_eq_one_div, div_div, one_div_le_one_div (by positivity) (by positivity)]
    linarith
  linarith
