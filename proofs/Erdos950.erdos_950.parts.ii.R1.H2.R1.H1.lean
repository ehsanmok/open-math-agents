import OMAReductions.R_Erdos950_erdos_950_parts_ii_R1_H2_R1
import Mathlib

-- Step Erdos950.erdos_950.parts.ii.R1.H2.R1.H1: hypothesis H1 of reduction Erdos950.erdos_950.parts.ii.R1.H2.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_ii_R1_H2_R1.H1 := by
  have key : ∀ (M : ℕ) (S : Finset ℕ), (∀ d ∈ S, 1 ≤ d) →
      M * (∏ d ∈ S, d) ≤ ∑ d ∈ S, (∏ e ∈ S, e) / d →
      (M : ℚ) ≤ ∑ d ∈ S, (1 : ℚ) / (d : ℚ) := by
    intro M S hmem hS
    have hpos : 0 < ∏ d ∈ S, d := Finset.prod_pos (fun d hd => hmem d hd)
    have hPq : (0 : ℚ) < ((∏ d ∈ S, d : ℕ) : ℚ) := by exact_mod_cast hpos
    have hcast : ((M * ∏ d ∈ S, d : ℕ) : ℚ) ≤ ((∑ d ∈ S, (∏ e ∈ S, e) / d : ℕ) : ℚ) :=
      Nat.cast_le.mpr hS
    rw [Nat.cast_mul, Nat.cast_sum] at hcast
    have hsum : ∑ d ∈ S, (((∏ e ∈ S, e) / d : ℕ) : ℚ)
        = ((∏ e ∈ S, e : ℕ) : ℚ) * ∑ d ∈ S, (1 : ℚ) / (d : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hd1 := hmem d hd
      have hd0 : ((d : ℕ) : ℚ) ≠ 0 := by
        have : d ≠ 0 := by omega
        exact_mod_cast this
      rw [Nat.cast_div (Finset.dvd_prod_of_mem _ hd) hd0, mul_one_div]
    rw [hsum, mul_comm (M : ℚ)] at hcast
    exact le_of_mul_le_mul_left hcast hPq
  intro h M N
  obtain ⟨n, hn, hS⟩ := h M N
  exact ⟨n, hn, key M _ (fun d hd => (Finset.mem_Icc.1 (Finset.mem_filter.1 hd).1).1) hS⟩
