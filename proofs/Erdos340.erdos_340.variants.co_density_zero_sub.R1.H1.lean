import OMAReductions.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1
import Mathlib
-- Step Erdos340.erdos_340.variants.co_density_zero_sub.R1.H1: hypothesis H1 of reduction
-- Erdos340.erdos_340.variants.co_density_zero_sub.R1
-- Credit: @ehsanmok
-- Take S = the positive n that are not differences g (i + d) - g i. Its partial density at N is
-- #(bad in [1, N)) / N <= 1 / K for every K eventually, so S has density 0; every n outside S is 0 = g 0 - g 0
-- or a difference g (i + d) - g i.

open scoped Pointwise Classical
open Filter Topology

namespace OMA.AErdos340H1

theorem gen (g : ℕ → ℕ)
    (h : ∀ K : ℕ, 1 ≤ K → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      K * ((Finset.Ico 1 N).filter (fun n => ∀ i d : ℕ, 1 ≤ d → g (i + d) ≠ g i + n)).card ≤ N) :
    ∃ S : Set ℕ, S.HasDensity 0 ∧ ∀ n ∈ Sᶜ, n ∈ Set.range g - Set.range g := by
  set P : ℕ → Prop := fun n => ∀ i d : ℕ, 1 ≤ d → g (i + d) ≠ g i + n with hP
  refine ⟨{n | 1 ≤ n ∧ P n}, ?_, ?_⟩
  · have hS : ∀ N : ℕ, ({n | 1 ≤ n ∧ P n} ∩ Set.univ ∩ Set.Iio N : Set ℕ) =
        ↑((Finset.Ico 1 N).filter P) := by
      intro N; ext n; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_univ, and_true,
        Set.mem_Iio, Finset.coe_filter, Finset.mem_Ico]; tauto
    have hU : ∀ N : ℕ, (Set.univ ∩ Set.Iio N : Set ℕ) = ↑(Finset.range N) := by
      intro N; ext n; simp
    have hf : ∀ N : ℕ, Set.partialDensity {n | 1 ≤ n ∧ P n} Set.univ N =
        (((Finset.Ico 1 N).filter P).card : ℝ) / N := by
      intro N
      simp only [Set.partialDensity]
      rw [hS N, hU N, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]
    unfold Set.HasDensity
    simp only [hf]
    rw [tendsto_order]
    constructor
    · intro a ha
      exact Eventually.of_forall fun N => lt_of_lt_of_le ha (by positivity)
    · intro a ha
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt ha
      obtain ⟨N₀, hN₀⟩ := h (K + 1) (by omega)
      filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
      have hb := hN₀ N (le_of_max_le_left hN)
      have hb' : ((K + 1 : ℕ) : ℝ) * (((Finset.Ico 1 N).filter P).card : ℝ) ≤ N := by
        exact_mod_cast hb
      have hNpos : (0 : ℝ) < N := by linarith
      calc (((Finset.Ico 1 N).filter P).card : ℝ) / N ≤ 1 / ((K : ℝ) + 1) := by
            rw [div_le_div_iff₀ hNpos (by positivity)]
            push_cast at hb'
            linarith
        _ < a := hK
  · intro n hn
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_and] at hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      exact ⟨g 0, ⟨0, rfl⟩, g 0, ⟨0, rfl⟩, Nat.sub_self _⟩
    · have hnp := hn hpos
      simp only [hP, not_forall, not_not] at hnp
      obtain ⟨i, d, -, hid⟩ := hnp
      exact ⟨g (i + d), ⟨_, rfl⟩, g i, ⟨_, rfl⟩, by beta_reduce; omega⟩

end OMA.AErdos340H1

theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1.H1 :=
  OMA.AErdos340H1.gen Finset.greedySidon
