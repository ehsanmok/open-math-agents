import OMAReductions.R_Erdos885_erdos_885_R2
import Mathlib
-- Step Erdos885.erdos_885.R2.H1: hypothesis H1 of reduction Erdos885.erdos_885.R2
-- Credit: @ehsanmok
-- k = 1 via Ns = {1} with common difference 0; k = 2, 3, 4 reuse the solved variants in the
-- statement file (by erdos_885.variants.k_eq_2 / k_eq_3 / k_eq_4), whose witnesses are due to
-- Erdos-Rosenfeld (1997), Jimenez-Urroz (1999) and Bremner (2019, k = 4 witness).

namespace OMA.AErdos885

open Erdos885

theorem case_one :
    ∃ Ns : Finset ℕ, (∀ n ∈ Ns, 1 ≤ n) ∧ Ns.card = 1 ∧
      (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ 1 := by
  refine ⟨{1}, by simp, by simp, ?_⟩
  have hsub : ({0} : Set ℕ) ⊆ ⋂ n ∈ ({1} : Finset ℕ), factorDifferenceSet n := by
    intro d hd
    rw [Set.mem_singleton_iff] at hd
    subst hd
    simp only [Set.mem_iInter, Finset.mem_singleton]
    rintro n rfl
    exact mem_factorDifferenceSet_of_eq (b := 1) (by norm_num)
  have hfin : (⋂ n ∈ ({1} : Finset ℕ), factorDifferenceSet n).Finite :=
    (factorDifferenceSet_finite (le_refl 1)).subset (Set.iInter₂_subset 1 (by simp))
  calc 1 = ({0} : Set ℕ).ncard := (Set.ncard_singleton 0).symm
    _ ≤ _ := Set.ncard_le_ncard hsub hfin

end OMA.AErdos885

theorem OMA.solution : OMA.R_Erdos885_erdos_885_R2.H1 := by
  intro k hk1 hk4
  interval_cases k
  · exact OMA.AErdos885.case_one
  · exact Erdos885.erdos_885.variants.k_eq_2
  · exact Erdos885.erdos_885.variants.k_eq_3
  · exact Erdos885.erdos_885.variants.k_eq_4
