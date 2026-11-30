import OMAReductions.R_oeis_a362855_R1
import Mathlib
-- Step oeis-a362855.R1.H1: hypothesis H1 of reduction oeis-a362855.R1
-- Credit: @ehsanmok
-- Each new term is chosen outside the list of earlier terms (a large multiple of the positive number kOf is
-- always available), so every table tab N is duplicate-free; the tables grow by appending, so a i and a j are
-- entries of one duplicate-free list and a i = a j forces i = j.

open OMA.S_oeis_a362855

namespace OMA.AA362855H1

theorem kOf_pos (x y : ℕ) : 0 < kOf x y := by
  unfold kOf
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

theorem next_mem (L : List ℕ) : next L ∈ {m : ℕ | 0 < m ∧ m ∉ L ∧
    kOf (L.getD (L.length - 2) 0) (L.getD (L.length - 1) 0) ∣ m} := by
  apply Nat.sInf_mem
  set k := kOf (L.getD (L.length - 2) 0) (L.getD (L.length - 1) 0)
  have hk : 0 < k := kOf_pos _ _
  refine ⟨k * (L.sum + 1), by positivity, fun hm => ?_, dvd_mul_right _ _⟩
  have h1 := List.le_sum_of_mem hm
  have h2 : L.sum + 1 ≤ k * (L.sum + 1) := Nat.le_mul_of_pos_left _ hk
  omega

theorem next_not_mem (L : List ℕ) : next L ∉ L := (next_mem L).2.1

theorem tab_length (N : ℕ) : (tab N).length = N + 3 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [tab, ih]

theorem tab_nodup (N : ℕ) : (tab N).Nodup := by
  induction N with
  | zero => decide
  | succ N ih =>
    show (tab N ++ [next (tab N)]).Nodup
    rw [← List.concat_eq_append]
    exact List.Nodup.concat (next_not_mem _) ih

theorem tab_prefix (N k : ℕ) : tab N <+: tab (N + k) := by
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    show tab N <+: tab (N + k) ++ [next (tab (N + k))]
    exact ih.trans (List.prefix_append _ _)

theorem a_eq (i k : ℕ) (hi : 1 ≤ i) :
    a i = (tab (i + k)).getD (i - 1) 0 := by
  unfold a
  have hlt : i - 1 < (tab i).length := by rw [tab_length]; omega
  have hp := tab_prefix i k
  rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ (lt_of_lt_of_le hlt hp.length_le)]
  exact List.IsPrefix.getElem hp hlt

end OMA.AA362855H1

theorem OMA.solution : OMA.R_oeis_a362855_R1.H1 := by
  intro i j hi hj hij
  have e1 := OMA.AA362855H1.a_eq i j hi
  have e2 := OMA.AA362855H1.a_eq j i hj
  rw [Nat.add_comm j i] at e2
  rw [e1, e2] at hij
  have hl := OMA.AA362855H1.tab_length (i + j)
  have hli : i - 1 < (tab (i + j)).length := by omega
  have hlj : j - 1 < (tab (i + j)).length := by omega
  rw [List.getD_eq_getElem _ _ hli, List.getD_eq_getElem _ _ hlj] at hij
  have := (OMA.AA362855H1.tab_nodup (i + j)).getElem_inj_iff.mp hij
  omega
