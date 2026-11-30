import OMAReductions.R_Fermat_exists_fermat_not_squarefree_R1_H2_R1
import Mathlib.Tactic
-- Step Fermat.exists_fermat_not_squarefree.R1.H2.R1.H1: hypothesis H1 of reduction Fermat.exists_fermat_not_squarefree.R1.H2.R1
-- Credit: @ehsanmok
-- With p = m 2^(n+2) + 1 we have p - 1 = 2 (m 2^(n+1)), and x - 1 divides x^2 - 1 for x = 2^(m 2^(n+1)), so
-- p^2 | 2^(m 2^(n+1)) - 1 gives p^2 | 2^(p-1) - 1; p | 2^(2^n) + 1 is p | fermatNumber n.

theorem OMA.solution : OMA.R_Fermat_exists_fermat_not_squarefree_R1_H2_R1.H1 := by
  rintro ⟨n, m, -, -, hp, hdvd, hsq⟩
  refine ⟨n, m * 2 ^ (n + 2) + 1, hp, by unfold Nat.fermatNumber; exact hdvd, ?_⟩
  rw [Nat.add_sub_cancel]
  have hx : 2 ^ (m * 2 ^ (n + 2)) = (2 ^ (m * 2 ^ (n + 1))) ^ 2 := by
    rw [← pow_mul]; ring_nf
  rw [hx]
  refine hsq.trans ?_
  obtain ⟨y, hy⟩ : ∃ y, 2 ^ (m * 2 ^ (n + 1)) = y + 1 :=
    ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  rw [hy, show (y + 1) ^ 2 = y * (y + 2) + 1 by ring, Nat.add_sub_cancel, Nat.add_sub_cancel]
  exact Dvd.intro _ rfl
