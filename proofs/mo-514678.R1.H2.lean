import OMAReductions.R_mo_514678_R1
import Mathlib
-- Step mo-514678.R1.H2: hypothesis H2 of reduction mo-514678.R1
-- Credit: @ehsanmok
-- The condition at i involves only the signs at i and i + 2. Set e 0 = e 1 = 1 and e (i + 2) = e i * t i, where
-- t i = 1 if b (i+1)^2 - 4 b i b (i+2) is a square and t i = -1 otherwise; then s i = e i * b i gives
-- s (i+1)^2 - 4 s i s (i+2) = b (i+1)^2 - 4 t i b i b (i+2), a square in both cases.

namespace OMA.AMo514678H2

open Classical in
noncomputable def t (b : ℕ → ℤ) (i : ℕ) : ℤ :=
  if IsSquare (b (i + 1) ^ 2 - 4 * b i * b (i + 2)) then 1 else -1

noncomputable def e (b : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | (i + 2) => e b i * t b i

theorem t_sq (b : ℕ → ℤ) (i : ℕ) : t b i = 1 ∨ t b i = -1 := by
  unfold t; split_ifs <;> simp

theorem e_sq (b : ℕ → ℤ) : ∀ i, e b i = 1 ∨ e b i = -1
  | 0 => Or.inl rfl
  | 1 => Or.inl rfl
  | (i + 2) => by
    show e b i * t b i = 1 ∨ e b i * t b i = -1
    rcases e_sq b i with h | h <;> rcases t_sq b i with h' | h' <;> rw [h, h'] <;> norm_num

end OMA.AMo514678H2

theorem OMA.solution : OMA.R_mo_514678_R1.H2 := by
  intro n b hb
  open OMA.AMo514678H2 in
  refine ⟨fun i => e b i * b i, fun i => ?_, fun i hi => ?_⟩
  · rcases e_sq b i with h | h <;> simp [h]
  · have he1 : e b (i + 1) ^ 2 = 1 := by rcases e_sq b (i + 1) with h | h <;> rw [h] <;> norm_num
    have he0 : e b i ^ 2 = 1 := by rcases e_sq b i with h | h <;> rw [h] <;> norm_num
    have hrec : e b (i + 2) = e b i * t b i := rfl
    have key : (e b (i + 1) * b (i + 1)) ^ 2 - 4 * (e b i * b i) * (e b (i + 2) * b (i + 2)) =
        b (i + 1) ^ 2 - 4 * t b i * b i * b (i + 2) := by
      rw [hrec]
      have : (e b (i + 1) * b (i + 1)) ^ 2 - 4 * (e b i * b i) * (e b i * t b i * b (i + 2)) =
          e b (i + 1) ^ 2 * b (i + 1) ^ 2 - 4 * (e b i ^ 2) * t b i * b i * b (i + 2) := by ring
      rw [this, he1, he0]; ring
    show IsSquare ((e b (i + 1) * b (i + 1)) ^ 2 - 4 * (e b i * b i) * (e b (i + 2) * b (i + 2)))
    rw [key]
    unfold t
    split_ifs with hsq
    · simpa using hsq
    · rcases hb i hi with h | h
      · exact absurd h hsq
      · have : b (i + 1) ^ 2 - 4 * (-1) * b i * b (i + 2) = b (i + 1) ^ 2 + 4 * b i * b (i + 2) := by ring
        rw [this]; exact h
