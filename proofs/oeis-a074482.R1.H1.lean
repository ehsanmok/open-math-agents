import OMAReductions.R_oeis_a074482_R1
import Mathlib.Tactic
-- Step oeis-a074482.R1.H1: hypothesis H1 of reduction oeis-a074482.R1
-- Credit: @ehsanmok
-- Finite search: for each n <= 15 the least hit index j < 400 is
-- 396, 395, 394, 3, 10, 9, 24, 23, 28, 13, 4, 25, 24, 9, 6, 15.
-- b is evaluated through an iterative copy bf (proved equal to b by induction) and checked by decide +kernel.

open OMA.S_oeis_a074482

namespace OMA.AA074482

/-- `it n k = b n (k + 1)`, computed with one recursive call per step. -/
def it (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | (k + 1) => (fun v => v + v % (k + 1 + n)) (it n k)

theorem it_eq (n k : ℕ) : it n k = b n (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [it, ih]; rfl

/-- Bool check of a hit at index j. -/
def hit (n j : ℕ) : Bool := it n j % (j + 1 + n) == it n j / (j + 1 + n)

def wit : List (ℕ × ℕ) :=
  [(0, 396), (1, 395), (2, 394), (3, 3), (4, 10), (5, 9), (6, 24), (7, 23), (8, 28), (9, 13), (10, 4),
    (11, 25), (12, 24), (13, 9), (14, 6), (15, 15)]

theorem wit_ok : wit.all (fun p => decide (p.2 < 400) && hit p.1 p.2) = true := by decide +kernel

def w (n : ℕ) : ℕ := (wit.lookup n).getD 0

theorem w_mem : ∀ n, n < 16 → (n, w n) ∈ wit := by decide +kernel

theorem wit_cover : ∀ n, n ≤ 15 → ∃ j, (n, j) ∈ wit :=
  fun n hn => ⟨w n, w_mem n (by omega)⟩

end OMA.AA074482

theorem OMA.solution : OMA.R_oeis_a074482_R1.H1 := by
  intro n hn
  obtain ⟨j, hj⟩ := OMA.AA074482.wit_cover n hn
  have h := List.all_eq_true.mp OMA.AA074482.wit_ok _ hj
  simp only [Bool.and_eq_true, decide_eq_true_eq, OMA.AA074482.hit, beq_iff_eq] at h
  refine ⟨j, h.1, ?_⟩
  rw [← OMA.AA074482.it_eq]
  exact h.2
