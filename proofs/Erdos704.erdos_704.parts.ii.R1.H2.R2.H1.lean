import OMAReductions.R_Erdos704_erdos_704_parts_ii_R1_H2_R2
import Mathlib
-- Step Erdos704.erdos_704.parts.ii.R1.H2.R2.H1: hypothesis H1 of reduction Erdos704.erdos_704.parts.ii.R1.H2.R2
-- Credit: @ehsanmok
-- Cut the box [0, r)^n into cubes of side 1/(n+1) and colour a point by its cube (the tuple of floors of
-- (n+1) x_i, clamped to r (n+1)). Two points with the same colour differ by less than 1/(n+1) in every
-- coordinate, so their distance is below sqrt n / (n+1) < 1 and they are not adjacent.

open Erdos704

namespace OMA.AErdos704H1

theorem close_of_floor_eq (n : ℕ) (a b : ℝ)
    (h : ⌊a * ((n : ℝ) + 1)⌋ = ⌊b * ((n : ℝ) + 1)⌋) : |a - b| < 1 / ((n : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← sub_mul, abs_mul, abs_of_pos hpos] at h1
  rw [lt_div_iff₀ hpos]
  exact h1

theorem dist_lt_one (n : ℕ) (x y : EuclideanSpace ℝ (Fin n))
    (h : ∀ i, |x i - y i| < 1 / ((n : ℝ) + 1)) : dist x y < 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [EuclideanSpace.dist_eq]
  rw [Real.sqrt_lt' one_pos, one_pow]
  have hb : ∀ i, dist (x i) (y i) ^ 2 ≤ (1 / ((n : ℝ) + 1)) ^ 2 := by
    intro i
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i).le 2
  calc ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin n, (1 / ((n : ℝ) + 1)) ^ 2 := Finset.sum_le_sum fun i _ => hb i
    _ = (n : ℝ) * (1 / ((n : ℝ) + 1)) ^ 2 := by simp
    _ < 1 := by
      rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
      nlinarith

end OMA.AErdos704H1

theorem OMA.solution : OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R2.H1 := by
  intro n r
  set N : ℕ := r * (n + 1) with hN
  let c : {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i ∧ x i < (r : ℝ)} → (Fin n → Fin (N + 1)) :=
    fun x i => ⟨min (⌊(x : EuclideanSpace ℝ (Fin n)) i * ((n : ℝ) + 1)⌋.toNat) N, by omega⟩
  have hfl : ∀ x : {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i ∧ x i < (r : ℝ)}, ∀ i,
      (⌊(x : EuclideanSpace ℝ (Fin n)) i * ((n : ℝ) + 1)⌋.toNat : ℤ) =
        ⌊(x : EuclideanSpace ℝ (Fin n)) i * ((n : ℝ) + 1)⌋ ∧
      ⌊(x : EuclideanSpace ℝ (Fin n)) i * ((n : ℝ) + 1)⌋.toNat ≤ N := by
    intro x i
    obtain ⟨h0, hr⟩ := x.2 i
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnn : 0 ≤ ⌊(x : EuclideanSpace ℝ (Fin n)) i * ((n : ℝ) + 1)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg h0 hpos.le)
    refine ⟨Int.toNat_of_nonneg hnn, ?_⟩
    have hlt : ⌊(x : EuclideanSpace ℝ (Fin n)) i * ((n : ℝ) + 1)⌋ < (N : ℤ) := by
      rw [Int.floor_lt]
      have : (x : EuclideanSpace ℝ (Fin n)) i * ((n : ℝ) + 1) < (r : ℝ) * ((n : ℝ) + 1) :=
        mul_lt_mul_of_pos_right hr hpos
      simpa [hN] using this
    omega
  let col : ((unitDistanceGraph n).induce {x | ∀ i, 0 ≤ x i ∧ x i < (r : ℝ)}).Coloring
      (Fin n → Fin (N + 1)) :=
    SimpleGraph.Coloring.mk c (by
      intro x y hadj heq
      have hd : dist (x : EuclideanSpace ℝ (Fin n)) y = 1 := hadj
      have hlt : dist (x : EuclideanSpace ℝ (Fin n)) y < 1 := by
        apply OMA.AErdos704H1.dist_lt_one
        intro i
        apply OMA.AErdos704H1.close_of_floor_eq
        have hi := congrArg (fun f => (f i : ℕ)) heq
        simp only [c] at hi
        obtain ⟨ex, bx⟩ := hfl x i
        obtain ⟨ey, by'⟩ := hfl y i
        rw [min_eq_left bx, min_eq_left by'] at hi
        rw [← ex, ← ey, hi]
      linarith)
  exact ⟨_, col.colorable⟩
