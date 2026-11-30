import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1_H2_R2
import Mathlib.Tactic
-- Step Mathoverflow75792.complexity_two_pow.R1.H2.R2.H1: hypothesis H1 of reduction Mathoverflow75792.complexity_two_pow.R1.H2.R2
-- Credit: @ehsanmok
-- 2^m costs 2m ones (product of m copies of 1 + 1), so 2^(2^j) + 1 costs 2 * 2^j + 1. Using
-- 2^(2^(j+1)) - 1 = (2^(2^j) - 1) * (2^(2^j) + 1), induction on j gives cost at most 2 * 2^j + j.

open Mathoverflow75792

namespace OMA.AMathoverflow75792H1

theorem pow2 (m : ℕ) (hm : 1 ≤ m) : Reachable (2 ^ m) (2 * m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [pow_one, mul_one]
    exact Reachable.add Reachable.one Reachable.one
  | succ k _ ih =>
    rw [pow_succ, show 2 * (k + 1) = 2 * k + 2 by ring]
    exact Reachable.mul ih (Reachable.add Reachable.one Reachable.one)

theorem key (j : ℕ) : ∃ b, Reachable (2 ^ (2 ^ j) - 1) b ∧ b ≤ 2 * (2 ^ j) + j := by
  induction j with
  | zero => exact ⟨1, Reachable.one, by norm_num⟩
  | succ j ih =>
    obtain ⟨b, hb, hbb⟩ := ih
    have hplus : Reachable (2 ^ (2 ^ j) + 1) (2 * 2 ^ j + 1) :=
      Reachable.add (pow2 (2 ^ j) Nat.one_le_two_pow) Reachable.one
    have heq : (2 ^ (2 ^ j) - 1) * (2 ^ (2 ^ j) + 1) = 2 ^ (2 ^ (j + 1)) - 1 := by
      rw [pow_succ, pow_mul]
      obtain ⟨y, hy⟩ : ∃ y, 2 ^ (2 ^ j) = y + 1 := ⟨2 ^ (2 ^ j) - 1, by have := @Nat.one_le_two_pow (2 ^ j); omega⟩
      rw [hy, show (y + 1) ^ 2 = y * (y + 1 + 1) + 1 by ring]
      simp
    refine ⟨b + (2 * 2 ^ j + 1), by rw [← heq]; exact Reachable.mul hb hplus, ?_⟩
    rw [pow_succ]
    omega

end OMA.AMathoverflow75792H1

theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R2.H1 :=
  fun j => OMA.AMathoverflow75792H1.key j
