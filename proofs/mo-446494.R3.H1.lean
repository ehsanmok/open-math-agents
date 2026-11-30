import OMAReductions.R_mo_446494_R3
import Mathlib

-- Step mo-446494.R3.H1: hypothesis H1 of reduction mo-446494.R3
-- Credit: @ehsanmok

/-!
Induction on d (by clear_dilation, from the reduction file): the difference
f(pX) - p^(d+1) f(X) is integer-valued of degree at most d, so the inductive
hypothesis applies to it, and the extra powers of p clear the remaining denominator.
-/

open Polynomial

theorem OMA.solution : OMA.R_mo_446494_R3.H1 := by
  intro d
  induction d with
  | zero =>
    intro p _ f hd hf z
    obtain ⟨a,ha⟩ := hf 0
    refine ⟨a,?_⟩
    have hc := eq_C_of_natDegree_le_zero hd
    rw [hc] at ha ⊢
    simpa using ha
  | succ d ih =>
    intro p hp f hd hf z
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp
    let g := f.comp (C (p : ℚ)*X) - C ((p : ℚ)^(d+1))*f
    have gd : g.natDegree ≤ d := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      simp only [g,coeff_sub,comp_C_mul_X_coeff,coeff_C_mul]
      by_cases he : k = d+1
      · rw [he]; ring
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k)]
        ring
    have gv (n : ℤ) : ∃ a : ℤ, g.eval (n : ℚ) = (a : ℚ) := by
      obtain ⟨a,ha⟩ := hf (p*n)
      obtain ⟨b,hb⟩ := hf n
      refine ⟨a-p^(d+1)*b,?_⟩
      push_cast at ha ⊢
      simpa only [g,eval_sub,eval_comp,eval_mul,eval_C,eval_X,ha,hb]
    obtain ⟨b,hb⟩ := ih p hp g gd gv z
    obtain ⟨a,ha⟩ := hf z
    have hcancel : (p : ℚ)*((z : ℚ)/p) = z := by field_simp
    have hg : g.eval ((z : ℚ)/p) = (a : ℚ)-(p : ℚ)^(d+1)*f.eval ((z : ℚ)/p) := by
      simp only [g,eval_sub,eval_comp,eval_mul,eval_C,eval_X,hcancel,ha]
    rw [hg] at hb
    refine ⟨p^d*(p^(d*d)*a-b),?_⟩
    push_cast
    have exp_eq : (d+1)*(d+1) = d + (d*d+(d+1)) := by ring
    rw [exp_eq,pow_add,pow_add]
    linear_combination -((p : ℚ)^d)*hb
