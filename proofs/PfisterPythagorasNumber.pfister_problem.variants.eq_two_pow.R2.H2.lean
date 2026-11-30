import OMAReductions.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R2
import Mathlib

-- Step PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R2.H2: hypothesis H2 of reduction PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R2
-- Credit: @ehsanmok

open Polynomial in
theorem OMA.solution : OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R2.H2 := by
  unfold OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R2.H2
  rintro ⟨f, hf⟩
  set R := MvPolynomial (Fin 1) ℝ
  set g : R := 1 + ∑ i, MvPolynomial.X i * MvPolynomial.X i with hg
  set r := f 0
  have hr : algebraMap R (MvRatFunc (Fin 1) ℝ) g = r * r := by simpa using hf
  have hint : IsIntegral R r := by
    refine ⟨X ^ 2 - C g, monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp [eval₂_sub, hr, sq]
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hgs : g = s * s := by
    apply IsFractionRing.injective R (MvRatFunc (Fin 1) ℝ)
    rw [hr, map_mul, hs]
  set t : ℝ[X] := MvPolynomial.aeval (fun _ => (X : ℝ[X])) s
  have ht : (1 + X * X : ℝ[X]) = t * t := by
    have := congrArg (MvPolynomial.aeval (R := ℝ) (fun _ : Fin 1 => (X : ℝ[X]))) hgs
    simpa [hg, t] using this
  have ht0 : t ≠ 0 := by
    rintro h
    rw [h, mul_zero] at ht
    have := congrArg (eval 0) ht
    simp at this
  have hdeg2 : (1 + X * X : ℝ[X]).natDegree = 2 := by compute_degree!
  have hdeg : t.natDegree = 1 := by
    have := natDegree_mul ht0 ht0
    rw [← ht, hdeg2] at this
    omega
  obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one (degree_eq_iff_natDegree_eq_of_pos one_pos |>.mpr hdeg)
  have := congrArg (eval x) ht
  simp only [eval_add, eval_one, eval_mul, eval_X] at this
  rw [hx.eq_zero] at this
  nlinarith
