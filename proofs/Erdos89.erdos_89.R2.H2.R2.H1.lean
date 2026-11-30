import OMAReductions.R_Erdos89_erdos_89_R2_H2_R2
import Mathlib
-- Step Erdos89.erdos_89.R2.H2.R2.H1: hypothesis H1 of reduction Erdos89.erdos_89.R2.H2.R2
-- Credit: @ehsanmok
-- Fix x in T; points of T at distance r > 0 from x lie on the circle of radius r about x and on
-- the conic. Translating x to the origin and substituting the half-angle parametrization gives a
-- nonzero polynomial of degree at most 4 (at most 3 if the antipode lies on the conic), so each
-- distance occurs at most 4 times, hence |T| - 1 <= 4 * distinctDistances P.

open Finset EuclideanGeometry

namespace OMA.AErdos89Conic

open Polynomial

/-- cubic part of the Weierstrass-substituted conic -/
noncomputable def Q3 (r a b c d e : ℝ) : ℝ[X] :=
  C (2*e*r - 2*b*r^2) * X^3 + C (4*c*r^2 - 2*a*r^2) * X^2 + C (2*b*r^2+2*e*r) * X + C (a*r^2+d*r)

noncomputable def P4 (r a b c d e : ℝ) : ℝ[X] :=
  C (a*r^2 - d*r) * X^4 + Q3 r a b c d e

lemma P4_ne_zero (r a b c d e : ℝ) (hr : 0 < r) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0) :
    P4 r a b c d e ≠ 0 := by
  intro h0
  have h4 := congrArg (fun q => q.coeff 4) h0
  have h3 := congrArg (fun q => q.coeff 3) h0
  have h2 := congrArg (fun q => q.coeff 2) h0
  have h1 := congrArg (fun q => q.coeff 1) h0
  have h00 := congrArg (fun q => q.coeff 0) h0
  simp only [P4, Q3, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h4 h3 h2 h1 h00
  norm_num at h4 h3 h2 h1 h00
  have hr0 : r ≠ 0 := hr.ne'
  have ha : a * r^2 = 0 := by linear_combination (h4 + h00) / 2
  have hd : d * r = 0 := by linear_combination (h00 - h4) / 2
  have hb : b * r^2 = 0 := by linear_combination (h1 - h3) / 4
  have he : e * r = 0 := by linear_combination (h1 + h3) / 4
  have hc : c * r^2 = 0 := by linear_combination (h2 + 2 * ha) / 4
  simp [hr0] at ha hd hb he hc
  rcases hne with h | h | h | h | h <;> contradiction

lemma natDegree_P4 (r a b c d e : ℝ) : (P4 r a b c d e).natDegree ≤ 4 := by
  unfold P4 Q3
  compute_degree

lemma card_le_natDegree (p : ℝ[X]) (hp : p ≠ 0) (S : Finset (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ)
    (hφ : Set.InjOn φ S) (hroot : ∀ q ∈ S, p.eval (φ q) = 0) : S.card ≤ p.natDegree := by
  classical
  rw [← Finset.card_image_of_injOn hφ]
  apply Polynomial.card_le_degree_of_subset_roots
  intro t ht
  rw [Finset.mem_val, Finset.mem_image] at ht
  obtain ⟨q, hq, rfl⟩ := ht
  rw [Polynomial.mem_roots hp, Polynomial.IsRoot.def]
  exact hroot q hq

/-- A conic through the origin meets a circle of radius `r > 0` centred at the origin
in at most four points. -/
lemma key (a b c d e r : ℝ) (hr : 0 < r) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0)
    (S : Finset (ℝ × ℝ))
    (hS : ∀ q ∈ S, q.1^2 + q.2^2 = r^2 ∧ a*q.1^2+b*q.1*q.2+c*q.2^2+d*q.1+e*q.2 = 0) :
    S.card ≤ 4 := by
  classical
  set S0 := S.erase (-r, 0) with hS0
  let φ : ℝ × ℝ → ℝ := fun q => q.2 / (q.1 + r)
  -- on S0 the first coordinate is not -r
  have hne1 : ∀ q ∈ S0, q.1 + r ≠ 0 := by
    intro q hq h
    rw [Finset.mem_erase] at hq
    have h1 : q.1 = -r := by linarith
    have hc := (hS q hq.2).1
    rw [h1] at hc
    have h2 : q.2 = 0 := by nlinarith
    exact hq.1 (Prod.ext h1 h2)
  -- Weierstrass relations
  have hW : ∀ q ∈ S0, q.1 * (1 + φ q ^ 2) = r * (1 - φ q ^ 2) ∧ q.2 * (1 + φ q ^ 2) = 2 * r * φ q := by
    intro q hq
    have hu := hne1 q hq
    have hc := (hS q (Finset.mem_of_mem_erase hq)).1
    have hv : q.2 = φ q * (q.1 + r) := by
      simp only [φ]; field_simp
    have h1 : q.1 * (1 + φ q ^ 2) = r * (1 - φ q ^ 2) := by
      have : (q.1 + r) * (q.1 * (1 + φ q ^ 2) - r * (1 - φ q ^ 2)) = 0 := by
        rw [hv] at hc; linear_combination hc
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hu
      · linarith
    refine ⟨h1, ?_⟩
    rw [hv]; linear_combination φ q * h1
  have hinj : Set.InjOn φ S0 := by
    intro q hq q' hq' heq
    have hq0 := hW q hq
    have hq'0 := hW q' hq'
    rw [heq] at hq0
    have hpos : (0:ℝ) < 1 + φ q' ^ 2 := by positivity
    have e1 : q.1 = q'.1 := by
      have := hq0.1.trans hq'0.1.symm
      exact mul_right_cancel₀ hpos.ne' this
    have e2 : q.2 = q'.2 := by
      have := hq0.2.trans hq'0.2.symm
      exact mul_right_cancel₀ hpos.ne' this
    exact Prod.ext e1 e2
  have hroot : ∀ q ∈ S0, (P4 r a b c d e).eval (φ q) = 0 := by
    intro q hq
    obtain ⟨h1, h2⟩ := hW q hq
    have hQ := (hS q (Finset.mem_of_mem_erase hq)).2
    set t := φ q
    have : (P4 r a b c d e).eval t = a * (q.1 * (1 + t ^ 2)) ^ 2
        + b * (q.1 * (1 + t ^ 2)) * (q.2 * (1 + t ^ 2)) + c * (q.2 * (1 + t ^ 2)) ^ 2
        + d * (q.1 * (1 + t ^ 2)) * (1 + t ^ 2) + e * (q.2 * (1 + t ^ 2)) * (1 + t ^ 2) := by
      rw [h1, h2]; simp [P4, Q3]; ring
    rw [this]; linear_combination (1 + t ^ 2) ^ 2 * hQ
  have hP0 := P4_ne_zero r a b c d e hr hne
  by_cases hm : (-r, (0:ℝ)) ∈ S
  · have hc4 : a*r^2 - d*r = 0 := by
      have := (hS _ hm).2
      simp at this; linarith
    have hPQ : P4 r a b c d e = Q3 r a b c d e := by simp [P4, hc4]
    have h3 : S0.card ≤ 3 := by
      have := card_le_natDegree (P4 r a b c d e) hP0 S0 φ hinj hroot
      rw [hPQ] at this
      exact this.trans natDegree_cubic_le
    have : S0.card + 1 = S.card := Finset.card_erase_add_one hm
    omega
  · have hSS : S0 = S := Finset.erase_eq_of_notMem hm
    have := card_le_natDegree (P4 r a b c d e) hP0 S0 φ hinj hroot
    rw [hSS] at this
    exact this.trans (natDegree_P4 r a b c d e)

end OMA.AErdos89Conic


namespace OMA.AErdos89Conic

lemma dist_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]
  ring

end OMA.AErdos89Conic

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R2_H2_R2.H1 := by
  classical
  intro P T a b c d e f hTP hne hcon
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hcard : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
  have hmap : ∀ y ∈ T.erase x, dist x y ∈ distanceSet P := by
    intro y hy
    unfold distanceSet
    rw [Finset.mem_image]
    refine ⟨(x, y), ?_, rfl⟩
    rw [Finset.mem_offDiag]
    exact ⟨hTP hx, hTP (Finset.mem_of_mem_erase hy), (Finset.ne_of_mem_erase hy).symm⟩
  have hfib : ∀ r ∈ distanceSet P, ((T.erase x).filter fun y => dist x y = r).card ≤ 4 := by
    intro r _
    set F := (T.erase x).filter fun y => dist x y = r with hF
    rcases F.eq_empty_or_nonempty with h | ⟨y0, hy0⟩
    · rw [h]; simp
    have hr : 0 < r := by
      rw [hF, Finset.mem_filter, Finset.mem_erase] at hy0
      rw [← hy0.2]
      exact dist_pos.2 (Ne.symm hy0.1.1)
    let g : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun y => (y 0 - x 0, y 1 - x 1)
    have ginj : Set.InjOn g F := by
      intro y _ y' _ h
      simp only [g, Prod.mk.injEq] at h
      ext i
      fin_cases i
      · simp; linarith
      · simp; linarith
    rw [← Finset.card_image_of_injOn ginj]
    have hne' : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ (d + 2*a*x 0 + b*x 1) ≠ 0 ∨
        (e + b*x 0 + 2*c*x 1) ≠ 0 := by
      by_contra hc0
      simp only [not_or, not_not] at hc0
      obtain ⟨ha, hb, hc, hd, he⟩ := hc0
      subst ha hb hc
      simp only [zero_mul, mul_zero, add_zero] at hd he
      rcases hne with h | h | h | h | h <;> simp_all
    apply OMA.AErdos89Conic.key a b c (d + 2*a*x 0 + b*x 1) (e + b*x 0 + 2*c*x 1) r hr hne'
    intro q hq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    rw [hF, Finset.mem_filter] at hy
    have hyT := Finset.mem_of_mem_erase hy.1
    have hd2 := OMA.AErdos89Conic.dist_sq x y
    rw [hy.2] at hd2
    have hQy := hcon y hyT
    have hQx := hcon x hx
    refine ⟨?_, ?_⟩
    · simp only [g]; linarith
    · simp only [g]; linear_combination hQy - hQx
  have := Finset.card_le_mul_card_image_of_maps_to hmap 4 hfib
  unfold distinctDistances
  omega
