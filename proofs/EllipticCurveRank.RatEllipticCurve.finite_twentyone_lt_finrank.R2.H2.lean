import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R2
import Mathlib.Tactic
-- Step EllipticCurveRank.RatEllipticCurve.finite_twentyone_lt_finrank.R2.H2: hypothesis H2 of reduction EllipticCurveRank.RatEllipticCurve.finite_twentyone_lt_finrank.R2
-- Credit: @ehsanmok
-- A curve is determined by its pair (A, B) (the other fields are proofs), and height <= H forces
-- |A| <= 4|A|^3 <= H and |B| <= 27 B^2 <= H, so heightLE H injects into the finite box [-H, H]^2.

open EllipticCurveRank

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R2.H2 := by
  intro H
  let f : RatEllipticCurve → ℤ × ℤ := fun E => (E.A, E.B)
  have hinj : Function.Injective f := by
    intro E F h
    cases E; cases F
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  have hbox : ((Finset.Icc (-(H : ℤ)) H ×ˢ Finset.Icc (-(H : ℤ)) H : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).Finite :=
    Finset.finite_toSet _
  apply (hbox.preimage hinj.injOn).subset
  intro E hE
  simp only [RatEllipticCurve.heightLE, RatEllipticCurve.naiveHeight, Set.mem_ofPred_eq, max_le_iff] at hE
  obtain ⟨h1, h2⟩ := hE
  have ha : E.A.natAbs ≤ H := by
    have := Nat.le_self_pow (by norm_num : (3 : ℕ) ≠ 0) E.A.natAbs
    omega
  have hb : E.B.natAbs ≤ H := by
    have := Nat.le_self_pow (by norm_num : (2 : ℕ) ≠ 0) E.B.natAbs
    omega
  have ha' : |E.A| ≤ (H : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast ha
  have hb' : |E.B| ≤ (H : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hb
  rw [abs_le] at ha' hb'
  simp only [Set.mem_preimage, Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc, f]
  exact ⟨ha', hb'⟩
