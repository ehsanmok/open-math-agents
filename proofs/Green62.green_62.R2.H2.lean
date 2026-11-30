import OMAReductions.R_Green62_green_62_R2
import Mathlib
-- Step Green62.green_62.R2.H2: hypothesis H2 of reduction Green62.green_62.R2
-- Credit: @ehsanmok
-- A non-prime prime power a = q ^ k below p has k >= 2, so q * q <= a < p gives q <= sqrt p and
-- 2 ^ k <= a <= p gives k <= log 2 p. The map a -> (minFac a, k) is injective, so the count is at most
-- sqrt p * log 2 p.

namespace OMA.AGreen62H2

theorem bound (p : ℕ) :
    (((Finset.range p).filter IsPrimePow).filter fun a => ¬a.Prime).card ≤
      p.sqrt * Nat.log 2 p := by
  let f : ℕ → ℕ × ℕ := fun a => (a.minFac, a.factorization a.minFac)
  have hmaps : ∀ a ∈ (((Finset.range p).filter IsPrimePow).filter fun a => ¬a.Prime),
      f a ∈ Finset.Icc 1 p.sqrt ×ˢ Finset.Icc 1 (Nat.log 2 p) := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨⟨hap, hpp⟩, hnp⟩ := ha
    have heq : a.minFac ^ a.factorization a.minFac = a := hpp.minFac_pow_factorization_eq
    have ha1 : a ≠ 1 := hpp.ne_one
    have hqp : a.minFac.Prime := Nat.minFac_prime ha1
    have hq2 : 2 ≤ a.minFac := hqp.two_le
    have hk2 : 2 ≤ a.factorization a.minFac := by
      by_contra hlt
      have hk0 : a.factorization a.minFac ≠ 0 := by
        intro h0; rw [h0, pow_zero] at heq; exact ha1 heq.symm
      have h1 : a.factorization a.minFac = 1 := by omega
      rw [h1, pow_one] at heq
      exact hnp (heq ▸ hqp)
    have hqq : a.minFac * a.minFac ≤ a := by
      calc a.minFac * a.minFac = a.minFac ^ 2 := by ring
        _ ≤ a.minFac ^ a.factorization a.minFac := Nat.pow_le_pow_right (by omega) hk2
        _ = a := heq
    have h2k : 2 ^ a.factorization a.minFac ≤ p := by
      calc 2 ^ a.factorization a.minFac ≤ a.minFac ^ a.factorization a.minFac :=
            Nat.pow_le_pow_left hq2 _
        _ = a := heq
        _ ≤ p := hap.le
    have hsq : a.minFac ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
    have hlog : a.factorization a.minFac ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by norm_num) h2k
    show (a.minFac, a.factorization a.minFac) ∈ Finset.Icc 1 p.sqrt ×ˢ Finset.Icc 1 (Nat.log 2 p)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hsq⟩, Finset.mem_Icc.mpr ⟨by omega, hlog⟩⟩
  have hinj : Set.InjOn f ↑(((Finset.range p).filter IsPrimePow).filter fun a => ¬a.Prime) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at ha hb
    have hab1 : a.minFac = b.minFac := congrArg Prod.fst hab
    have hab2 : a.factorization a.minFac = b.factorization b.minFac := congrArg Prod.snd hab
    rw [← ha.1.2.minFac_pow_factorization_eq, ← hb.1.2.minFac_pow_factorization_eq, hab2, hab1]
  calc _ ≤ (Finset.Icc 1 p.sqrt ×ˢ Finset.Icc 1 (Nat.log 2 p)).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = p.sqrt * Nat.log 2 p := by simp

end OMA.AGreen62H2

theorem OMA.solution : OMA.R_Green62_green_62_R2.H2 := fun p => OMA.AGreen62H2.bound p
