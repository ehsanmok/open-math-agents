import OMAReductions.R_Erdos50_erdos_50_R2_H1_R2
import Mathlib
-- Step Erdos50.erdos_50.R2.H1.R2.H2: hypothesis H2 of reduction Erdos50.erdos_50.R2.H1.R2
-- Credit: @ehsanmok
-- Take r = product of the prime factors of d (the radical): squarefree, 0 < r, r | d so r <= d, and r has the
-- same prime factors as d. Nat.totient_mul_prod_primeFactors gives phi(m) * P = m * Q for both m = r and m = d
-- (same P, Q), hence phi(r) * d = phi(d) * r.

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H1_R2.H2 := by
  intro d hd
  have hprime : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hrf : (∏ p ∈ d.primeFactors, p).primeFactors = d.primeFactors := Nat.primeFactors_prod hprime
  have hsq : Squarefree (∏ p ∈ d.primeFactors, p) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun a ha b hb hab => by
        simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
        exact (Nat.coprime_primes (hprime a ha) (hprime b hb)).mpr hab)
      (fun p hp => (hprime p hp).squarefree)
  have hrpos : 0 < ∏ p ∈ d.primeFactors, p := Finset.prod_pos (fun p hp => (hprime p hp).pos)
  have hrd : ∏ p ∈ d.primeFactors, p ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
  refine ⟨∏ p ∈ d.primeFactors, p, hsq, hrpos, hrd, ?_⟩
  have h1 := Nat.totient_mul_prod_primeFactors (∏ p ∈ d.primeFactors, p)
  have h2 := Nat.totient_mul_prod_primeFactors d
  rw [hrf] at h1
  have key : Nat.totient (∏ p ∈ d.primeFactors, p) * d = Nat.totient d * ∏ p ∈ d.primeFactors, p := by
    apply Nat.eq_of_mul_eq_mul_right hrpos
    calc Nat.totient (∏ p ∈ d.primeFactors, p) * d * ∏ p ∈ d.primeFactors, p
        = (Nat.totient (∏ p ∈ d.primeFactors, p) * ∏ p ∈ d.primeFactors, p) * d := by ring
      _ = (∏ p ∈ d.primeFactors, p) * (∏ p ∈ d.primeFactors, (p - 1)) * d := by rw [h1]
      _ = (Nat.totient d * ∏ p ∈ d.primeFactors, p) * ∏ p ∈ d.primeFactors, p := by rw [h2]; ring
      _ = Nat.totient d * (∏ p ∈ d.primeFactors, p) * ∏ p ∈ d.primeFactors, p := by ring
  rw [div_eq_div_iff (Nat.cast_pos.mpr hrpos).ne' (Nat.cast_pos.mpr hd).ne']
  exact_mod_cast key
