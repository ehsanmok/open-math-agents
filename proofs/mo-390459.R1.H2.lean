import OMAReductions.R_mo_390459_R1
import Mathlib
-- Step mo-390459.R1.H2: hypothesis H2 of reduction mo-390459.R1
-- Credit: @ehsanmok
-- Write number = s^2 * q with q squarefree; every prime factor of q has odd exponent in number,
-- so it has a root of x^2 + 21; combine the roots by CRT over the distinct prime factors of q.

namespace OMA.AMo390459

theorem combine {a b : ℕ} (cop : Nat.Coprime a b)
    (ha : ∃ x : ℤ, (a : ℤ) ∣ x ^ 2 + 21) (hb : ∃ y : ℤ, (b : ℤ) ∣ y ^ 2 + 21) :
    ∃ z : ℤ, ((a * b : ℕ) : ℤ) ∣ z ^ 2 + 21 := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  have ic : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr cop
  obtain ⟨u, v, huv⟩ := ic
  refine ⟨x * v * b + y * u * a, ?_⟩
  have da : (a : ℤ) ∣ (x * v * b + y * u * a) - x :=
    ⟨(y - x) * u, by linear_combination x * huv⟩
  have db : (b : ℤ) ∣ (x * v * b + y * u * a) - y :=
    ⟨(x - y) * v, by linear_combination y * huv⟩
  have ea : (a : ℤ) ∣ (x * v * b + y * u * a) ^ 2 + 21 := by
    rw [show (x * v * b + y * u * a) ^ 2 + 21 =
      ((x * v * b + y * u * a) - x) * ((x * v * b + y * u * a) + x) + (x ^ 2 + 21) by ring]
    exact dvd_add (dvd_mul_of_dvd_left da _) hx
  have eb : (b : ℤ) ∣ (x * v * b + y * u * a) ^ 2 + 21 := by
    rw [show (x * v * b + y * u * a) ^ 2 + 21 =
      ((x * v * b + y * u * a) - y) * ((x * v * b + y * u * a) + y) + (y ^ 2 + 21) by ring]
    exact dvd_add (dvd_mul_of_dvd_left db _) hy
  push_cast
  exact (Nat.isCoprime_iff_coprime.mpr cop).mul_dvd ea eb

theorem prod_good (S : Finset ℕ) (primes : ∀ p ∈ S, p.Prime)
    (good : ∀ p ∈ S, ∃ x : ℤ, (p : ℤ) ∣ x ^ 2 + 21) :
    ∃ z : ℤ, ((∏ p ∈ S, p : ℕ) : ℤ) ∣ z ^ 2 + 21 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert p S notin ih =>
    rw [Finset.prod_insert notin]
    apply combine
    · apply Nat.Coprime.prod_right
      intro r hr
      exact (Nat.coprime_primes (primes p (Finset.mem_insert_self p S))
        (primes r (Finset.mem_insert_of_mem hr))).mpr (fun h => notin (h ▸ hr))
    · exact good p (Finset.mem_insert_self p S)
    · exact ih (fun r hr => primes r (Finset.mem_insert_of_mem hr))
        (fun r hr => good r (Finset.mem_insert_of_mem hr))

end OMA.AMo390459

theorem OMA.solution : OMA.R_mo_390459_R1.H2 := by
  intro number positive hyp
  obtain ⟨q, s, qpos, spos, eq, sqf⟩ := Nat.sq_mul_squarefree_of_pos positive
  refine ⟨s, q, qpos, eq.symm, ?_⟩
  rw [← Nat.prod_primeFactors_of_squarefree sqf]
  apply OMA.AMo390459.prod_good
  · intro p hp; exact Nat.prime_of_mem_primeFactors hp
  · intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    by_contra none
    have ev := hyp p pp none
    have one : q.factorization p = 1 := by
      have le := Squarefree.natFactorization_le_one p sqf
      have ge := (pp.dvd_iff_one_le_factorization qpos.ne').mp pd
      omega
    rw [← eq, Nat.factorization_mul (by positivity) qpos.ne', Nat.factorization_pow] at ev
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, one] at ev
    exact (Nat.not_even_iff_odd.mpr ⟨s.factorization p, by ring⟩) ev
