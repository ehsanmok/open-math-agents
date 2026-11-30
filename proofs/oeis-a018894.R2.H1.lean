import OMAReductions.R_oeis_a018894_R2
import Mathlib
-- Step oeis-a018894.R2.H1: hypothesis H1 of reduction oeis-a018894.R2
-- Credit: @ehsanmok
-- sigma is submultiplicative (every divisor of m n is a product of a divisor of m and a divisor of n) and the
-- totient is supermultiplicative (Nat.totient_super_multiplicative), so sigma(pn)/phi(pn) <= sigma p sigma n /
-- (phi p phi n).

open ArithmeticFunction
open OMA.S_oeis_a018894

namespace OMA.AA018894R2

theorem sigma_submul (m n : ℕ) : sigma 1 (m * n) ≤ sigma 1 m * sigma 1 n := by
  simp only [sigma_one_apply]
  rw [Nat.divisors_mul, Finset.sum_mul_sum, ← Finset.image_mul_product]
  calc ∑ x ∈ (m.divisors ×ˢ n.divisors).image (fun x => x.1 * x.2), x
      ≤ ∑ x ∈ m.divisors ×ˢ n.divisors, x.1 * x.2 :=
        Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ = ∑ i ∈ m.divisors, ∑ j ∈ n.divisors, i * j := Finset.sum_product _ _ _

end OMA.AA018894R2

theorem OMA.solution : OMA.R_oeis_a018894_R2.H1 := by
  intro p n hp hn
  have hpn : 0 < p * n := Nat.mul_pos hp.pos hn
  have tp : (0 : ℚ) < (Nat.totient p : ℚ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have tn : (0 : ℚ) < (Nat.totient n : ℚ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have tpn : (0 : ℚ) < (Nat.totient (p * n) : ℚ) := by exact_mod_cast Nat.totient_pos.mpr hpn
  have hs : (sigma 1 (p * n) : ℚ) ≤ (sigma 1 p : ℚ) * (sigma 1 n : ℚ) := by
    exact_mod_cast OMA.AA018894R2.sigma_submul p n
  have ht : (Nat.totient p : ℚ) * (Nat.totient n : ℚ) ≤ (Nat.totient (p * n) : ℚ) := by
    exact_mod_cast Nat.totient_super_multiplicative p n
  unfold ratio
  rw [div_mul_div_comm, div_le_div_iff₀ tpn (mul_pos tp tn)]
  have h0 : (0 : ℚ) ≤ (sigma 1 (p * n) : ℚ) := by positivity
  calc (sigma 1 (p * n) : ℚ) * ((Nat.totient p : ℚ) * (Nat.totient n : ℚ))
      ≤ (sigma 1 (p * n) : ℚ) * (Nat.totient (p * n) : ℚ) := mul_le_mul_of_nonneg_left ht h0
    _ ≤ (sigma 1 p : ℚ) * (sigma 1 n : ℚ) * (Nat.totient (p * n) : ℚ) :=
        mul_le_mul_of_nonneg_right hs tpn.le
