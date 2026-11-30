import OMAReductions.R_oeis_a063793_R1
-- Step oeis-a063793.R1.H1: hypothesis H1 of reduction oeis-a063793.R1
-- Credit: @ehsanmok
-- An odd prime p is 2 i + 1; for every i < 50 the first prime q followed by a prime gap of exactly
-- 2 i + 2 is listed, and primality / compositeness are certified by trial division and decide +kernel.

namespace OMA.Aoeis_a063793Tab


/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with divisor budget 1050 (enough for every number below 1050 ^ 2). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 1050 2

theorem noDiv_sound (p : ℕ) : ∀ f d, noDiv p f d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmm hdiv
    simp only [noDiv] at h
    by_cases h1 : Nat.blt p (d * d) = true
    · rw [Nat.blt_eq] at h1
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : Nat.beq (p % d) 0 = true
      · rw [if_pos h2] at h; exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with h3 | h3
        · subst h3
          exact h2 (by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdiv)
        · exact ih (d + 1) h m h3 hmm hdiv

theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h⟩ := h
  have hnd := noDiv_sound p 1050 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- `hasDiv x = true`: some `2 ≤ d < x` with `d * d ≤ x` divides `x`. -/
def hasDiv (x : ℕ) : Bool :=
  (List.range 1050).any fun d => Nat.ble 2 d && Nat.blt d x && Nat.beq (x % d) 0

theorem hasDiv_sound (x : ℕ) (h : hasDiv x = true) : ¬ x.Prime := by
  simp only [hasDiv, List.any_eq_true, List.mem_range, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq,
    Nat.beq_eq] at h
  obtain ⟨d, -, ⟨h2, hdx⟩, hmod⟩ := h
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

/-- First prime followed by a prime gap of exactly `2 i + 2` (index `i`). -/
def W : List ℕ := [
  3, 7, 23, 89, 139, 199, 113, 1831, 523, 887,
  1129, 1669, 2477, 2971, 4297, 5591, 1327, 9551, 30593, 19333,
  16141, 15683, 81463, 28229, 31907, 19609, 35617, 82073, 44293, 43331,
  34061, 89689, 162143, 134513, 173359, 31397, 404597, 212701, 188029, 542603,
  265621, 461717, 155921, 544279, 404851, 927869, 1100977, 360653, 604073, 396733]

def good (i q : ℕ) : Bool :=
  isPrimeB q && isPrimeB (q + 2 * i + 2) && (List.range (2 * i + 1)).all fun j => hasDiv (q + 1 + j)

theorem check : (List.range 50).all (fun i => good i (W.getD i 0)) = true := by
  decide +kernel

end OMA.Aoeis_a063793Tab

open OMA.Aoeis_a063793Tab

theorem OMA.solution : OMA.R_oeis_a063793_R1.H1 := by
  intro p h100 hp h2
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have h := List.all_eq_true.mp check (p / 2) (List.mem_range.mpr (by omega))
  simp only [good, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hq, hq'⟩, hall⟩ := h
  rw [show W.getD (p / 2) 0 + 2 * (p / 2) + 2 = W.getD (p / 2) 0 + p + 1 by omega] at hq'
  refine ⟨_, isPrimeB_sound _ hq, isPrimeB_sound _ hq', fun r hr1 hr2 => ?_⟩
  have := hall (r - W.getD (p / 2) 0 - 1) (by omega)
  rw [show W.getD (p / 2) 0 + 1 + (r - W.getD (p / 2) 0 - 1) = r by omega] at this
  exact hasDiv_sound r this
