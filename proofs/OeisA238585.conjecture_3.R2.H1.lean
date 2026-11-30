import OMAReductions.R_OeisA238585_conjecture_3_R2
import Mathlib.Tactic

-- Step OeisA238585.conjecture_3.R2.H1: hypothesis H1 of reduction OeisA238585.conjecture_3.R2
-- Credit: @ehsanmok
-- The first 100 primes are certified as Nat.nth Nat.Prime by a consecutive-prime walk (gaps
-- certified composite), and each witness value is checked prime by trial division via decide +kernel.

namespace OMA.A_OeisA238585c3Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with divisor budget 600 (enough below 600 ^ 2). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 600 2

-- (by noDiv_sound, from oeis-a008621.R1.H1)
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
  have hnd := noDiv_sound p 600 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- Composite witness below 24 (enough for every composite below 576). -/
def compB (k : ℕ) : Bool :=
  (List.range 24).any (fun d => Nat.ble 2 d && Nat.blt d k && k % d == 0)

theorem compB_sound (k : ℕ) (h : compB k = true) : ¬ k.Prime := by
  simp only [compB, List.any_eq_true, List.mem_range, Bool.and_eq_true, Nat.ble_eq,
    Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨d, _, ⟨h2, hdk⟩, hm⟩ := h
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm) with h3 | h3 <;> omega

/-- All numbers strictly between `q` and `p` are certified composite. -/
def gapOK (q p : ℕ) : Bool := (List.range' (q + 1) (p - q - 1)).all compB

theorem count_gap (a d : ℕ) (h : ∀ k, a ≤ k → k < a + d → ¬ k.Prime) :
    Nat.count Nat.Prime (a + d) = Nat.count Nat.Prime a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.count_succ, ih (fun k h1 h2 => h k h1 (by omega))]
    simp [h (a + d) (by omega) (by omega)]

-- (by nth_next, from oeis-a246810.R1.H1, adapted)
theorem nth_next (i q p : ℕ) (hq : Nat.nth Nat.Prime i = q) (hlt : q < p)
    (hpB : isPrimeB p = true) (hg : gapOK q p = true) : Nat.nth Nat.Prime (i + 1) = p := by
  have hqp : q.Prime := hq ▸ Nat.prime_nth_prime i
  have hc : Nat.count Nat.Prime q = i := hq ▸ Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
  have hgap : ∀ k, q + 1 ≤ k → k < q + 1 + (p - q - 1) → ¬ k.Prime := by
    intro k h1 h2
    have hm : k ∈ List.range' (q + 1) (p - q - 1) := by
      rw [List.mem_range']; exact ⟨k - (q + 1), by omega, by omega⟩
    exact compB_sound k (List.all_eq_true.mp hg k hm)
  have hcp : Nat.count Nat.Prime p = i + 1 := by
    have e := count_gap (q + 1) (p - q - 1) hgap
    rw [show q + 1 + (p - q - 1) = p by omega, Nat.count_succ] at e
    simp [hqp] at e
    omega
  rw [← hcp]
  exact Nat.nth_count (isPrimeB_sound p hpB)

/-- Walk along a list of consecutive primes starting after `q`. -/
def walk : List ℕ → ℕ → Bool
  | [], _ => true
  | p :: rest, q => Nat.blt q p && isPrimeB p && gapOK q p && walk rest p

theorem walk_sound (L : List ℕ) : ∀ i q, walk L q = true → Nat.nth Nat.Prime i = q →
    ∀ j, j < L.length → Nat.nth Nat.Prime (i + 1 + j) = L.getD j 0 := by
  induction L with
  | nil => intro i q _ _ j hj; simp at hj
  | cons p rest ih =>
    intro i q h hq j hj
    simp only [walk, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨hqp, hpB⟩, hg⟩, hw⟩ := h
    have hn := nth_next i q p hq hqp hpB hg
    rcases j with _ | j
    · simpa using hn
    · have := ih (i + 1) p hw hn j (by simp at hj; omega)
      rw [show i + 1 + (j + 1) = i + 1 + 1 + j by omega, this]
      simp

def LT : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

def PT : List ℕ := 2 :: LT

theorem walkLT : walk LT 2 = true := by decide +kernel

theorem lenLT : LT.length = 99 := by decide +kernel

theorem nthPT (m : ℕ) (hm : m < 100) : Nat.nth Nat.Prime m = PT.getD m 0 := by
  rcases m with _ | j
  · simp [PT, Nat.nth_prime_zero_eq_two]
  · have := walk_sound LT 0 2 walkLT Nat.nth_prime_zero_eq_two j (by rw [lenLT]; omega)
    rw [show j + 1 = 0 + 1 + j by omega, this, show 0 + 1 + j = j + 1 by omega]
    rfl

/-- Witness prime `p` for index `i + 3` (entry for the excluded index 9 is unused). -/
def W : List ℕ := [2, 2, 3, 2, 2, 5, 0, 3, 3, 2, 3, 5, 2, 5, 5, 5, 2, 7, 2, 3, 11, 3, 2, 5, 2, 5, 3, 11, 5, 7, 2, 5, 13, 3, 5, 2, 2, 5, 3, 13, 3, 2, 11, 7, 3, 13, 13, 3, 2, 5, 7, 11, 11, 13, 5, 13, 2, 3, 11, 2, 2, 3, 2, 2, 5, 17, 2, 11, 11, 5, 5, 2, 11, 17, 3, 13, 3, 5, 11, 3, 13, 11, 3, 23, 5, 23, 7, 2, 11, 11, 2, 7, 3, 2, 19, 11, 5, 43]

def good (n p : ℕ) : Bool :=
  Nat.blt p n && Nat.ble 1 p && isPrimeB p &&
    isPrimeB (PT.getD (n - 1) 0 ^ 2 + (PT.getD (p - 1) 0 - 1) ^ 2)

theorem chk : (List.range 98).all (fun i => i + 3 == 9 || good (i + 3) (W.getD i 0)) = true := by
  decide +kernel

end OMA.A_OeisA238585c3Tab

theorem OMA.solution : OMA.R_OeisA238585_conjecture_3_R2.H1 := by
  intro n hn1 hn2 hn9
  have h := List.all_eq_true.mp OMA.A_OeisA238585c3Tab.chk (n - 3)
    (List.mem_range.mpr (by omega))
  rw [show n - 3 + 3 = n by omega] at h
  simp only [Bool.or_eq_true, beq_iff_eq, hn9, false_or, OMA.A_OeisA238585c3Tab.good,
    Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨hlt, h1⟩, hpB⟩, hv⟩ := h
  refine ⟨_, hlt, OMA.A_OeisA238585c3Tab.isPrimeB_sound _ hpB, ?_⟩
  rw [OMA.A_OeisA238585c3Tab.nthPT (n - 1) (by omega), OMA.A_OeisA238585c3Tab.nthPT _ (by omega)]
  exact OMA.A_OeisA238585c3Tab.isPrimeB_sound _ hv
