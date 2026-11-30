import OMAReductions.R_OeisA238585_conjecture_4_R2
import Mathlib.Tactic

-- Step OeisA238585.conjecture_4.R2.H1: hypothesis H1 of reduction OeisA238585.conjecture_4.R2
-- Credit: @ehsanmok
-- The first 100 primes are certified as consecutive primes by trial division (gaps checked
-- composite) and linked to Nat.nth via Nat.count; a witness table then gives, for each n,
-- a prime p with prime(p) + prime(n) + 1 prime, all checked by decide +kernel.

namespace OMA.A_OeisA238585_c4_Tab

/-- Primes below 29 (enough for trial division below 29 ^ 2 = 841). -/
def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

def isPrimeB (k : ℕ) : Bool :=
  Nat.blt k 841 && Nat.ble 2 k && PL.all (fun p => k == p || k % p != 0)

theorem PL_complete (q : ℕ) (hq : q < 29) (hp : q.Prime) : q ∈ PL := by
  interval_cases q <;> first | (simp [PL]; done) | (exfalso; norm_num at hp)

theorem PL_prime_all : ∀ p ∈ PL, p.Prime := by decide +kernel

theorem isPrimeB_sound (k : ℕ) (h : isPrimeB k = true) : k.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hk, h2⟩, h⟩ := h
  by_contra hp
  have hmp := Nat.minFac_prime (show k ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < k by omega) hp
  have hlt : k.minFac < 29 := by nlinarith
  rcases h _ (PL_complete _ hlt hmp) with he | hne
  · exact hp (he ▸ hmp)
  · exact hne (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd k))

theorem isPrimeB_complete (k : ℕ) (hk : k < 841) (hp : k.Prime) : isPrimeB k = true := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  refine ⟨⟨hk, hp.two_le⟩, fun p hpL => ?_⟩
  by_cases hd : k % p = 0
  · left
    exact ((Nat.prime_dvd_prime_iff_eq (PL_prime_all p hpL) hp).mp
      (Nat.dvd_of_mod_eq_zero hd)).symm
  · right; exact hd

/-- All numbers strictly between `q` and `p` fail the primality test. -/
def gapOK (q p : ℕ) : Bool := (List.range' (q + 1) (p - q - 1)).all (fun k => !isPrimeB k)

theorem count_gap (a d : ℕ) (h : ∀ k, a ≤ k → k < a + d → ¬ k.Prime) :
    Nat.count Nat.Prime (a + d) = Nat.count Nat.Prime a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.count_succ, ih (fun k h1 h2 => h k h1 (by omega))]
    simp [h (a + d) (by omega) (by omega)]

theorem nth_next (i q p : ℕ) (hq : Nat.nth Nat.Prime i = q) (hlt : q < p) (hp : p < 841)
    (hpB : isPrimeB p = true) (hg : gapOK q p = true) : Nat.nth Nat.Prime (i + 1) = p := by
  have hqp : q.Prime := hq ▸ Nat.prime_nth_prime i
  have hc : Nat.count Nat.Prime q = i :=
    hq ▸ Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
  have hgap : ∀ k, q + 1 ≤ k → k < q + 1 + (p - q - 1) → ¬ k.Prime := by
    intro k h1 h2 hk
    have hm : k ∈ List.range' (q + 1) (p - q - 1) := by
      rw [List.mem_range']; exact ⟨k - (q + 1), by omega, by omega⟩
    have := List.all_eq_true.mp hg k hm
    rw [isPrimeB_complete k (by omega) hk] at this
    exact absurd this (by decide)
  have hcp : Nat.count Nat.Prime p = i + 1 := by
    have e := count_gap (q + 1) (p - q - 1) hgap
    rw [show q + 1 + (p - q - 1) = p by omega, Nat.count_succ] at e
    simp [hqp] at e
    omega
  rw [← hcp]
  exact Nat.nth_count (isPrimeB_sound p hpB)

/-- Walk along a list of consecutive primes starting from the current prime `q`. -/
def walk : ℕ → List ℕ → Bool
  | _, [] => true
  | q, p :: rest => Nat.blt q p && Nat.blt p 841 && isPrimeB p && gapOK q p && walk p rest

theorem walk_sound (L : List ℕ) : ∀ i q, walk q L = true → Nat.nth Nat.Prime i = q →
    ∀ j, j ≤ L.length → Nat.nth Nat.Prime (i + j) = (q :: L).getD j 0 := by
  induction L with
  | nil =>
    intro i q _ hq j hj
    simp at hj
    subst hj
    simpa using hq
  | cons p rest ih =>
    intro i q h hq j hj
    simp only [walk, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨hqp, hp⟩, hpB⟩, hg⟩, hw⟩ := h
    have hn := nth_next i q p hq hqp hp hpB hg
    rcases j with _ | j
    · simpa using hq
    · have := ih (i + 1) p hw hn j (by simp at hj; omega)
      rw [show i + (j + 1) = i + 1 + j by omega, this]
      simp

def L0 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

def T : List ℕ := 2 :: L0

theorem chk0 : walk 2 L0 = true := by decide +kernel

theorem len0 : L0.length = 99 := by decide +kernel

theorem nth_T (j : ℕ) (hj : j ≤ 99) : Nat.nth Nat.Prime j = T.getD j 0 := by
  have h := walk_sound L0 0 2 chk0 Nat.nth_prime_zero_eq_two j (by rw [len0]; exact hj)
  simpa [T] using h

def W : List ℕ := [2, 3, 2, 3, 2, 3, 5, 3, 2, 3, 2, 3, 3, 5, 3, 2, 5, 3, 2, 3, 5, 2, 3, 2, 3, 2, 7, 2, 3, 5, 5, 7, 3, 3, 2, 3, 3, 5, 5, 3, 2, 11, 5, 5, 2, 3, 2, 3, 5, 13, 3, 3, 3, 5, 3, 2, 5, 23, 7, 2, 3, 2, 11, 3, 5, 3, 2, 3, 13, 3, 3, 2, 3, 5, 2, 7, 5, 5, 5, 5, 3, 2, 3, 5, 2, 3, 2, 5, 5, 2, 5, 2, 3, 5, 13, 7, 3]

def good (n p : ℕ) : Bool :=
  Nat.ble 1 p && Nat.blt p n && isPrimeB p && isPrimeB (T.getD (p - 1) 0 + T.getD (n - 1) 0 + 1)

theorem check : (List.range 97).all (fun i => good (i + 4) (W.getD i 0)) = true := by
  decide +kernel

end OMA.A_OeisA238585_c4_Tab

open OMA.A_OeisA238585_c4_Tab in
theorem OMA.solution : OMA.R_OeisA238585_conjecture_4_R2.H1 := by
  intro n hn4 hn100
  have h := List.all_eq_true.mp check (n - 4) (List.mem_range.mpr (by omega))
  rw [show n - 4 + 4 = n by omega] at h
  simp only [good, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨h1, hlt⟩, hpB⟩, hsB⟩ := h
  refine ⟨W.getD (n - 4) 0, hlt, isPrimeB_sound _ hpB, ?_⟩
  rw [nth_T (W.getD (n - 4) 0 - 1) (by omega), nth_T (n - 1) (by omega)]
  exact isPrimeB_sound _ hsB
