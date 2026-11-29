import OMAReductions.R_oeis_a132991_R1
-- Step oeis-a132991.R1.H1: hypothesis H1 of reduction oeis-a132991.R1
-- Credit: @ehsanmok

open OMA.S_oeis_a132991

theorem OMA.a132991_R1_H1_nthP {n k : ℕ} (hp : n.Prime) (hc : Nat.count Nat.Prime n = k) :
    Nat.nth Nat.Prime k = n := by
  rw [← hc]; exact Nat.nth_count hp

theorem OMA.a132991_R1_H1_step (m p v : ℕ) (l : List ℕ) (hl : L m = l) (hp : Nat.nth Nat.Prime m = p)
    (hv : 0 < v ∧ v ∉ l ∧ v ∣ p + 1) (hmin : ∀ k < v, ¬ (0 < k ∧ k ∉ l ∧ k ∣ p + 1)) :
    L (m + 1) = l ++ [v] := by
  rw [L, hl, hp]
  congr 2
  exact le_antisymm (Nat.sInf_le hv)
    (le_csInf ⟨v, hv⟩ (fun k hk => not_lt.mp (fun h => hmin k h hk)))

theorem OMA.solution : OMA.R_oeis_a132991_R1.H1 := by
  have h0 : L 0 = [] := rfl
  have h1 := OMA.a132991_R1_H1_step 0 2 1 _ h0 Nat.nth_prime_zero_eq_two (by decide) (by decide)
  have h2 := OMA.a132991_R1_H1_step 1 3 2 _ h1 Nat.nth_prime_one_eq_three (by decide) (by decide)
  have h3 := OMA.a132991_R1_H1_step 2 5 3 _ h2 Nat.nth_prime_two_eq_five (by decide) (by decide)
  have h4 := OMA.a132991_R1_H1_step 3 7 4 _ h3 Nat.nth_prime_three_eq_seven (by decide) (by decide)
  have h5 := OMA.a132991_R1_H1_step 4 11 6 _ h4 Nat.nth_prime_four_eq_eleven (by decide) (by decide)
  have h6 := OMA.a132991_R1_H1_step 5 13 7 _ h5
    (OMA.a132991_R1_H1_nthP (by norm_num) (by decide)) (by decide) (by decide)
  have h7 := OMA.a132991_R1_H1_step 6 17 9 _ h6
    (OMA.a132991_R1_H1_nthP (by norm_num) (by decide)) (by decide) (by decide)
  have h8 := OMA.a132991_R1_H1_step 7 19 5 _ h7
    (OMA.a132991_R1_H1_nthP (by norm_num) (by decide)) (by decide) (by decide)
  have h9 := OMA.a132991_R1_H1_step 8 23 8 _ h8
    (OMA.a132991_R1_H1_nthP (by norm_num) (by decide)) (by decide) (by decide)
  have h10 := OMA.a132991_R1_H1_step 9 29 10 _ h9
    (OMA.a132991_R1_H1_nthP (by norm_num) (by decide)) (by decide) (by decide)
  have h11 := OMA.a132991_R1_H1_step 10 31 16 _ h10
    (OMA.a132991_R1_H1_nthP (by norm_num) (by decide)) (by decide) (by decide)
  show (L 11).getD (11 - 1) 0 = 16
  rw [h11]
  rfl
