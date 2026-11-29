import OMAReductions.R_oeis_a271983_R1
-- Step oeis-a271983.R1.H1: hypothesis H1 of reduction oeis-a271983.R1
-- Credit: @ehsanmok

theorem OMA.a271983_tot_two_mul (x : ℕ) (hx : Odd x) : Nat.totient (2 * x) = Nat.totient x := by
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr hx), Nat.totient_two, one_mul]

theorem OMA.a271983_aux (n m : ℕ) (hnm : n ≠ m)
    (hall : ∀ k : ℕ, Nat.totient k = Nat.totient n → k = n ∨ k = m) (h4 : n % 4 ≠ 0) :
    (Odd n ∧ Even m) ∨ (Even n ∧ Odd m) := by
  rcases Nat.even_or_odd n with hn | hn
  · have hk : Odd (n / 2) := by
      rw [Nat.odd_iff]; rw [Nat.even_iff] at hn; omega
    have h2 : 2 * (n / 2) = n := by rw [Nat.even_iff] at hn; omega
    have ht : Nat.totient (n / 2) = Nat.totient n := by
      rw [← OMA.a271983_tot_two_mul (n / 2) hk, h2]
    rcases hall (n / 2) ht with h | h
    · exfalso; rw [Nat.even_iff] at hn; omega
    · right; exact ⟨hn, h ▸ hk⟩
  · rcases hall (2 * n) (OMA.a271983_tot_two_mul n hn) with h | h
    · exfalso; rw [Nat.odd_iff] at hn; omega
    · left; exact ⟨hn, ⟨n, by omega⟩⟩

theorem OMA.solution : OMA.R_oeis_a271983_R1.H1 := by
  intro n m hnm htot hall h4
  rcases h4 with h4 | h4
  · exact OMA.a271983_aux n m hnm hall h4
  · have hall' : ∀ k : ℕ, Nat.totient k = Nat.totient m → k = m ∨ k = n := by
      intro k hk
      exact (hall k (hk.trans htot.symm)).symm
    rcases OMA.a271983_aux m n (Ne.symm hnm) hall' h4 with h | h
    · right; exact ⟨h.2, h.1⟩
    · left; exact ⟨h.2, h.1⟩
