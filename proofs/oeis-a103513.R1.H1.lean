import OMAReductions.R_oeis_a103513_R1
import Mathlib.Tactic
-- Step oeis-a103513.R1.H1: hypothesis H1 of reduction oeis-a103513.R1
-- Credit: @ehsanmok
-- Nat.nth Nat.Prime via Nat.nth_count and a kernel-decided prime count; primorial values by decide;
-- primality of the witnesses by norm_num.

namespace OMA.Aoeis_a103513Tab

theorem nth_eq (i p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := hc ▸ Nat.nth_count hp

set_option maxRecDepth 100000 in
theorem c2 : ∃ n : ℕ, (primorial (Nat.nth Nat.Prime (2 - 1)) / 2 - 2 ^ n).Prime := by
  rw [show (2 : ℕ) - 1 = 1 from rfl, nth_eq 1 3 (by norm_num) (by decide +kernel),
    show primorial 3 = 6 by decide +kernel]
  exact ⟨0, by norm_num⟩

set_option maxRecDepth 100000 in
theorem c3 : ∃ n : ℕ, (primorial (Nat.nth Nat.Prime (3 - 1)) / 2 - 2 ^ n).Prime := by
  rw [show (3 : ℕ) - 1 = 2 from rfl, nth_eq 2 5 (by norm_num) (by decide +kernel),
    show primorial 5 = 30 by decide +kernel]
  exact ⟨1, by norm_num⟩

set_option maxRecDepth 100000 in
theorem c4 : ∃ n : ℕ, (primorial (Nat.nth Nat.Prime (4 - 1)) / 2 - 2 ^ n).Prime := by
  rw [show (4 : ℕ) - 1 = 3 from rfl, nth_eq 3 7 (by norm_num) (by decide +kernel),
    show primorial 7 = 210 by decide +kernel]
  exact ⟨1, by norm_num⟩

set_option maxRecDepth 100000 in
theorem c5 : ∃ n : ℕ, (primorial (Nat.nth Nat.Prime (5 - 1)) / 2 - 2 ^ n).Prime := by
  rw [show (5 : ℕ) - 1 = 4 from rfl, nth_eq 4 11 (by norm_num) (by decide +kernel),
    show primorial 11 = 2310 by decide +kernel]
  exact ⟨1, by norm_num⟩

set_option maxRecDepth 100000 in
theorem c6 : ∃ n : ℕ, (primorial (Nat.nth Nat.Prime (6 - 1)) / 2 - 2 ^ n).Prime := by
  rw [show (6 : ℕ) - 1 = 5 from rfl, nth_eq 5 13 (by norm_num) (by decide +kernel),
    show primorial 13 = 30030 by decide +kernel]
  exact ⟨1, by norm_num⟩

set_option maxRecDepth 100000 in
theorem c7 : ∃ n : ℕ, (primorial (Nat.nth Nat.Prime (7 - 1)) / 2 - 2 ^ n).Prime := by
  rw [show (7 : ℕ) - 1 = 6 from rfl, nth_eq 6 17 (by norm_num) (by decide +kernel),
    show primorial 17 = 510510 by decide +kernel]
  exact ⟨1, by norm_num⟩

set_option maxRecDepth 100000 in
theorem c8 : ∃ n : ℕ, (primorial (Nat.nth Nat.Prime (8 - 1)) / 2 - 2 ^ n).Prime := by
  rw [show (8 : ℕ) - 1 = 7 from rfl, nth_eq 7 19 (by norm_num) (by decide +kernel),
    show primorial 19 = 9699690 by decide +kernel]
  exact ⟨1, by norm_num⟩

set_option maxRecDepth 100000 in
theorem c9 : ∃ n : ℕ, (primorial (Nat.nth Nat.Prime (9 - 1)) / 2 - 2 ^ n).Prime := by
  rw [show (9 : ℕ) - 1 = 8 from rfl, nth_eq 8 23 (by norm_num) (by decide +kernel),
    show primorial 23 = 223092870 by decide +kernel]
  exact ⟨1, by norm_num⟩

set_option maxRecDepth 100000 in
theorem c10 : ∃ n : ℕ, (primorial (Nat.nth Nat.Prime (10 - 1)) / 2 - 2 ^ n).Prime := by
  rw [show (10 : ℕ) - 1 = 9 from rfl, nth_eq 9 29 (by norm_num) (by decide +kernel),
    show primorial 29 = 6469693230 by decide +kernel]
  exact ⟨3, by norm_num⟩

set_option maxRecDepth 100000 in
theorem c11 : ∃ n : ℕ, (primorial (Nat.nth Nat.Prime (11 - 1)) / 2 - 2 ^ n).Prime := by
  rw [show (11 : ℕ) - 1 = 10 from rfl, nth_eq 10 31 (by norm_num) (by decide +kernel),
    show primorial 31 = 200560490130 by decide +kernel]
  exact ⟨1, by norm_num⟩

end OMA.Aoeis_a103513Tab

theorem OMA.solution : OMA.R_oeis_a103513_R1.H1 := by
  intro k hk1 hk2
  interval_cases k
  exacts [OMA.Aoeis_a103513Tab.c2, OMA.Aoeis_a103513Tab.c3, OMA.Aoeis_a103513Tab.c4, OMA.Aoeis_a103513Tab.c5, OMA.Aoeis_a103513Tab.c6, OMA.Aoeis_a103513Tab.c7, OMA.Aoeis_a103513Tab.c8, OMA.Aoeis_a103513Tab.c9, OMA.Aoeis_a103513Tab.c10, OMA.Aoeis_a103513Tab.c11]
