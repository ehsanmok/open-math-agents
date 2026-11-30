import OMAReductions.R_oeis_a103783_R1
import Mathlib.Tactic
-- Step oeis-a103783.R1.H1: hypothesis H1 of reduction oeis-a103783.R1
-- Credit: @ehsanmok
-- Nat.nth Nat.Prime via Nat.nth_count and a kernel-decided prime count; primorial values by decide;
-- primality of the witnesses (least n per k) by norm_num.

namespace OMA.Aoeis_a103783Tab

theorem nth_eq (i p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := hc ▸ Nat.nth_count hp

set_option maxRecDepth 100000 in
theorem c2 : ∃ n : ℕ, 1 ≤ n ∧ n < OMA.S_oeis_a103783.pr 2 ^ 2 ∧
    (primorial (OMA.S_oeis_a103783.pr 2) * n - 1).Prime := by
  rw [show OMA.S_oeis_a103783.pr 2 = 3 from nth_eq 1 3 (by norm_num) (by decide +kernel),
    show primorial 3 = 6 by decide +kernel]
  exact ⟨1, by norm_num, by norm_num, by norm_num⟩

set_option maxRecDepth 100000 in
theorem c3 : ∃ n : ℕ, 1 ≤ n ∧ n < OMA.S_oeis_a103783.pr 3 ^ 2 ∧
    (primorial (OMA.S_oeis_a103783.pr 3) * n - 1).Prime := by
  rw [show OMA.S_oeis_a103783.pr 3 = 5 from nth_eq 2 5 (by norm_num) (by decide +kernel),
    show primorial 5 = 30 by decide +kernel]
  exact ⟨1, by norm_num, by norm_num, by norm_num⟩

set_option maxRecDepth 100000 in
theorem c4 : ∃ n : ℕ, 1 ≤ n ∧ n < OMA.S_oeis_a103783.pr 4 ^ 2 ∧
    (primorial (OMA.S_oeis_a103783.pr 4) * n - 1).Prime := by
  rw [show OMA.S_oeis_a103783.pr 4 = 7 from nth_eq 3 7 (by norm_num) (by decide +kernel),
    show primorial 7 = 210 by decide +kernel]
  exact ⟨2, by norm_num, by norm_num, by norm_num⟩

set_option maxRecDepth 100000 in
theorem c5 : ∃ n : ℕ, 1 ≤ n ∧ n < OMA.S_oeis_a103783.pr 5 ^ 2 ∧
    (primorial (OMA.S_oeis_a103783.pr 5) * n - 1).Prime := by
  rw [show OMA.S_oeis_a103783.pr 5 = 11 from nth_eq 4 11 (by norm_num) (by decide +kernel),
    show primorial 11 = 2310 by decide +kernel]
  exact ⟨1, by norm_num, by norm_num, by norm_num⟩

set_option maxRecDepth 100000 in
theorem c6 : ∃ n : ℕ, 1 ≤ n ∧ n < OMA.S_oeis_a103783.pr 6 ^ 2 ∧
    (primorial (OMA.S_oeis_a103783.pr 6) * n - 1).Prime := by
  rw [show OMA.S_oeis_a103783.pr 6 = 13 from nth_eq 5 13 (by norm_num) (by decide +kernel),
    show primorial 13 = 30030 by decide +kernel]
  exact ⟨1, by norm_num, by norm_num, by norm_num⟩

set_option maxRecDepth 100000 in
theorem c7 : ∃ n : ℕ, 1 ≤ n ∧ n < OMA.S_oeis_a103783.pr 7 ^ 2 ∧
    (primorial (OMA.S_oeis_a103783.pr 7) * n - 1).Prime := by
  rw [show OMA.S_oeis_a103783.pr 7 = 17 from nth_eq 6 17 (by norm_num) (by decide +kernel),
    show primorial 17 = 510510 by decide +kernel]
  exact ⟨2, by norm_num, by norm_num, by norm_num⟩

set_option maxRecDepth 100000 in
theorem c8 : ∃ n : ℕ, 1 ≤ n ∧ n < OMA.S_oeis_a103783.pr 8 ^ 2 ∧
    (primorial (OMA.S_oeis_a103783.pr 8) * n - 1).Prime := by
  rw [show OMA.S_oeis_a103783.pr 8 = 19 from nth_eq 7 19 (by norm_num) (by decide +kernel),
    show primorial 19 = 9699690 by decide +kernel]
  exact ⟨2, by norm_num, by norm_num, by norm_num⟩

set_option maxRecDepth 100000 in
theorem c9 : ∃ n : ℕ, 1 ≤ n ∧ n < OMA.S_oeis_a103783.pr 9 ^ 2 ∧
    (primorial (OMA.S_oeis_a103783.pr 9) * n - 1).Prime := by
  rw [show OMA.S_oeis_a103783.pr 9 = 23 from nth_eq 8 23 (by norm_num) (by decide +kernel),
    show primorial 23 = 223092870 by decide +kernel]
  exact ⟨3, by norm_num, by norm_num, by norm_num⟩

set_option maxRecDepth 100000 in
theorem c10 : ∃ n : ℕ, 1 ≤ n ∧ n < OMA.S_oeis_a103783.pr 10 ^ 2 ∧
    (primorial (OMA.S_oeis_a103783.pr 10) * n - 1).Prime := by
  rw [show OMA.S_oeis_a103783.pr 10 = 29 from nth_eq 9 29 (by norm_num) (by decide +kernel),
    show primorial 29 = 6469693230 by decide +kernel]
  exact ⟨6, by norm_num, by norm_num, by norm_num⟩

end OMA.Aoeis_a103783Tab

theorem OMA.solution : OMA.R_oeis_a103783_R1.H1 := by
  intro k hk1 hk2
  interval_cases k
  exacts [OMA.Aoeis_a103783Tab.c2, OMA.Aoeis_a103783Tab.c3, OMA.Aoeis_a103783Tab.c4, OMA.Aoeis_a103783Tab.c5, OMA.Aoeis_a103783Tab.c6, OMA.Aoeis_a103783Tab.c7, OMA.Aoeis_a103783Tab.c8, OMA.Aoeis_a103783Tab.c9, OMA.Aoeis_a103783Tab.c10]
