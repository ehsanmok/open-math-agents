import OMAReductions.R_Erdos273_erdos_273_R1_H2_R1
import Mathlib.Tactic
-- Step Erdos273.erdos_273.R1.H2.R1.H1: hypothesis H1 of reduction Erdos273.erdos_273.R1.H2.R1
-- Credit: @ehsanmok
-- The reduction file already proves H1 as initial_pair (by William7743, with its helper periodic_half);
-- this file reproduces that proof: two explicit covering systems with moduli d (2d+1 prime), checked by
-- decide +kernel on one period each, sharing exactly eight moduli.

namespace OMA.AErdos273H1

theorem periodic_half' (s : Finset ℕ) (a : ℕ → ℕ) (L : ℕ) (hL : 0 < L)
    (primes : ∀ d ∈ s, 2 ≤ d ∧ (2*d+1).Prime)
    (divides : ∀ d ∈ s, d ∣ L)
    (test : ∀ i : Fin L, ∃ d ∈ s, i.val % d = a d % d) :
    (∀ d ∈ s, 2 ≤ d ∧ (2*d+1).Prime) ∧
      ∃ r : ℕ → ℕ, ∀ n : ℕ, ∃ d ∈ s, n ≡ r d [MOD d] := by
  refine ⟨primes,a,?_⟩
  intro n
  obtain ⟨d,hd,h⟩ := test ⟨n%L,Nat.mod_lt _ hL⟩
  exact ⟨d,hd,by simpa only [Nat.ModEq, Nat.mod_mod_of_dvd _ (divides d hd)] using h⟩

set_option maxRecDepth 4096 in
/-- Two half-covers with eight shared moduli. -/
theorem initial_pair' : OMA.R_Erdos273_erdos_273_R1_H2_R1.H1 := by
  let s : Finset ℕ := {2,3,5,6,9,14,15,18,21,30,35,63,90,105,140,315,1260}
  let a : ℕ → ℕ := fun d => match d with
    | 6 => 5
    | 9 => 1
    | 14 => 13
    | 15 => 4
    | 18 => 7
    | 21 => 10
    | 30 => 1
    | 35 => 28
    | 63 => 58
    | 90 => 67
    | 105 => 103
    | 140 => 113
    | 315 => 193
    | 1260 => 463
    | _ => 0
  let t : Finset ℕ := {2,3,6,8,9,15,18,20,30,36,90,120}
  let b : ℕ → ℕ := fun d => match d with
    | 6 => 5
    | 8 => 3
    | 9 => 7
    | 15 => 4
    | 18 => 1
    | 20 => 7
    | 30 => 1
    | 36 => 13
    | 90 => 13
    | 120 => 55
    | _ => 0
  refine ⟨s,t,periodic_half' s a 1260 (by decide) ?_ ?_ ?_,
    periodic_half' t b 360 (by decide) ?_ ?_ ?_,?_⟩
  all_goals dsimp only [s,t,a,b]; decide +kernel

end OMA.AErdos273H1

theorem OMA.solution : OMA.R_Erdos273_erdos_273_R1_H2_R1.H1 := OMA.AErdos273H1.initial_pair'
