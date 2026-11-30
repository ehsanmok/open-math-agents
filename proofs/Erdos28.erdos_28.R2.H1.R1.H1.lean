import OMAReductions.R_Erdos28_erdos_28_R2_H1_R1
-- Step Erdos28.erdos_28.R2.H1.R1.H1: hypothesis H1 of reduction Erdos28.erdos_28.R2.H1.R1
-- Credit: @ehsanmok
-- The reduction file already proves H1 as dyadic_formula := sumRep_eq (by William7743); this file reproduces
-- that proof: for m < 2k only pairs inside old and mixed old/fresh pairs sum to m, and each mixed pair is
-- counted in both orders.

open AdditiveCombinatorics Finset
open scoped Classical Pointwise BigOperators

namespace OMA.AErdos28H1

theorem sumRep_eq' (S : Finset ℕ) (k m : ℕ) (hm : m < 2 * k) :
    let old := S.filter (· < k)
    let fresh := S.filter (fun b => k ≤ b ∧ b < 2 * k)
    sumRep (S : Set ℕ) m = sumRep (old : Set ℕ) m +
      2 * (fresh.filter (fun b => b ≤ m ∧ m - b ∈ old)).card := by
  classical
  dsimp only
  let old := S.filter (· < k)
  let fresh := S.filter (fun b => k ≤ b ∧ b < 2 * k)
  let eligible := fresh.filter (fun b => b ≤ m ∧ m - b ∈ old)
  change sumRep (S : Set ℕ) m = sumRep (old : Set ℕ) m + 2 * eligible.card
  rw [sumRep_def, sumRep_def]
  let representations (A : Set ℕ) := (HasAntidiagonal.antidiagonal m).filter
    (fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ A)
  let oldPairs := representations (old : Set ℕ)
  let left : ℕ ↪ ℕ × ℕ := ⟨fun b => (b, m - b), fun _ _ h => congrArg Prod.fst h⟩
  let right : ℕ ↪ ℕ × ℕ := ⟨fun b => (m - b, b), fun _ _ h => congrArg Prod.snd h⟩
  have hold (b : ℕ) : b ∈ old ↔ b ∈ S ∧ b < k := mem_filter
  have hfresh (b : ℕ) :
      b ∈ eligible ↔ (b ∈ S ∧ k ≤ b ∧ b < 2 * k) ∧ (b ≤ m ∧ m - b ∈ old) := by
    simp only [eligible, fresh, mem_filter]
  have hleft (p : ℕ × ℕ) :
      p ∈ eligible.map left ↔ p.1 ∈ S ∧ k ≤ p.1 ∧ p.2 ∈ old ∧ p.1 + p.2 = m := by
    constructor
    · intro hp
      obtain ⟨b, hb, heq⟩ := mem_map.mp hp
      change (b, m - b) = p at heq
      subst p
      obtain ⟨⟨hS, hk, _⟩, hle, ho⟩ := (hfresh b).mp hb
      exact ⟨hS, hk, ho, by omega⟩
    · rintro ⟨hS, hk, ho, hs⟩
      exact mem_map.mpr ⟨p.1, (hfresh p.1).mpr ⟨⟨hS, hk, by omega⟩,
        by omega, by rwa [show m - p.1 = p.2 by omega]⟩,
        Prod.ext rfl (by change m - p.1 = p.2; omega)⟩
  have hright (p : ℕ × ℕ) :
      p ∈ eligible.map right ↔ p.2 ∈ S ∧ k ≤ p.2 ∧ p.1 ∈ old ∧ p.1 + p.2 = m := by
    constructor
    · intro hp
      obtain ⟨b, hb, heq⟩ := mem_map.mp hp
      change (m - b, b) = p at heq
      subst p
      obtain ⟨⟨hS, hk, _⟩, hle, ho⟩ := (hfresh b).mp hb
      exact ⟨hS, hk, ho, by omega⟩
    · rintro ⟨hS, hk, ho, hs⟩
      exact mem_map.mpr ⟨p.2, (hfresh p.2).mpr ⟨⟨hS, hk, by omega⟩,
        by omega, by rwa [show m - p.2 = p.1 by omega]⟩,
        Prod.ext (by change m - p.2 = p.1; omega) rfl⟩
  have hsplit : representations (S : Set ℕ) =
      oldPairs ∪ (eligible.map left ∪ eligible.map right) := by
    ext p
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal, mem_coe,
      mem_union, hleft, hright, oldPairs, representations]
    rw [hold p.1, hold p.2]
    constructor
    · rintro ⟨hs, ha, hb⟩
      by_cases h1 : k ≤ p.1
      · exact Or.inr (Or.inl ⟨ha, h1, ⟨hb, by omega⟩, hs⟩)
      by_cases h2 : k ≤ p.2
      · exact Or.inr (Or.inr ⟨hb, h2, ⟨ha, by omega⟩, hs⟩)
      exact Or.inl ⟨hs, ⟨ha, by omega⟩, ⟨hb, by omega⟩⟩
    · rintro (⟨hs, ⟨ha, _⟩, ⟨hb, _⟩⟩ | ⟨ha, _, ⟨hb, _⟩, hs⟩ | ⟨hb, _, ⟨ha, _⟩, hs⟩)
      all_goals exact ⟨hs, ha, hb⟩
  have hcross : Disjoint (eligible.map left) (eligible.map right) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    have hk := ((hleft p).mp hp).2.1
    have hlt := (hold p.1).mp ((hright p).mp hq).2.2.1
    omega
  have hdisj : Disjoint oldPairs (eligible.map left ∪ eligible.map right) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    change p ∈ representations (old : Set ℕ) at hp
    simp only [representations, mem_filter, mem_coe] at hp
    obtain ⟨ha, hb⟩ := hp.2
    have h1 := (hold p.1).mp ha
    have h2 := (hold p.2).mp hb
    rcases mem_union.mp hq with h | h
    · have hk := ((hleft p).mp h).2.1
      omega
    · have hk := ((hright p).mp h).2.1
      omega
  change (representations (S : Set ℕ)).card = oldPairs.card + 2 * eligible.card
  rw [hsplit, card_union_of_disjoint hdisj, card_union_of_disjoint hcross, card_map, card_map]
  omega


end OMA.AErdos28H1

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R2_H1_R1.H1 := OMA.AErdos28H1.sumRep_eq'
