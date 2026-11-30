import OMAReductions.R_arxiv_2610_21210_R1
import Mathlib
-- Step arxiv-2610.21210.R1.H1: hypothesis H1 of reduction arxiv-2610.21210.R1
-- Credit: @ehsanmok
-- Idea: the witness is the planar hypohamiltonian graph of order 34 found by Tsai,
-- arXiv:2403.18384 (House of Graphs 51071). Planarity: an integer straight-line drawing
-- (Tutte embedding, scaled), checked by orientation tests. Non-Hamiltonicity: a pruned
-- exhaustive search proved sound and run in the kernel. Each vertex-deleted subgraph:
-- an explicit Hamiltonian cycle.

namespace OMA.AHypo34

def NB : List (List Nat) := [[5, 10, 19], [4, 11, 18], [7, 13, 18], [6, 12, 19], [1, 7, 15], [0, 6, 14], [3, 5, 17], [2, 4, 16], [14, 17, 31], [15, 16, 30], [0, 11, 26], [1, 10, 27], [3, 21, 28], [2, 20, 29], [5, 8, 26], [4, 9, 27], [7, 9, 29], [6, 8, 28], [1, 2, 26], [0, 3, 27], [13, 26, 31], [12, 27, 30], [25, 32, 33], [24, 32, 33], [23, 28, 31], [22, 29, 30], [10, 14, 18, 20], [11, 15, 19, 21], [12, 17, 24, 33], [13, 16, 25, 32], [9, 21, 25, 33], [8, 20, 24, 32], [22, 23, 29, 31], [22, 23, 28, 30]]

def PT : List (Int × Int) := [(-76, -161), (170, -30), (527, 25), (-194, -62), (183, 115), (-160, -212), (-238, -148), (311, 212), (-445, -361), (50, 329), (31, -211), (58, -67), (-245, 23), (1000, 0), (-164, -327), (68, 162), (223, 497), (-362, -169), (269, -137), (-99, -61), (309, -951), (-138, 130), (-430, 479), (-602, 246), (-604, -114), (-88, 586), (111, -407), (-28, 41), (-401, 1), (309, 951), (-143, 327), (-809, -588), (-809, 588), (-394, 263)]

def CY : List (Nat × List Nat) := [
  (1, [4, 7, 16, 9, 15, 27, 19, 3, 6, 5, 14, 8, 17, 28, 12, 21, 30, 25, 29, 32, 22, 33, 23, 24, 31, 20, 13, 2, 18, 26, 10, 11, 1]),
  (0, [5, 6, 17, 8, 14, 26, 18, 2, 7, 4, 15, 9, 16, 29, 13, 20, 31, 24, 28, 33, 23, 32, 22, 25, 30, 21, 12, 3, 19, 27, 11, 10, 0]),
  (0, [5, 14, 8, 17, 6, 3, 19, 27, 15, 4, 7, 16, 9, 30, 21, 12, 28, 24, 31, 32, 23, 33, 22, 25, 29, 13, 20, 26, 18, 1, 11, 10, 0]),
  (0, [5, 6, 17, 8, 14, 26, 10, 11, 1, 18, 2, 7, 4, 15, 9, 16, 29, 13, 20, 31, 24, 23, 32, 22, 25, 30, 33, 28, 12, 21, 27, 19, 0]),
  (0, [5, 6, 3, 12, 21, 30, 25, 22, 32, 29, 13, 20, 31, 24, 23, 33, 28, 17, 8, 14, 26, 10, 11, 1, 18, 2, 7, 16, 9, 15, 27, 19, 0]),
  (0, [10, 11, 1, 4, 7, 2, 18, 26, 14, 8, 17, 6, 3, 12, 21, 30, 25, 22, 32, 23, 33, 28, 24, 31, 20, 13, 29, 16, 9, 15, 27, 19, 0]),
  (0, [5, 14, 8, 17, 28, 12, 3, 19, 27, 21, 30, 25, 22, 33, 23, 24, 31, 32, 29, 13, 20, 26, 18, 2, 7, 16, 9, 15, 4, 1, 11, 10, 0]),
  (0, [5, 6, 3, 12, 21, 30, 25, 22, 32, 29, 16, 9, 15, 4, 1, 18, 2, 13, 20, 31, 24, 23, 33, 28, 17, 8, 14, 26, 10, 11, 27, 19, 0]),
  (0, [5, 14, 26, 10, 11, 1, 18, 2, 7, 4, 15, 9, 16, 29, 13, 20, 31, 24, 23, 32, 22, 25, 30, 33, 28, 17, 6, 3, 12, 21, 27, 19, 0]),
  (0, [5, 6, 3, 12, 21, 30, 25, 22, 33, 23, 24, 28, 17, 8, 14, 26, 10, 11, 1, 18, 2, 13, 20, 31, 32, 29, 16, 7, 4, 15, 27, 19, 0]),
  (0, [5, 6, 3, 12, 21, 30, 9, 15, 4, 7, 16, 29, 25, 22, 32, 31, 24, 23, 33, 28, 17, 8, 14, 26, 20, 13, 2, 18, 1, 11, 27, 19, 0]),
  (0, [5, 6, 3, 19, 27, 15, 9, 16, 7, 4, 1, 18, 2, 13, 20, 31, 24, 23, 32, 29, 25, 22, 33, 30, 21, 12, 28, 17, 8, 14, 26, 10, 0]),
  (0, [5, 6, 3, 19, 27, 21, 30, 9, 15, 4, 7, 16, 29, 25, 22, 32, 31, 24, 23, 33, 28, 17, 8, 14, 26, 20, 13, 2, 18, 1, 11, 10, 0]),
  (0, [5, 6, 3, 19, 27, 21, 12, 28, 17, 8, 14, 26, 20, 31, 24, 23, 32, 22, 33, 30, 25, 29, 16, 9, 15, 4, 7, 2, 18, 1, 11, 10, 0]),
  (0, [5, 6, 3, 12, 21, 30, 25, 29, 32, 22, 33, 23, 24, 28, 17, 8, 31, 20, 13, 2, 7, 16, 9, 15, 4, 1, 18, 26, 10, 11, 27, 19, 0]),
  (0, [5, 6, 3, 12, 21, 30, 9, 16, 7, 4, 1, 18, 2, 13, 20, 31, 24, 23, 32, 29, 25, 22, 33, 28, 17, 8, 14, 26, 10, 11, 27, 19, 0]),
  (0, [5, 6, 3, 19, 27, 21, 12, 28, 17, 8, 14, 26, 20, 13, 29, 25, 22, 32, 31, 24, 23, 33, 30, 9, 15, 4, 7, 2, 18, 1, 11, 10, 0]),
  (0, [5, 6, 3, 19, 27, 15, 4, 7, 16, 9, 30, 21, 12, 28, 24, 23, 33, 22, 25, 29, 32, 31, 8, 14, 26, 20, 13, 2, 18, 1, 11, 10, 0]),
  (0, [5, 6, 3, 12, 21, 30, 9, 16, 7, 2, 13, 20, 31, 24, 23, 32, 29, 25, 22, 33, 28, 17, 8, 14, 26, 10, 11, 1, 4, 15, 27, 19, 0]),
  (0, [5, 6, 3, 12, 21, 27, 11, 1, 18, 2, 7, 4, 15, 9, 16, 29, 13, 20, 31, 24, 23, 32, 22, 25, 30, 33, 28, 17, 8, 14, 26, 10, 0]),
  (0, [5, 6, 17, 28, 24, 23, 32, 31, 8, 14, 26, 10, 11, 1, 18, 2, 13, 29, 25, 22, 33, 30, 9, 16, 7, 4, 15, 27, 21, 12, 3, 19, 0]),
  (0, [5, 6, 3, 12, 28, 17, 8, 14, 26, 10, 11, 1, 18, 2, 13, 20, 31, 24, 23, 32, 29, 25, 22, 33, 30, 9, 16, 7, 4, 15, 27, 19, 0]),
  (0, [5, 6, 17, 8, 14, 26, 10, 11, 1, 18, 2, 13, 20, 31, 24, 28, 33, 23, 32, 29, 25, 30, 9, 16, 7, 4, 15, 27, 21, 12, 3, 19, 0]),
  (0, [5, 6, 17, 8, 14, 26, 10, 11, 1, 18, 2, 13, 20, 31, 24, 28, 33, 22, 32, 29, 25, 30, 9, 16, 7, 4, 15, 27, 21, 12, 3, 19, 0]),
  (0, [5, 6, 3, 12, 28, 17, 8, 14, 26, 10, 11, 1, 18, 2, 7, 4, 15, 9, 16, 29, 13, 20, 31, 32, 23, 33, 22, 25, 30, 21, 27, 19, 0]),
  (0, [5, 6, 3, 12, 21, 30, 9, 15, 4, 1, 18, 2, 7, 16, 29, 13, 20, 31, 24, 23, 32, 22, 33, 28, 17, 8, 14, 26, 10, 11, 27, 19, 0]),
  (0, [5, 14, 8, 17, 6, 3, 19, 27, 15, 4, 7, 16, 9, 30, 21, 12, 28, 24, 23, 33, 22, 25, 29, 32, 31, 20, 13, 2, 18, 1, 11, 10, 0]),
  (0, [5, 6, 17, 8, 14, 26, 10, 11, 1, 18, 2, 7, 4, 15, 9, 16, 29, 13, 20, 31, 24, 28, 33, 23, 32, 22, 25, 30, 21, 12, 3, 19, 0]),
  (0, [5, 6, 17, 8, 14, 26, 10, 11, 1, 18, 2, 13, 20, 31, 24, 23, 32, 29, 25, 22, 33, 30, 9, 16, 7, 4, 15, 27, 21, 12, 3, 19, 0]),
  (0, [5, 6, 17, 8, 14, 26, 10, 11, 1, 18, 2, 13, 20, 31, 24, 28, 33, 23, 32, 22, 25, 30, 9, 16, 7, 4, 15, 27, 21, 12, 3, 19, 0]),
  (0, [5, 14, 8, 17, 6, 3, 19, 27, 21, 12, 28, 24, 31, 32, 23, 33, 22, 25, 29, 13, 20, 26, 18, 2, 7, 16, 9, 15, 4, 1, 11, 10, 0]),
  (0, [5, 14, 8, 17, 6, 3, 19, 27, 21, 12, 28, 24, 23, 32, 22, 33, 30, 25, 29, 13, 20, 26, 18, 2, 7, 16, 9, 15, 4, 1, 11, 10, 0]),
  (0, [5, 6, 3, 12, 28, 17, 8, 14, 26, 10, 11, 1, 18, 2, 7, 4, 15, 9, 16, 29, 13, 20, 31, 24, 23, 33, 22, 25, 30, 21, 27, 19, 0]),
  (0, [5, 6, 3, 12, 28, 17, 8, 14, 26, 10, 11, 1, 18, 2, 7, 4, 15, 9, 16, 29, 13, 20, 31, 24, 23, 32, 22, 25, 30, 21, 27, 19, 0])]

def nbN (i : Nat) : List Nat := NB.getD i []

def R (a b : Nat) : Prop := b ∈ nbN a

theorem nbN_eq_nil {a : Nat} (h : 34 ≤ a) : nbN a = [] := by
  unfold nbN
  apply List.getD_eq_default
  simp [NB]
  omega

theorem sym_check : ((List.range 34).all fun a => (nbN a).all fun b =>
    decide (b < 34) && (nbN b).contains a && !(a == b)) = true := by
  decide +kernel

theorem nb_facts {a b : Nat} (h : b ∈ nbN a) : a ∈ nbN b ∧ b < 34 ∧ a ≠ b := by
  have ha : a < 34 := by
    by_contra hc
    rw [nbN_eq_nil (by omega)] at h
    simp at h
  have h1 := List.all_eq_true.mp sym_check a (List.mem_range.mpr ha)
  have h2 := List.all_eq_true.mp h1 b h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, Bool.not_eq_true',
    beq_eq_false_iff_ne] at h2
  exact ⟨h2.1.2, h2.1.1, h2.2⟩

theorem R_symm (a b : Nat) (h : R a b) : R b a := (nb_facts h).1

/-- The planar hypohamiltonian graph of order 34 (House of Graphs 51071). -/
def G : SimpleGraph (Fin 34) where
  Adj u v := v.val ∈ nbN u.val
  symm := ⟨fun _ _ h => (nb_facts h).1⟩
  loopless := ⟨fun _ h => (nb_facts h).2.2 rfl⟩

/-! Paths given by lists. -/

def PathTo {β : Type*} (r : β → β → Prop) (t : β) : β → List β → Prop
  | u, [] => u = t
  | u, w :: l => r u w ∧ PathTo r t w l

theorem PathTo.mem {β : Type*} {r : β → β → Prop} {t : β} :
    ∀ {u : β} {l : List β}, PathTo r t u l → l ≠ [] → t ∈ l
  | _, [], _, h => absurd rfl h
  | _, w :: l, h, _ => by
    cases l with
    | nil =>
      have h2 : w = t := h.2
      rw [h2]
      exact List.mem_singleton_self t
    | cons x l => exact List.mem_cons_of_mem _ (PathTo.mem h.2 (List.cons_ne_nil _ _))

theorem two_nb {r : Nat → Nat → Prop} (hs : ∀ a b, r a b → r b a) {t x : Nat} (hx : x ≠ t) :
    ∀ {w : Nat} {l : List Nat}, PathTo r t w l → (w :: l).Nodup → x ∈ l →
      ∃ y1 y2, y1 ≠ y2 ∧ r x y1 ∧ r x y2 ∧ y1 ∈ w :: l ∧ y2 ∈ w :: l
  | _, [], _, _, hm => absurd hm List.not_mem_nil
  | w, a :: l, h, hnd, hm => by
    rcases List.mem_cons.mp hm with hxa | hm'
    · subst hxa
      cases l with
      | nil => exact absurd h.2 hx
      | cons b l =>
        refine ⟨w, b, ?_, hs _ _ h.1, h.2.1, List.mem_cons_self, ?_⟩
        · intro hwb
          subst hwb
          exact (List.nodup_cons.mp hnd).1 (by simp)
        · simp
    · obtain ⟨y1, y2, hne, h1, h2, m1, m2⟩ := two_nb hs hx h.2 (List.nodup_cons.mp hnd).2 hm'
      exact ⟨y1, y2, hne, h1, h2, List.mem_cons_of_mem _ m1, List.mem_cons_of_mem _ m2⟩

/-! The pruned exhaustive search for a Hamiltonian cycle. -/

def avail (m y : Nat) : Bool := y == 0 || !m.testBit y

def two (m x : Nat) : Bool :=
  (nbN x).any fun y1 => avail m y1 && (nbN x).any fun y2 => avail m y2 && y1 != y2

def pr (m cur w : Nat) : Bool :=
  (nbN cur).all fun x => x == w || x == 0 || m.testBit x || two m x

def srch : Nat → Nat → Nat → Bool
  | 0, cur, _ => !((nbN cur).contains 0)
  | k + 1, cur, m => (nbN cur).all fun w => m.testBit w || !pr m cur w || srch k w (m ||| 2 ^ w)

def Inv (k cur m : Nat) (l : List Nat) : Prop :=
  PathTo R 0 cur l ∧ l.length = k + 1 ∧ l.Nodup ∧ (∀ x ∈ l, x = 0 ∨ m.testBit x = false) ∧
    (∀ x, x < 34 → m.testBit x = false → x ∈ l)

theorem testBit_or_pow (m w x : Nat) :
    (m ||| 2 ^ w).testBit x = (m.testBit x || decide (w = x)) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]

theorem srch_sound (k : Nat) : ∀ cur m l, srch k cur m = true → ¬ Inv k cur m l := by
  induction k with
  | zero =>
    intro cur m l hs hI
    obtain ⟨hp, hlen, -, -, -⟩ := hI
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp at hlen
    swap
    · simp at hlen
    · have h1 : a ∈ nbN cur := hp.1
      have h2 : a = 0 := hp.2
      subst h2
      have h3 : (nbN cur).contains 0 = false := by simpa [srch] using hs
      rw [List.contains_iff_mem.mpr h1] at h3
      cases h3
  | succ k ih =>
    intro cur m l hs hI
    obtain ⟨hp, hlen, hnd, hl, hcov⟩ := hI
    rcases l with _ | ⟨w, l'⟩
    · simp at hlen
    · have hw : w ∈ nbN cur := hp.1
      have hp' : PathTo R 0 w l' := hp.2
      have hl'ne : l' ≠ [] := by
        intro h
        subst h
        simp at hlen
      have h0 : 0 ∈ l' := PathTo.mem hp' hl'ne
      have hwl' : w ∉ l' := (List.nodup_cons.mp hnd).1
      have hw0 : w ≠ 0 := fun h => hwl' (h ▸ h0)
      have hwb : m.testBit w = false := by
        rcases hl w List.mem_cons_self with h | h
        · exact absurd h hw0
        · exact h
      have av : ∀ y ∈ w :: l', avail m y = true := by
        intro y hy
        rcases hl y hy with h | h
        · simp [avail, h]
        · simp [avail, h]
      have hpr : pr m cur w = true := by
        unfold pr
        rw [List.all_eq_true]
        intro x hx
        by_cases hxw : x = w
        · simp [hxw]
        by_cases hx0 : x = 0
        · simp [hx0]
        cases hbx : m.testBit x
        · have hxlt : x < 34 := (nb_facts hx).2.1
          have hxl : x ∈ w :: l' := hcov x hxlt hbx
          have hxl' : x ∈ l' := by
            rcases List.mem_cons.mp hxl with h | h
            · exact absurd h hxw
            · exact h
          obtain ⟨y1, y2, hne, h1, h2, m1, m2⟩ := two_nb R_symm hx0 hp' hnd hxl'
          have htwo : two m x = true := by
            unfold two
            rw [List.any_eq_true]
            refine ⟨y1, h1, ?_⟩
            rw [Bool.and_eq_true, List.any_eq_true]
            refine ⟨av y1 m1, y2, h2, ?_⟩
            simp [av y2 m2, hne]
          simp [htwo]
        · simp
      have hall : (m.testBit w || !pr m cur w || srch k w (m ||| 2 ^ w)) = true := by
        simp only [srch] at hs
        exact List.all_eq_true.mp hs w hw
      have hs' : srch k w (m ||| 2 ^ w) = true := by
        simpa [hwb, hpr] using hall
      apply ih w _ l' hs'
      refine ⟨hp', by simpa using hlen, (List.nodup_cons.mp hnd).2, ?_, ?_⟩
      · intro x hx
        have hxw : w ≠ x := fun h => hwl' (h ▸ hx)
        rcases hl x (List.mem_cons_of_mem _ hx) with h | h
        · exact Or.inl h
        · right
          rw [testBit_or_pow, h]
          simp [hxw]
      · intro x hxlt hb
        rw [testBit_or_pow] at hb
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hb
        rcases List.mem_cons.mp (hcov x hxlt hb.1) with h | h
        · exact absurd h.symm hb.2
        · exact h

theorem srch_check : srch 33 0 1 = true := by
  decide +kernel

theorem walk_path {u v : Fin 34} (p : G.Walk u v) :
    PathTo R v.val u.val (p.support.tail.map Fin.val) := by
  induction p with
  | nil => exact rfl
  | cons h p ih =>
    rw [SimpleGraph.Walk.support_cons, List.tail_cons, (SimpleGraph.Walk.cons_tail_support p).symm,
      List.map_cons]
    exact ⟨h, ih⟩

theorem not_ham : ¬ G.IsHamiltonian := by
  intro hG
  obtain ⟨c, hc⟩ := hG.exists_isHamiltonianCycle (0 : Fin 34)
  have hlen : c.length = 34 := by simpa using hc.length_eq
  have hcount := (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.mp
    hc).2
  apply srch_sound 33 0 1 (c.support.tail.map Fin.val) srch_check
  refine ⟨walk_path c, ?_, hc.isCycle.support_nodup.map Fin.val_injective, ?_, ?_⟩
  · rw [List.length_map, List.length_tail, SimpleGraph.Walk.length_support, hlen]
  · intro x _
    rcases x with _ | x
    · exact Or.inl rfl
    · right
      simp [Nat.testBit_succ]
  · intro x hx _
    have h1 := hcount ⟨x, hx⟩
    have h2 : (⟨x, hx⟩ : Fin 34) ∈ c.support.tail := List.count_pos_iff.mp (by omega)
    exact List.mem_map_of_mem h2

/-! Hamiltonian cycles from lists. -/

theorem exists_walk {β : Type*} (H : SimpleGraph β) (t : β) :
    ∀ (u : β) (l : List β), PathTo H.Adj t u l → ∃ p : H.Walk u t, p.support = u :: l
  | u, [], h => by
    have h' : u = t := h
    subst h'
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | u, w :: l, h => by
    obtain ⟨p, hp⟩ := exists_walk H t w l h.2
    exact ⟨SimpleGraph.Walk.cons h.1 p, by rw [SimpleGraph.Walk.support_cons, hp]⟩

theorem ham_of_list {β : Type*} {_ : Fintype β} {_ : DecidableEq β} (H : SimpleGraph β)
    (u : β) (l : List β) (hp : PathTo H.Adj u u l) (hnd : l.Nodup) (hcov : ∀ x, x ∈ l)
    (h3 : 3 ≤ l.length) : H.IsHamiltonian := by
  intro _
  obtain ⟨p, hsupp⟩ := exists_walk H u u l hp
  have hlen : p.length = l.length := by
    have := p.length_support
    rw [hsupp, List.length_cons] at this
    omega
  have hnn : ¬ p.Nil := by
    rw [← SimpleGraph.Walk.length_eq_zero_iff]
    omega
  refine ⟨u, p, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  refine ⟨SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by omega⟩, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil p hnn, hsupp,
      List.tail_cons]
    exact hnd
  · intro a
    rw [hsupp, List.tail_cons]
    exact List.count_eq_one_of_mem hnd (hcov a)

def toS (v : Fin 34) (x : Nat) (hx : x < 34 ∧ x ≠ v.val) : ↥{w : Fin 34 | w ≠ v} :=
  ⟨⟨x, hx.1⟩, by
    simp only [Set.mem_ofPred_eq]
    intro h
    exact hx.2 (congrArg Fin.val h)⟩

theorem path_lift (v : Fin 34) (t : Nat) (ht : t < 34 ∧ t ≠ v.val) :
    ∀ (u : Nat) (hu : u < 34 ∧ u ≠ v.val) (l : List Nat) (hl : ∀ x ∈ l, x < 34 ∧ x ≠ v.val),
      PathTo R t u l →
        PathTo (G.induce {w | w ≠ v}).Adj (toS v t ht) (toS v u hu) (l.pmap (toS v) hl)
  | u, hu, [], hl, h => by
    have h' : u = t := h
    subst h'
    exact rfl
  | u, hu, w :: l, hl, h => by
    rw [List.pmap_cons]
    exact ⟨h.1, path_lift v t ht w _ l _ h.2⟩

def pathB (t : Nat) : Nat → List Nat → Bool
  | u, [] => u == t
  | u, w :: l => (nbN u).contains w && pathB t w l

theorem pathB_sound (t : Nat) : ∀ (u : Nat) (l : List Nat), pathB t u l = true → PathTo R t u l
  | u, [], h => by
    simp only [pathB, beq_iff_eq] at h
    exact h
  | u, w :: l, h => by
    simp only [pathB, Bool.and_eq_true, List.contains_iff_mem] at h
    exact ⟨h.1, pathB_sound t w l h.2⟩

def cycOK (v : Nat) (e : Nat × List Nat) : Bool :=
  pathB e.1 e.1 e.2 && decide (e.1 < 34) && e.1 != v && decide e.2.Nodup &&
    e.2.all (fun x => decide (x < 34) && x != v) &&
    (List.range 34).all (fun x => x == v || e.2.contains x) && decide (e.2.length = 33)

theorem cyc_check : (List.range 34).all (fun v => cycOK v (CY.getD v (0, []))) = true := by
  decide +kernel

theorem del_ham (v : Fin 34) : (G.induce {w | w ≠ v}).IsHamiltonian := by
  have hc := List.all_eq_true.mp cyc_check v.val (List.mem_range.mpr v.isLt)
  generalize CY.getD v.val (0, []) = e at hc
  obtain ⟨u, l⟩ := e
  simp only [cycOK, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨hp, hu1⟩, hu2⟩, hnd⟩, hl⟩, hcov⟩, hlen⟩ := hc
  have hl' : ∀ x ∈ l, x < 34 ∧ x ≠ v.val := hl
  have hu : u < 34 ∧ u ≠ v.val := ⟨hu1, hu2⟩
  refine ham_of_list (G.induce {w | w ≠ v}) (toS v u hu) (l.pmap (toS v) hl')
    (path_lift v u hu u hu l hl' (pathB_sound u u l hp)) ?_ ?_ ?_
  · exact hnd.pmap (fun a ha b hb h => congrArg (fun z => z.1.val) h)
  · intro x
    rw [List.mem_pmap]
    have hxv : x.1.val ≠ v.val := fun h => x.2 (Fin.ext h)
    have hx : x.1.val ∈ l := by
      rcases hcov x.1.val x.1.isLt with h | h
      · exact absurd h hxv
      · exact h
    exact ⟨x.1.val, hx, rfl⟩
  · rw [List.length_pmap]
    omega

/-! Planarity: a straight-line drawing with integer coordinates. -/

def pt (i : Nat) : Int × Int := PT.getD i (0, 0)

def orient (a b c : Nat) : Int :=
  ((pt b).1 - (pt a).1) * ((pt c).2 - (pt a).2) - ((pt b).2 - (pt a).2) * ((pt c).1 - (pt a).1)

def side (fc fd : Int) : Bool :=
  (decide (0 ≤ fc) && decide (0 ≤ fd) && decide (0 < fc + fd)) ||
    (decide (fc ≤ 0) && decide (fd ≤ 0) && decide (fc + fd < 0))

theorem inj_check : ((List.range 34).all fun a => (List.range 34).all fun b =>
    a == b || pt a != pt b) = true := by
  decide +kernel

theorem vtx_check : ((List.range 34).all fun a => (nbN a).all fun b =>
    (List.range 34).all fun v => v == a || v == b || orient a b v != 0) = true := by
  decide +kernel

theorem pair_check : ((List.range 34).all fun a => (nbN a).all fun b => (List.range 34).all fun c =>
    (nbN c).all fun d => (a == c && b == d) || (a == d && b == c) ||
      side (orient a b c) (orient a b d) || side (orient c d a) (orient c d b)) = true := by
  decide +kernel

def P (i : Fin 34) : ℝ × ℝ := (((pt i.val).1 : ℝ), ((pt i.val).2 : ℝ))

def cr (a b z : ℝ × ℝ) : ℝ := (b.1 - a.1) * (z.2 - a.2) - (b.2 - a.2) * (z.1 - a.1)

theorem cr_P (a b c : Fin 34) : cr (P a) (P b) (P c) = ((orient a.val b.val c.val : Int) : ℝ) := by
  simp only [cr, P, orient]
  push_cast
  ring

theorem cr_seg {a b z : ℝ × ℝ} (hz : z ∈ segment ℝ a b) : cr a b z = 0 := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  simp only [cr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have : s = 1 - t := by linarith
  subst this
  ring

theorem cr_open_eq {a b c d : ℝ × ℝ} (s t : ℝ) (hst : s + t = 1) :
    cr a b (s • c + t • d) = s * cr a b c + t * cr a b d := by
  simp only [cr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have : s = 1 - t := by linarith
  subst this
  ring

theorem side_ne {A B C D z : ℝ × ℝ} {fc fd : Int} (hs : side fc fd = true)
    (hc : cr A B C = (fc : ℝ)) (hd : cr A B D = (fd : ℝ)) (hz : z ∈ openSegment ℝ C D) :
    cr A B z ≠ 0 := by
  obtain ⟨s, t, hs0, ht0, hst, rfl⟩ := hz
  rw [cr_open_eq s t hst, hc, hd]
  simp only [side, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · have r1 : (0 : ℝ) ≤ fc := by exact_mod_cast h1
    have r2 : (0 : ℝ) ≤ fd := by exact_mod_cast h2
    have r3 : (0 : ℝ) < fc + fd := by exact_mod_cast h3
    apply ne_of_gt
    rcases lt_or_eq_of_le r1 with h | h
    · have := mul_pos hs0 h
      have := mul_nonneg ht0.le r2
      linarith
    · rw [← h] at r3 ⊢
      have := mul_pos ht0 (by linarith : (0 : ℝ) < fd)
      linarith
  · have r1 : (fc : ℝ) ≤ 0 := by exact_mod_cast h1
    have r2 : (fd : ℝ) ≤ 0 := by exact_mod_cast h2
    have r3 : (fc : ℝ) + fd < 0 := by exact_mod_cast h3
    apply ne_of_lt
    rcases lt_or_eq_of_le r1 with h | h
    · have := mul_neg_of_pos_of_neg hs0 h
      have := mul_nonpos_of_nonneg_of_nonpos ht0.le r2
      linarith
    · rw [h] at r3 ⊢
      have := mul_neg_of_pos_of_neg ht0 (by linarith : (fd : ℝ) < 0)
      linarith

theorem planar : OMA.S_arxiv_2610_21210.IsPlanar G := by
  refine ⟨P, ?_, ?_, ?_⟩
  · intro a b hab
    have h1 := List.all_eq_true.mp inj_check a.val (List.mem_range.mpr a.isLt)
    have h2 := List.all_eq_true.mp h1 b.val (List.mem_range.mpr b.isLt)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h2
    rcases h2 with h | h
    · exact Fin.ext h
    · exfalso
      apply h
      simp only [P, Prod.mk.injEq, Int.cast_inj] at hab
      exact Prod.ext hab.1 hab.2
  · intro a b v hab hva hvb hv
    have h1 := List.all_eq_true.mp vtx_check a.val (List.mem_range.mpr a.isLt)
    have h2 := List.all_eq_true.mp h1 b.val hab
    have h3 := List.all_eq_true.mp h2 v.val (List.mem_range.mpr v.isLt)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h3
    have hz := cr_seg hv
    rw [cr_P] at hz
    rcases h3 with (h | h) | h
    · exact hva (Fin.ext h)
    · exact hvb (Fin.ext h)
    · exact h (by exact_mod_cast hz)
  · intro a b c d hab hcd hne
    have h1 := List.all_eq_true.mp pair_check a.val (List.mem_range.mpr a.isLt)
    have h2 := List.all_eq_true.mp h1 b.val hab
    have h3 := List.all_eq_true.mp h2 c.val (List.mem_range.mpr c.isLt)
    have h4 := List.all_eq_true.mp h3 d.val hcd
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h4
    rw [Set.disjoint_left]
    intro z hz1 hz2
    rcases h4 with ((⟨e1, e2⟩ | ⟨e1, e2⟩) | h) | h
    · apply hne
      rw [Fin.ext e1, Fin.ext e2]
    · apply hne
      rw [Fin.ext e1, Fin.ext e2, Sym2.eq_swap]
    · exact side_ne h (cr_P a b c) (cr_P a b d) hz2 (cr_seg (openSegment_subset_segment ℝ _ _ hz1))
    · exact side_ne h (cr_P c d a) (cr_P c d b) hz1 (cr_seg (openSegment_subset_segment ℝ _ _ hz2))

theorem hypo : OMA.S_arxiv_2610_21210.IsHypohamiltonian G :=
  ⟨by norm_num, not_ham, del_ham⟩

end OMA.AHypo34

theorem OMA.solution : OMA.R_arxiv_2610_21210_R1.H1 :=
  ⟨OMA.AHypo34.G, OMA.AHypo34.planar, OMA.AHypo34.hypo⟩
