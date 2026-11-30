import OMAReductions.R_mo_374173_R1
import Mathlib
-- Step mo-374173.R1.H2: hypothesis H2 of reduction mo-374173.R1
-- Credit: @ehsanmok
-- Each exception is ruled out by a missing residue mod p^2, found by scanning Pascal rows mod p^2
-- (kernel computation, chunked at checkpoint rows) over one full period n < p^(2 + log_p k).

namespace OMA.AMo374173

/-- One Pascal step on a row of residues, carrying the previous entry. -/
def stepAux (m : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, a :: as => Nat.mod (Nat.add a prev) m :: stepAux m a as

/-- Entry `k` of a row (zero past the end). -/
def getK : ℕ → List ℕ → ℕ
  | _, [] => 0
  | 0, a :: _ => a
  | k + 1, _ :: as => getK k as

/-- Equality test for rows. -/
def leq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && leq as bs
  | _, _ => false

/-- Row zero: residues of `choose 0 j` for `j ≤ k`. -/
def initRow (m k : ℕ) : List ℕ := (1 % m) :: List.replicate k 0

/-- Row `n` as residues of binomial coefficients. -/
def rowSpec (m k n : ℕ) : List ℕ := (List.range (k + 1)).map (fun j => n.choose j % m)

/-- Scan `t` rows, checking entry `k` is never `r`, then compare the reached row with `tgt`. -/
def scanTo (m k r : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, l, tgt => leq l tgt
  | t + 1, l, tgt => (Nat.beq (getK k l) r).not && scanTo m k r t (stepAux m 0 l) tgt

theorem stepAux_eq (m : ℕ) : ∀ (prev : ℕ) (l : List ℕ),
    stepAux m prev l = List.zipWith (fun a b => (a + b) % m) l (prev :: l) := by
  intro prev l
  induction l generalizing prev with
  | nil => rfl
  | cons a as ih =>
    show Nat.mod (Nat.add a prev) m :: stepAux m a as = _
    rw [ih]
    rfl

theorem getK_eq : ∀ (k : ℕ) (l : List ℕ), getK k l = l.getD k 0 := by
  intro k l
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a as ih =>
    cases k with
    | zero => rfl
    | succ k => simp [getK, ih]

theorem leq_sound : ∀ (l l' : List ℕ), leq l l' = true → l = l' := by
  intro l
  induction l with
  | nil => intro l' h; cases l' with
    | nil => rfl
    | cons b bs => simp [leq] at h
  | cons a as ih =>
    intro l' h
    cases l' with
    | nil => simp [leq] at h
    | cons b bs =>
      simp only [leq, Bool.and_eq_true, Nat.beq_eq] at h
      rw [h.1, ih bs h.2]

theorem initRow_eq (m k : ℕ) : initRow m k = rowSpec m k 0 := by
  apply List.ext_getElem
  · simp [initRow, rowSpec]
  · intro j h1 h2
    rcases j with _ | j
    · simp [initRow, rowSpec]
    · simp [initRow, rowSpec]

theorem step_spec (m k n : ℕ) : stepAux m 0 (rowSpec m k n) = rowSpec m k (n + 1) := by
  rw [stepAux_eq]
  apply List.ext_getElem
  · simp [rowSpec]
  · intro j h1 h2
    rcases j with _ | j
    · simp [rowSpec]
    · simp only [rowSpec, List.getElem_zipWith, List.getElem_map, List.getElem_range,
        List.getElem_cons_succ, Nat.choose_succ_succ]
      rw [Nat.add_mod (n.choose j), Nat.add_comm (n.choose j % m)]

theorem getK_spec (m k n : ℕ) : getK k (rowSpec m k n) = n.choose k % m := by
  rw [getK_eq]
  simp [rowSpec, List.getD_eq_getElem?_getD]

theorem scanTo_sound (m k r : ℕ) :
    ∀ t n tgt, scanTo m k r t (rowSpec m k n) tgt = true →
      (∀ i < t, (n + i).choose k % m ≠ r) ∧ rowSpec m k (n + t) = tgt := by
  intro t
  induction t with
  | zero =>
    intro n tgt h
    exact ⟨fun i hi => by omega, by simpa using leq_sound _ _ h⟩
  | succ t ih =>
    intro n tgt h
    simp only [scanTo, Bool.and_eq_true, Bool.not_eq_true',
      getK_spec, step_spec] at h
    obtain ⟨h1, h2⟩ := ih (n + 1) tgt h.2
    refine ⟨fun i hi => ?_, by rwa [show n + (t + 1) = n + 1 + t by omega]⟩
    rcases i with _ | i
    · simpa using Nat.ne_of_beq_eq_false h.1
    · have := h1 i (by omega)
      rwa [show n + 1 + i = n + (i + 1) by omega] at this

/-- Rows below `n` miss `r` and `l` is row `n`. -/
def Good (m k r n : ℕ) (l : List ℕ) : Prop :=
  (∀ i < n, i.choose k % m ≠ r) ∧ l = rowSpec m k n

theorem good_zero (m k r : ℕ) : Good m k r 0 (initRow m k) :=
  ⟨fun i hi => by omega, initRow_eq m k⟩

theorem good_step {m k r n c : ℕ} {l tgt : List ℕ} (g : Good m k r n l)
    (h : scanTo m k r c l tgt = true) : Good m k r (n + c) tgt := by
  obtain ⟨g1, g2⟩ := g
  subst g2
  obtain ⟨h1, h2⟩ := scanTo_sound m k r c n tgt h
  refine ⟨fun i hi => ?_, h2.symm⟩
  by_cases hin : i < n
  · exact g1 i hin
  · have := h1 (i - n) (by omega)
    rwa [show n + (i - n) = i by omega] at this

theorem miss_of_good {p m k r M N : ℕ} {l : List ℕ} (hm : m = p ^ 2) (g : Good m k r M l)
    (hr : r < p ^ 2) (hN : N ≤ M) : ∀ n < N, ¬ Nat.ModEq (p ^ 2) (n.choose k) r := by
  intro n hn hmod
  subst hm
  exact g.1 n (by omega) (by rw [hmod]; exact Nat.mod_eq_of_lt hr)

/-- Pascal row 361 modulo 9, entries up to 7. -/
def row7_1 : List ℕ :=
  [1, 1, 0, 3, 3, 0, 3, 3]

theorem chunk7_1 : scanTo 9 7 2 361 (initRow 9 7) row7_1 = true := by
  decide +kernel

theorem case7 : ∀ n < 3 ^ (2 + Nat.log 3 7), ¬ Nat.ModEq (3 ^ 2) (n.choose 7) 2 := by
  rw [show Nat.log 3 7 = 1 from Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)]
  have g := good_zero 9 7 2
  have g := good_step g chunk7_1
  exact miss_of_good (by norm_num) g (by norm_num) (by norm_num)

/-- Pascal row 361 modulo 25, entries up to 13. -/
def row13_1 : List ℕ :=
  [1, 11, 5, 15, 5, 7, 7, 5, 15, 5, 16, 6, 0, 0]

theorem chunk13_1 : scanTo 25 13 2 361 (initRow 25 13) row13_1 = true := by
  decide +kernel

theorem case13 : ∀ n < 5 ^ (2 + Nat.log 5 13), ¬ Nat.ModEq (5 ^ 2) (n.choose 13) 2 := by
  rw [show Nat.log 5 13 = 1 from Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)]
  have g := good_zero 25 13 2
  have g := good_step g chunk13_1
  exact miss_of_good (by norm_num) g (by norm_num) (by norm_num)

/-- Pascal row 361 modulo 9, entries up to 25. -/
def row25_1 : List ℕ :=
  [1, 1, 0, 3, 3, 0, 3, 3, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0]

theorem chunk25_1 : scanTo 9 25 2 361 (initRow 9 25) row25_1 = true := by
  decide +kernel

theorem case25 : ∀ n < 3 ^ (2 + Nat.log 3 25), ¬ Nat.ModEq (3 ^ 2) (n.choose 25) 2 := by
  rw [show Nat.log 3 25 = 2 from Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)]
  have g := good_zero 9 25 2
  have g := good_step g chunk25_1
  exact miss_of_good (by norm_num) g (by norm_num) (by norm_num)

/-- Pascal row 361 modulo 9, entries up to 59. -/
def row59_1 : List ℕ :=
  [1, 1, 0, 3, 3, 0, 3, 3, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 3, 3, 0, 3, 3, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0]

theorem chunk59_1 : scanTo 9 59 4 361 (initRow 9 59) row59_1 = true := by
  decide +kernel

theorem case59 : ∀ n < 3 ^ (2 + Nat.log 3 59), ¬ Nat.ModEq (3 ^ 2) (n.choose 59) 4 := by
  rw [show Nat.log 3 59 = 3 from Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)]
  have g := good_zero 9 59 4
  have g := good_step g chunk59_1
  exact miss_of_good (by norm_num) g (by norm_num) (by norm_num)

/-- Pascal row 361 modulo 9, entries up to 61. -/
def row61_1 : List ℕ :=
  [1, 1, 0, 3, 3, 0, 3, 3, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 3, 3, 0, 3, 3, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0]

theorem chunk61_1 : scanTo 9 61 4 361 (initRow 9 61) row61_1 = true := by
  decide +kernel

theorem case61 : ∀ n < 3 ^ (2 + Nat.log 3 61), ¬ Nat.ModEq (3 ^ 2) (n.choose 61) 4 := by
  rw [show Nat.log 3 61 = 3 from Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)]
  have g := good_zero 9 61 4
  have g := good_step g chunk61_1
  exact miss_of_good (by norm_num) g (by norm_num) (by norm_num)

/-- Pascal row 361 modulo 9, entries up to 71. -/
def row71_1 : List ℕ :=
  [1, 1, 0, 3, 3, 0, 3, 3, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 3, 3, 0, 3, 3, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0]

theorem chunk71_1 : scanTo 9 71 2 361 (initRow 9 71) row71_1 = true := by
  decide +kernel

theorem case71 : ∀ n < 3 ^ (2 + Nat.log 3 71), ¬ Nat.ModEq (3 ^ 2) (n.choose 71) 2 := by
  rw [show Nat.log 3 71 = 3 from Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)]
  have g := good_zero 9 71 2
  have g := good_step g chunk71_1
  exact miss_of_good (by norm_num) g (by norm_num) (by norm_num)

/-- Pascal row 361 modulo 9, entries up to 191. -/
def row191_1 : List ℕ :=
  [1, 1, 0, 3, 3, 0, 3, 3, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 3, 3, 0, 3, 3, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 3, 3, 0, 3, 3, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 3, 3, 0, 3, 3, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0]

theorem chunk191_1 : scanTo 9 191 2 361 (initRow 9 191) row191_1 = true := by
  decide +kernel

/-- Pascal row 722 modulo 9, entries up to 191. -/
def row191_2 : List ℕ :=
  [1, 2, 1, 6, 3, 6, 6, 3, 6, 8, 7, 8, 6, 3, 6, 6, 3, 6, 1, 2, 1, 0, 0, 0, 0, 0, 0, 8, 7, 8, 3, 6, 3, 3, 6, 3, 1, 2, 1, 3, 6, 3, 3, 6, 3, 8, 7, 8, 0, 0, 0, 0, 0, 0, 1, 2, 1, 6, 3, 6, 6, 3, 6, 8, 7, 8, 6, 3, 6, 6, 3, 6, 1, 2, 1, 0, 0, 0, 0, 0, 0, 8, 7, 8, 3, 6, 3, 3, 6, 3, 1, 2, 1, 3, 6, 3, 3, 6, 3, 8, 7, 8, 0, 0, 0, 0, 0, 0, 1, 2, 1, 6, 3, 6, 6, 3, 6, 8, 7, 8, 6, 3, 6, 6, 3, 6, 1, 2, 1, 0, 0, 0, 0, 0, 0, 8, 7, 8, 3, 6, 3, 3, 6, 3, 1, 2, 1, 3, 6, 3, 3, 6, 3, 8, 7, 8, 0, 0, 0, 0, 0, 0, 1, 2, 1, 6, 3, 6, 6, 3, 6, 8, 7, 8, 6, 3, 6, 6, 3, 6, 1, 2, 1, 0, 0, 0, 0, 0, 0, 8, 7, 8]

theorem chunk191_2 : scanTo 9 191 2 361 row191_1 row191_2 = true := by
  decide +kernel

/-- Pascal row 1083 modulo 9, entries up to 191. -/
def row191_3 : List ℕ :=
  [1, 3, 3, 1, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 4, 3, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 3, 3, 7, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 4, 3, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0]

theorem chunk191_3 : scanTo 9 191 2 361 row191_2 row191_3 = true := by
  decide +kernel

theorem case191 : ∀ n < 3 ^ (2 + Nat.log 3 191), ¬ Nat.ModEq (3 ^ 2) (n.choose 191) 2 := by
  rw [show Nat.log 3 191 = 4 from Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)]
  have g := good_zero 9 191 2
  have g := good_step g chunk191_1
  have g := good_step g chunk191_2
  have g := good_step g chunk191_3
  exact miss_of_good (by norm_num) g (by norm_num) (by norm_num)

/-- Pascal row 361 modulo 361, entries up to 193. -/
def row193_1 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 171, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 247, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 266, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 209, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 133, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 323, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 323, 0, 0, 0]

theorem chunk193_1 : scanTo 361 193 2 361 (initRow 361 193) row193_1 = true := by
  decide +kernel

/-- Pascal row 722 modulo 361, entries up to 193. -/
def row193_2 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 342, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 133, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 171, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 266, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 285, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 285, 0, 0, 0]

theorem chunk193_2 : scanTo 361 193 2 361 row193_1 row193_2 = true := by
  decide +kernel

/-- Pascal row 1083 modulo 361, entries up to 193. -/
def row193_3 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 228, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 171, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 266, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 247, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 247, 0, 0, 0]

theorem chunk193_3 : scanTo 361 193 2 361 row193_2 row193_3 = true := by
  decide +kernel

/-- Pascal row 1444 modulo 361, entries up to 193. -/
def row193_4 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 323, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 266, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 342, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 304, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 228, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 171, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 209, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 209, 0, 0, 0]

theorem chunk193_4 : scanTo 361 193 2 361 row193_3 row193_4 = true := by
  decide +kernel

/-- Pascal row 1805 modulo 361, entries up to 193. -/
def row193_5 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 133, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 247, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 285, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 323, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 304, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 171, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 171, 0, 0, 0]

theorem chunk193_5 : scanTo 361 193 2 361 row193_4 row193_5 = true := by
  decide +kernel

/-- Pascal row 2166 modulo 361, entries up to 193. -/
def row193_6 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 304, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 342, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 171, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 133, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 133, 0, 0, 0]

theorem chunk193_6 : scanTo 361 193 2 361 row193_5 row193_6 = true := by
  decide +kernel

/-- Pascal row 2527 modulo 361, entries up to 193. -/
def row193_7 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 133, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 285, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 171, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 209, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95, 0, 0, 0]

theorem chunk193_7 : scanTo 361 193 2 361 row193_6 row193_7 = true := by
  decide +kernel

/-- Pascal row 2888 modulo 361, entries up to 193. -/
def row193_8 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 285, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 171, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 323, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 247, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 228, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 342, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57, 0, 0, 0]

theorem chunk193_8 : scanTo 361 193 2 361 row193_7 row193_8 = true := by
  decide +kernel

/-- Pascal row 3249 modulo 361, entries up to 193. -/
def row193_9 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 171, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 228, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 323, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0]

theorem chunk193_9 : scanTo 361 193 2 361 row193_8 row193_9 = true := by
  decide +kernel

/-- Pascal row 3610 modulo 361, entries up to 193. -/
def row193_10 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 190, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 266, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 304, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 133, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 209, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 285, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 247, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 342, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 342, 0, 0, 0]

theorem chunk193_10 : scanTo 361 193 2 361 row193_9 row193_10 = true := by
  decide +kernel

/-- Pascal row 3971 modulo 361, entries up to 193. -/
def row193_11 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 209, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 190, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 266, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 133, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 304, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 304, 0, 0, 0]

theorem chunk193_11 : scanTo 361 193 2 361 row193_10 row193_11 = true := by
  decide +kernel

/-- Pascal row 4332 modulo 361, entries up to 193. -/
def row193_12 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 228, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 247, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 304, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 190, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 323, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 342, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 266, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 266, 0, 0, 0]

theorem chunk193_12 : scanTo 361 193 2 361 row193_11 row193_12 = true := by
  decide +kernel

/-- Pascal row 4693 modulo 361, entries up to 193. -/
def row193_13 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 247, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 323, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 209, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 266, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 190, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 285, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 228, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 228, 0, 0, 0]

theorem chunk193_13 : scanTo 361 193 2 361 row193_12 row193_13 = true := by
  decide +kernel

/-- Pascal row 5054 modulo 361, entries up to 193. -/
def row193_14 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 266, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 228, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 209, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 342, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 190, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 190, 0, 0, 0]

theorem chunk193_14 : scanTo 361 193 2 361 row193_13 row193_14 = true := by
  decide +kernel

/-- Pascal row 5415 modulo 361, entries up to 193. -/
def row193_15 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 285, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 133, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 247, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 190, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 152, 0, 0, 0]

theorem chunk193_15 : scanTo 361 193 2 361 row193_14 row193_15 = true := by
  decide +kernel

/-- Pascal row 5776 modulo 361, entries up to 193. -/
def row193_16 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 304, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 209, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 342, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 285, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 133, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 190, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 323, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 0, 0]

theorem chunk193_16 : scanTo 361 193 2 361 row193_15 row193_16 = true := by
  decide +kernel

/-- Pascal row 6137 modulo 361, entries up to 193. -/
def row193_17 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 323, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 228, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 190, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 209, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 247, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 304, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0]

theorem chunk193_17 : scanTo 361 193 2 361 row193_16 row193_17 = true := by
  decide +kernel

/-- Pascal row 6498 modulo 361, entries up to 193. -/
def row193_18 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 342, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 190, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 285, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 304, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 228, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38, 0, 0, 0]

theorem chunk193_18 : scanTo 361 193 2 361 row193_17 row193_18 = true := by
  decide +kernel

/-- Pascal row 6859 modulo 361, entries up to 193. -/
def row193_19 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem chunk193_19 : scanTo 361 193 2 361 row193_18 row193_19 = true := by
  decide +kernel

theorem case193 : ∀ n < 19 ^ (2 + Nat.log 19 193), ¬ Nat.ModEq (19 ^ 2) (n.choose 193) 2 := by
  rw [show Nat.log 19 193 = 1 from Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)]
  have g := good_zero 361 193 2
  have g := good_step g chunk193_1
  have g := good_step g chunk193_2
  have g := good_step g chunk193_3
  have g := good_step g chunk193_4
  have g := good_step g chunk193_5
  have g := good_step g chunk193_6
  have g := good_step g chunk193_7
  have g := good_step g chunk193_8
  have g := good_step g chunk193_9
  have g := good_step g chunk193_10
  have g := good_step g chunk193_11
  have g := good_step g chunk193_12
  have g := good_step g chunk193_13
  have g := good_step g chunk193_14
  have g := good_step g chunk193_15
  have g := good_step g chunk193_16
  have g := good_step g chunk193_17
  have g := good_step g chunk193_18
  have g := good_step g chunk193_19
  exact miss_of_good (by norm_num) g (by norm_num) (by norm_num)

end OMA.AMo374173

theorem OMA.solution : OMA.R_mo_374173_R1.H2 := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3, 2, by norm_num, by norm_num, by norm_num, OMA.AMo374173.case7⟩
  · exact ⟨5, 2, by norm_num, by norm_num, by norm_num, OMA.AMo374173.case13⟩
  · exact ⟨3, 2, by norm_num, by norm_num, by norm_num, OMA.AMo374173.case25⟩
  · exact ⟨3, 4, by norm_num, by norm_num, by norm_num, OMA.AMo374173.case59⟩
  · exact ⟨3, 4, by norm_num, by norm_num, by norm_num, OMA.AMo374173.case61⟩
  · exact ⟨3, 2, by norm_num, by norm_num, by norm_num, OMA.AMo374173.case71⟩
  · exact ⟨3, 2, by norm_num, by norm_num, by norm_num, OMA.AMo374173.case191⟩
  · exact ⟨19, 2, by norm_num, by norm_num, by norm_num, OMA.AMo374173.case193⟩
