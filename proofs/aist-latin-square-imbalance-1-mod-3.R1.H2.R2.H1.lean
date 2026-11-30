import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R2
import Mathlib
-- Step aist-latin-square-imbalance-1-mod-3.R1.H2.R2.H1: hypothesis H1 of reduction aist-latin-square-imbalance-1-mod-3.R1.H2.R2
-- Credit: @ehsanmok
-- Idea: for every admissible order n = 1, 4, ..., 52 an explicit cyclic square r c ↦ r + p⁻¹ c
-- attains 4n(n-1)/9; the permutations p were found by computer search. The Latin property,
-- the shift-table formula for row distances and the imbalance evaluation reuse the cyclic-square
-- lemmas latin, row_dist and imbalance_from_table of the reduction (by Air-crypto). Attainment
-- for 4 ≤ n ≤ 52 is Theorem 6 of Xia, Gomes, Selman, Szeider (arXiv:2603.08322).

namespace OMA.ALatin52

open OMA.S_aist_latin_square_imbalance_1_mod_3

/-- Attainment of the bound at order `n`. -/
def Good (n : ℕ) : Prop :=
  ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)

theorem good_of {n : ℕ} [NeZero n] (raw inv : Fin n → Fin n)
    (hL : Function.LeftInverse inv raw) (hR : Function.RightInverse inv raw)
    (table : Fin n → ℤ)
    (ht : ∀ t : Fin n, (∑ a : Fin n, |((raw a : ℕ) : ℤ) - ((raw (a+t) : ℕ) : ℤ)|) = table t)
    (s : ℤ)
    (hs : (∑ r₁ : Fin n, ∑ r₂ : Fin n,
        if r₁ < r₂ then |3 * table (r₁-r₂) - (n : ℤ) * (n+1)| else 0) = s)
    (hv : (s : ℚ) / 3 = 4 * n * (n - 1) / 9) : Good n :=
  ⟨_, LatinCyclicWitness.latin ⟨raw, inv, hL, hR⟩,
    (LatinCyclicWitness.imbalance_from_table ⟨raw, inv, hL, hR⟩ table ht s hs).trans hv⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem good1 : Good 1 := by
  let raw (i : Fin 1) : Fin 1 :=
    ⟨(#[0].getD i.val 0) % 1, Nat.mod_lt _ (by decide)⟩
  let inverse (i : Fin 1) : Fin 1 :=
    ⟨(#[0].getD i.val 0) % 1, Nat.mod_lt _ (by decide)⟩
  let table (i : Fin 1) : ℤ := #[0].getD i.val 0
  have hLeft : Function.LeftInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have hRight : Function.RightInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have htable : ∀ t : Fin 1,
      (∑ a : Fin 1, |((raw a : ℕ) : ℤ) - ((raw (a+t) : ℕ) : ℤ)|) = table t := by
    intro t
    fin_cases t <;> decide +kernel
  let rowValue (r : Fin 1) : ℤ := ∑ s : Fin 1,
    if r < s then |3 * table (r-s) - (1 : ℤ) * (1+1)| else 0
  let rowTable (r : Fin 1) : ℤ := #[0].getD r.val 0
  have hrows : ∀ r, rowValue r = rowTable r := by
    intro r
    fin_cases r <;> decide +kernel
  have hsum : (∑ r : Fin 1, rowValue r) = 0 := by
    simp_rw [hrows]
    decide +kernel
  exact good_of raw inverse hLeft hRight table htable 0 hsum (by norm_num)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem good4 : Good 4 := by
  let raw (i : Fin 4) : Fin 4 :=
    ⟨(#[0, 1, 2, 3].getD i.val 0) % 4, Nat.mod_lt _ (by decide)⟩
  let inverse (i : Fin 4) : Fin 4 :=
    ⟨(#[0, 1, 2, 3].getD i.val 0) % 4, Nat.mod_lt _ (by decide)⟩
  let table (i : Fin 4) : ℤ := #[0, 6, 8, 6].getD i.val 0
  have hLeft : Function.LeftInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have hRight : Function.RightInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have htable : ∀ t : Fin 4,
      (∑ a : Fin 4, |((raw a : ℕ) : ℤ) - ((raw (a+t) : ℕ) : ℤ)|) = table t := by
    intro t
    fin_cases t <;> decide +kernel
  let rowValue (r : Fin 4) : ℤ := ∑ s : Fin 4,
    if r < s then |3 * table (r-s) - (4 : ℤ) * (4+1)| else 0
  let rowTable (r : Fin 4) : ℤ := #[8, 6, 2, 0].getD r.val 0
  have hrows : ∀ r, rowValue r = rowTable r := by
    intro r
    fin_cases r <;> decide +kernel
  have hsum : (∑ r : Fin 4, rowValue r) = 16 := by
    simp_rw [hrows]
    decide +kernel
  exact good_of raw inverse hLeft hRight table htable 16 hsum (by norm_num)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem good7 : Good 7 := by
  let raw (i : Fin 7) : Fin 7 :=
    ⟨(#[0, 1, 3, 4, 5, 2, 6].getD i.val 0) % 7, Nat.mod_lt _ (by decide)⟩
  let inverse (i : Fin 7) : Fin 7 :=
    ⟨(#[0, 1, 5, 2, 3, 4, 6].getD i.val 0) % 7, Nat.mod_lt _ (by decide)⟩
  let table (i : Fin 7) : ℤ := #[0, 18, 18, 20, 20, 18, 18].getD i.val 0
  have hLeft : Function.LeftInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have hRight : Function.RightInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have htable : ∀ t : Fin 7,
      (∑ a : Fin 7, |((raw a : ℕ) : ℤ) - ((raw (a+t) : ℕ) : ℤ)|) = table t := by
    intro t
    fin_cases t <;> decide +kernel
  let rowValue (r : Fin 7) : ℤ := ∑ s : Fin 7,
    if r < s then |3 * table (r-s) - (7 : ℤ) * (7+1)| else 0
  let rowTable (r : Fin 7) : ℤ := #[16, 14, 12, 8, 4, 2, 0].getD r.val 0
  have hrows : ∀ r, rowValue r = rowTable r := by
    intro r
    fin_cases r <;> decide +kernel
  have hsum : (∑ r : Fin 7, rowValue r) = 56 := by
    simp_rw [hrows]
    decide +kernel
  exact good_of raw inverse hLeft hRight table htable 56 hsum (by norm_num)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem good10 : Good 10 := by
  let raw (i : Fin 10) : Fin 10 :=
    ⟨(#[8, 4, 3, 2, 1, 6, 9, 0, 7, 5].getD i.val 0) % 10, Nat.mod_lt _ (by decide)⟩
  let inverse (i : Fin 10) : Fin 10 :=
    ⟨(#[7, 4, 3, 2, 1, 9, 5, 8, 0, 6].getD i.val 0) % 10, Nat.mod_lt _ (by decide)⟩
  let table (i : Fin 10) : ℤ := #[0, 36, 36, 38, 36, 38, 36, 38, 36, 36].getD i.val 0
  have hLeft : Function.LeftInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have hRight : Function.RightInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have htable : ∀ t : Fin 10,
      (∑ a : Fin 10, |((raw a : ℕ) : ℤ) - ((raw (a+t) : ℕ) : ℤ)|) = table t := by
    intro t
    fin_cases t <;> decide +kernel
  let rowValue (r : Fin 10) : ℤ := ∑ s : Fin 10,
    if r < s then |3 * table (r-s) - (10 : ℤ) * (10+1)| else 0
  let rowTable (r : Fin 10) : ℤ := #[24, 22, 20, 16, 14, 10, 8, 4, 2, 0].getD r.val 0
  have hrows : ∀ r, rowValue r = rowTable r := by
    intro r
    fin_cases r <;> decide +kernel
  have hsum : (∑ r : Fin 10, rowValue r) = 120 := by
    simp_rw [hrows]
    decide +kernel
  exact good_of raw inverse hLeft hRight table htable 120 hsum (by norm_num)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem good13 : Good 13 := by
  let raw (i : Fin 13) : Fin 13 :=
    ⟨(#[0, 5, 9, 4, 7, 2, 6, 12, 11, 8, 1, 10, 3].getD i.val 0) % 13, Nat.mod_lt _ (by decide)⟩
  let inverse (i : Fin 13) : Fin 13 :=
    ⟨(#[0, 10, 5, 12, 3, 1, 6, 4, 9, 2, 11, 8, 7].getD i.val 0) % 13, Nat.mod_lt _ (by decide)⟩
  let table (i : Fin 13) : ℤ := #[0, 62, 60, 60, 60, 60, 62, 62, 60, 60, 60, 60, 62].getD i.val 0
  have hLeft : Function.LeftInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have hRight : Function.RightInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have htable : ∀ t : Fin 13,
      (∑ a : Fin 13, |((raw a : ℕ) : ℤ) - ((raw (a+t) : ℕ) : ℤ)|) = table t := by
    intro t
    fin_cases t <;> decide +kernel
  let rowValue (r : Fin 13) : ℤ := ∑ s : Fin 13,
    if r < s then |3 * table (r-s) - (13 : ℤ) * (13+1)| else 0
  let rowTable (r : Fin 13) : ℤ := #[32, 28, 26, 24, 22, 20, 16, 12, 10, 8, 6, 4, 0].getD r.val 0
  have hrows : ∀ r, rowValue r = rowTable r := by
    intro r
    fin_cases r <;> decide +kernel
  have hsum : (∑ r : Fin 13, rowValue r) = 208 := by
    simp_rw [hrows]
    decide +kernel
  exact good_of raw inverse hLeft hRight table htable 208 hsum (by norm_num)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem good16 : Good 16 := by
  let raw (i : Fin 16) : Fin 16 :=
    ⟨(#[14, 4, 10, 1, 15, 12, 5, 11, 7, 0, 2, 6, 8, 3, 9, 13].getD i.val 0) % 16, Nat.mod_lt _ (by decide)⟩
  let inverse (i : Fin 16) : Fin 16 :=
    ⟨(#[9, 3, 10, 13, 1, 6, 11, 8, 12, 14, 2, 7, 5, 15, 0, 4].getD i.val 0) % 16, Nat.mod_lt _ (by decide)⟩
  let table (i : Fin 16) : ℤ := #[0, 90, 92, 90, 90, 92, 90, 90, 92, 90, 90, 92, 90, 90, 92, 90].getD i.val 0
  have hLeft : Function.LeftInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have hRight : Function.RightInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have htable : ∀ t : Fin 16,
      (∑ a : Fin 16, |((raw a : ℕ) : ℤ) - ((raw (a+t) : ℕ) : ℤ)|) = table t := by
    intro t
    fin_cases t <;> decide +kernel
  let rowValue (r : Fin 16) : ℤ := ∑ s : Fin 16,
    if r < s then |3 * table (r-s) - (16 : ℤ) * (16+1)| else 0
  let rowTable (r : Fin 16) : ℤ := #[40, 38, 34, 32, 30, 26, 24, 22, 18, 16, 14, 10, 8, 6, 2, 0].getD r.val 0
  have hrows : ∀ r, rowValue r = rowTable r := by
    intro r
    fin_cases r <;> decide +kernel
  have hsum : (∑ r : Fin 16, rowValue r) = 320 := by
    simp_rw [hrows]
    decide +kernel
  exact good_of raw inverse hLeft hRight table htable 320 hsum (by norm_num)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem good19 : Good 19 := by
  let raw (i : Fin 19) : Fin 19 :=
    ⟨(#[17, 11, 14, 16, 5, 18, 12, 6, 2, 9, 7, 0, 3, 15, 10, 13, 4, 8, 1].getD i.val 0) % 19, Nat.mod_lt _ (by decide)⟩
  let inverse (i : Fin 19) : Fin 19 :=
    ⟨(#[11, 18, 8, 12, 16, 4, 7, 10, 17, 9, 14, 1, 6, 15, 2, 13, 3, 0, 5].getD i.val 0) % 19, Nat.mod_lt _ (by decide)⟩
  let table (i : Fin 19) : ℤ := #[0, 126, 126, 126, 126, 128, 128, 126, 126, 128, 128, 126, 126, 128, 128, 126, 126, 126, 126].getD i.val 0
  have hLeft : Function.LeftInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have hRight : Function.RightInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have htable : ∀ t : Fin 19,
      (∑ a : Fin 19, |((raw a : ℕ) : ℤ) - ((raw (a+t) : ℕ) : ℤ)|) = table t := by
    intro t
    fin_cases t <;> decide +kernel
  let rowValue (r : Fin 19) : ℤ := ∑ s : Fin 19,
    if r < s then |3 * table (r-s) - (19 : ℤ) * (19+1)| else 0
  let rowTable (r : Fin 19) : ℤ := #[48, 46, 44, 42, 40, 36, 32, 30, 28, 24, 20, 18, 16, 12, 8, 6, 4, 2, 0].getD r.val 0
  have hrows : ∀ r, rowValue r = rowTable r := by
    intro r
    fin_cases r <;> decide +kernel
  have hsum : (∑ r : Fin 19, rowValue r) = 456 := by
    simp_rw [hrows]
    decide +kernel
  exact good_of raw inverse hLeft hRight table htable 456 hsum (by norm_num)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem good22 : Good 22 := by
  let raw (i : Fin 22) : Fin 22 :=
    ⟨(#[7, 21, 3, 14, 10, 8, 13, 9, 5, 4, 11, 0, 15, 18, 6, 17, 20, 19, 1, 2, 12, 16].getD i.val 0) % 22, Nat.mod_lt _ (by decide)⟩
  let inverse (i : Fin 22) : Fin 22 :=
    ⟨(#[11, 18, 19, 2, 9, 8, 14, 0, 5, 7, 4, 10, 20, 6, 3, 12, 21, 15, 13, 17, 16, 1].getD i.val 0) % 22, Nat.mod_lt _ (by decide)⟩
  let table (i : Fin 22) : ℤ := #[0, 168, 170, 168, 170, 168, 168, 168, 168, 168, 170, 170, 170, 168, 168, 168, 168, 168, 170, 168, 170, 168].getD i.val 0
  have hLeft : Function.LeftInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have hRight : Function.RightInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have htable : ∀ t : Fin 22,
      (∑ a : Fin 22, |((raw a : ℕ) : ℤ) - ((raw (a+t) : ℕ) : ℤ)|) = table t := by
    intro t
    fin_cases t <;> decide +kernel
  let rowValue (r : Fin 22) : ℤ := ∑ s : Fin 22,
    if r < s then |3 * table (r-s) - (22 : ℤ) * (22+1)| else 0
  let rowTable (r : Fin 22) : ℤ := #[56, 54, 50, 48, 44, 42, 40, 38, 36, 34, 30, 26, 22, 20, 18, 16, 14, 12, 8, 6, 2, 0].getD r.val 0
  have hrows : ∀ r, rowValue r = rowTable r := by
    intro r
    fin_cases r <;> decide +kernel
  have hsum : (∑ r : Fin 22, rowValue r) = 616 := by
    simp_rw [hrows]
    decide +kernel
  exact good_of raw inverse hLeft hRight table htable 616 hsum (by norm_num)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem good25 : Good 25 := by
  let raw (i : Fin 25) : Fin 25 :=
    ⟨(#[13, 7, 24, 15, 0, 1, 5, 12, 19, 11, 6, 4, 20, 9, 17, 22, 21, 14, 23, 3, 16, 10, 2, 18, 8].getD i.val 0) % 25, Nat.mod_lt _ (by decide)⟩
  let inverse (i : Fin 25) : Fin 25 :=
    ⟨(#[4, 5, 22, 19, 11, 6, 10, 1, 24, 13, 21, 9, 7, 0, 17, 3, 20, 14, 23, 8, 12, 16, 15, 18, 2].getD i.val 0) % 25, Nat.mod_lt _ (by decide)⟩
  let table (i : Fin 25) : ℤ := #[0, 216, 216, 218, 216, 216, 218, 216, 216, 216, 218, 218, 216, 216, 218, 218, 216, 216, 216, 218, 216, 216, 218, 216, 216].getD i.val 0
  have hLeft : Function.LeftInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have hRight : Function.RightInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have htable : ∀ t : Fin 25,
      (∑ a : Fin 25, |((raw a : ℕ) : ℤ) - ((raw (a+t) : ℕ) : ℤ)|) = table t := by
    intro t
    fin_cases t <;> decide +kernel
  let rowValue (r : Fin 25) : ℤ := ∑ s : Fin 25,
    if r < s then |3 * table (r-s) - (25 : ℤ) * (25+1)| else 0
  let rowTable (r : Fin 25) : ℤ := #[64, 62, 60, 56, 54, 52, 48, 46, 44, 42, 38, 34, 32, 30, 26, 22, 20, 18, 16, 12, 10, 8, 4, 2, 0].getD r.val 0
  have hrows : ∀ r, rowValue r = rowTable r := by
    intro r
    fin_cases r <;> decide +kernel
  have hsum : (∑ r : Fin 25, rowValue r) = 800 := by
    simp_rw [hrows]
    decide +kernel
  exact good_of raw inverse hLeft hRight table htable 800 hsum (by norm_num)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem good28 : Good 28 := by
  let raw (i : Fin 28) : Fin 28 :=
    ⟨(#[26, 12, 14, 4, 27, 13, 15, 19, 25, 20, 10, 21, 5, 7, 17, 9, 8, 24, 16, 1, 22, 11, 23, 2, 0, 3, 6, 18].getD i.val 0) % 28, Nat.mod_lt _ (by decide)⟩
  let inverse (i : Fin 28) : Fin 28 :=
    ⟨(#[24, 19, 23, 25, 3, 12, 26, 13, 16, 15, 10, 21, 1, 5, 2, 6, 18, 14, 27, 7, 9, 11, 20, 22, 17, 8, 0, 4].getD i.val 0) % 28, Nat.mod_lt _ (by decide)⟩
  let table (i : Fin 28) : ℤ := #[0, 270, 272, 270, 270, 270, 272, 270, 270, 270, 270, 272, 272, 270, 272, 270, 272, 272, 270, 270, 270, 270, 272, 270, 270, 270, 272, 270].getD i.val 0
  have hLeft : Function.LeftInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have hRight : Function.RightInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have htable : ∀ t : Fin 28,
      (∑ a : Fin 28, |((raw a : ℕ) : ℤ) - ((raw (a+t) : ℕ) : ℤ)|) = table t := by
    intro t
    fin_cases t <;> decide +kernel
  let rowValue (r : Fin 28) : ℤ := ∑ s : Fin 28,
    if r < s then |3 * table (r-s) - (28 : ℤ) * (28+1)| else 0
  let rowTable (r : Fin 28) : ℤ := #[72, 70, 66, 64, 62, 60, 56, 54, 52, 50, 48, 44, 40, 38, 34, 32, 28, 24, 22, 20, 18, 16, 12, 10, 8, 6, 2, 0].getD r.val 0
  have hrows : ∀ r, rowValue r = rowTable r := by
    intro r
    fin_cases r <;> decide +kernel
  have hsum : (∑ r : Fin 28, rowValue r) = 1008 := by
    simp_rw [hrows]
    decide +kernel
  exact good_of raw inverse hLeft hRight table htable 1008 hsum (by norm_num)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem good31 : Good 31 := by
  let raw (i : Fin 31) : Fin 31 :=
    ⟨(#[6, 29, 19, 18, 28, 4, 25, 27, 20, 26, 5, 2, 15, 7, 11, 10, 14, 21, 17, 0, 8, 23, 13, 3, 24, 16, 22, 12, 30, 1, 9].getD i.val 0) % 31, Nat.mod_lt _ (by decide)⟩
  let inverse (i : Fin 31) : Fin 31 :=
    ⟨(#[19, 29, 11, 23, 5, 10, 0, 13, 20, 30, 15, 14, 27, 22, 16, 12, 25, 18, 3, 2, 8, 17, 26, 21, 24, 6, 9, 7, 4, 1, 28].getD i.val 0) % 31, Nat.mod_lt _ (by decide)⟩
  let table (i : Fin 31) : ℤ := #[0, 332, 330, 330, 330, 330, 332, 332, 330, 332, 330, 330, 330, 330, 330, 332, 332, 330, 330, 330, 330, 330, 332, 330, 332, 332, 330, 330, 330, 330, 332].getD i.val 0
  have hLeft : Function.LeftInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have hRight : Function.RightInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have htable : ∀ t : Fin 31,
      (∑ a : Fin 31, |((raw a : ℕ) : ℤ) - ((raw (a+t) : ℕ) : ℤ)|) = table t := by
    intro t
    fin_cases t <;> decide +kernel
  let rowValue (r : Fin 31) : ℤ := ∑ s : Fin 31,
    if r < s then |3 * table (r-s) - (31 : ℤ) * (31+1)| else 0
  let rowTable (r : Fin 31) : ℤ := #[80, 76, 74, 72, 70, 68, 64, 60, 58, 54, 52, 50, 48, 46, 44, 40, 36, 34, 32, 30, 28, 26, 22, 20, 16, 12, 10, 8, 6, 4, 0].getD r.val 0
  have hrows : ∀ r, rowValue r = rowTable r := by
    intro r
    fin_cases r <;> decide +kernel
  have hsum : (∑ r : Fin 31, rowValue r) = 1240 := by
    simp_rw [hrows]
    decide +kernel
  exact good_of raw inverse hLeft hRight table htable 1240 hsum (by norm_num)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem good34 : Good 34 := by
  let raw (i : Fin 34) : Fin 34 :=
    ⟨(#[28, 9, 25, 18, 2, 4, 27, 19, 29, 23, 10, 12, 21, 22, 30, 1, 31, 16, 0, 20, 5, 32, 14, 7, 6, 17, 13, 3, 8, 11, 24, 15, 26, 33].getD i.val 0) % 34, Nat.mod_lt _ (by decide)⟩
  let inverse (i : Fin 34) : Fin 34 :=
    ⟨(#[18, 15, 4, 27, 5, 20, 24, 23, 28, 1, 10, 29, 11, 26, 22, 31, 17, 25, 3, 7, 19, 12, 13, 9, 30, 2, 32, 6, 0, 8, 14, 16, 21, 33].getD i.val 0) % 34, Nat.mod_lt _ (by decide)⟩
  let table (i : Fin 34) : ℤ := #[0, 396, 396, 396, 396, 396, 396, 398, 396, 398, 398, 396, 396, 396, 398, 398, 396, 398, 396, 398, 398, 396, 396, 396, 398, 398, 396, 398, 396, 396, 396, 396, 396, 396].getD i.val 0
  have hLeft : Function.LeftInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have hRight : Function.RightInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have htable : ∀ t : Fin 34,
      (∑ a : Fin 34, |((raw a : ℕ) : ℤ) - ((raw (a+t) : ℕ) : ℤ)|) = table t := by
    intro t
    fin_cases t <;> decide +kernel
  let rowValue (r : Fin 34) : ℤ := ∑ s : Fin 34,
    if r < s then |3 * table (r-s) - (34 : ℤ) * (34+1)| else 0
  let rowTable (r : Fin 34) : ℤ := #[88, 86, 84, 82, 80, 78, 76, 72, 70, 66, 62, 60, 58, 56, 52, 48, 46, 42, 40, 36, 32, 30, 28, 26, 22, 18, 16, 12, 10, 8, 6, 4, 2, 0].getD r.val 0
  have hrows : ∀ r, rowValue r = rowTable r := by
    intro r
    fin_cases r <;> decide +kernel
  have hsum : (∑ r : Fin 34, rowValue r) = 1496 := by
    simp_rw [hrows]
    decide +kernel
  exact good_of raw inverse hLeft hRight table htable 1496 hsum (by norm_num)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem good37 : Good 37 := by
  let raw (i : Fin 37) : Fin 37 :=
    ⟨(#[22, 26, 21, 29, 33, 9, 30, 11, 5, 3, 25, 19, 27, 7, 36, 24, 16, 20, 0, 15, 31, 1, 23, 17, 2, 8, 13, 14, 6, 32, 35, 12, 10, 4, 28, 18, 34].getD i.val 0) % 37, Nat.mod_lt _ (by decide)⟩
  let inverse (i : Fin 37) : Fin 37 :=
    ⟨(#[18, 21, 24, 9, 33, 8, 28, 13, 25, 5, 32, 7, 31, 26, 27, 19, 16, 23, 35, 11, 17, 2, 0, 22, 15, 10, 1, 12, 34, 3, 6, 20, 29, 4, 36, 30, 14].getD i.val 0) % 37, Nat.mod_lt _ (by decide)⟩
  let table (i : Fin 37) : ℤ := #[0, 468, 468, 468, 470, 468, 468, 470, 470, 468, 468, 468, 470, 470, 470, 468, 468, 468, 468, 468, 468, 468, 468, 470, 470, 470, 468, 468, 468, 470, 470, 468, 468, 470, 468, 468, 468].getD i.val 0
  have hLeft : Function.LeftInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have hRight : Function.RightInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have htable : ∀ t : Fin 37,
      (∑ a : Fin 37, |((raw a : ℕ) : ℤ) - ((raw (a+t) : ℕ) : ℤ)|) = table t := by
    intro t
    fin_cases t <;> decide +kernel
  let rowValue (r : Fin 37) : ℤ := ∑ s : Fin 37,
    if r < s then |3 * table (r-s) - (37 : ℤ) * (37+1)| else 0
  let rowTable (r : Fin 37) : ℤ := #[96, 94, 92, 90, 86, 84, 82, 78, 74, 72, 70, 68, 64, 60, 56, 54, 52, 50, 48, 46, 44, 42, 40, 36, 32, 28, 26, 24, 22, 18, 14, 12, 10, 6, 4, 2, 0].getD r.val 0
  have hrows : ∀ r, rowValue r = rowTable r := by
    intro r
    fin_cases r <;> decide +kernel
  have hsum : (∑ r : Fin 37, rowValue r) = 1776 := by
    simp_rw [hrows]
    decide +kernel
  exact good_of raw inverse hLeft hRight table htable 1776 hsum (by norm_num)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem good40 : Good 40 := by
  let raw (i : Fin 40) : Fin 40 :=
    ⟨(#[16, 14, 28, 13, 17, 39, 15, 12, 31, 22, 29, 24, 30, 19, 3, 7, 36, 26, 4, 1, 33, 23, 32, 35, 20, 21, 27, 8, 6, 5, 25, 10, 34, 9, 18, 0, 2, 37, 11, 38].getD i.val 0) % 40, Nat.mod_lt _ (by decide)⟩
  let inverse (i : Fin 40) : Fin 40 :=
    ⟨(#[35, 19, 36, 14, 18, 29, 28, 15, 27, 33, 31, 38, 7, 3, 1, 6, 0, 4, 34, 13, 24, 25, 9, 21, 11, 30, 17, 26, 2, 10, 12, 8, 22, 20, 32, 23, 16, 37, 39, 5].getD i.val 0) % 40, Nat.mod_lt _ (by decide)⟩
  let table (i : Fin 40) : ℤ := #[0, 546, 548, 548, 546, 546, 548, 548, 548, 546, 548, 546, 546, 546, 546, 546, 546, 546, 546, 546, 548, 546, 546, 546, 546, 546, 546, 546, 546, 546, 548, 546, 548, 548, 548, 546, 546, 548, 548, 546].getD i.val 0
  have hLeft : Function.LeftInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have hRight : Function.RightInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have htable : ∀ t : Fin 40,
      (∑ a : Fin 40, |((raw a : ℕ) : ℤ) - ((raw (a+t) : ℕ) : ℤ)|) = table t := by
    intro t
    fin_cases t <;> decide +kernel
  let rowValue (r : Fin 40) : ℤ := ∑ s : Fin 40,
    if r < s then |3 * table (r-s) - (40 : ℤ) * (40+1)| else 0
  let rowTable (r : Fin 40) : ℤ := #[104, 102, 98, 94, 92, 90, 86, 82, 78, 76, 72, 70, 68, 66, 64, 62, 60, 58, 56, 54, 50, 48, 46, 44, 42, 40, 38, 36, 34, 32, 28, 26, 22, 18, 14, 12, 10, 6, 2, 0].getD r.val 0
  have hrows : ∀ r, rowValue r = rowTable r := by
    intro r
    fin_cases r <;> decide +kernel
  have hsum : (∑ r : Fin 40, rowValue r) = 2080 := by
    simp_rw [hrows]
    decide +kernel
  exact good_of raw inverse hLeft hRight table htable 2080 hsum (by norm_num)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem good43 : Good 43 := by
  let raw (i : Fin 43) : Fin 43 :=
    ⟨(#[34, 26, 33, 18, 2, 21, 12, 32, 37, 31, 38, 25, 40, 23, 5, 13, 19, 42, 10, 16, 20, 39, 0, 27, 6, 36, 41, 9, 35, 22, 7, 29, 28, 1, 11, 14, 4, 3, 30, 24, 15, 8, 17].getD i.val 0) % 43, Nat.mod_lt _ (by decide)⟩
  let inverse (i : Fin 43) : Fin 43 :=
    ⟨(#[22, 33, 4, 37, 36, 14, 24, 30, 41, 27, 18, 34, 6, 15, 35, 40, 19, 42, 3, 16, 20, 5, 29, 13, 39, 11, 1, 23, 32, 31, 38, 9, 7, 2, 0, 28, 25, 8, 10, 21, 12, 26, 17].getD i.val 0) % 43, Nat.mod_lt _ (by decide)⟩
  let table (i : Fin 43) : ℤ := #[0, 630, 632, 632, 630, 630, 630, 630, 632, 630, 630, 632, 630, 630, 630, 632, 630, 630, 632, 630, 632, 630, 630, 632, 630, 632, 630, 630, 632, 630, 630, 630, 632, 630, 630, 632, 630, 630, 630, 630, 632, 632, 630].getD i.val 0
  have hLeft : Function.LeftInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have hRight : Function.RightInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have htable : ∀ t : Fin 43,
      (∑ a : Fin 43, |((raw a : ℕ) : ℤ) - ((raw (a+t) : ℕ) : ℤ)|) = table t := by
    intro t
    fin_cases t <;> decide +kernel
  let rowValue (r : Fin 43) : ℤ := ∑ s : Fin 43,
    if r < s then |3 * table (r-s) - (43 : ℤ) * (43+1)| else 0
  let rowTable (r : Fin 43) : ℤ := #[112, 110, 106, 102, 100, 98, 96, 94, 90, 88, 86, 82, 80, 78, 76, 72, 70, 68, 64, 62, 58, 56, 54, 50, 48, 44, 42, 40, 36, 34, 32, 30, 26, 24, 22, 18, 16, 14, 12, 10, 6, 2, 0].getD r.val 0
  have hrows : ∀ r, rowValue r = rowTable r := by
    intro r
    fin_cases r <;> decide +kernel
  have hsum : (∑ r : Fin 43, rowValue r) = 2408 := by
    simp_rw [hrows]
    decide +kernel
  exact good_of raw inverse hLeft hRight table htable 2408 hsum (by norm_num)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem good46 : Good 46 := by
  let raw (i : Fin 46) : Fin 46 :=
    ⟨(#[37, 30, 1, 29, 31, 15, 22, 14, 34, 42, 2, 38, 10, 24, 0, 25, 6, 26, 43, 45, 40, 44, 23, 28, 41, 3, 9, 19, 39, 20, 11, 4, 8, 35, 16, 18, 33, 5, 12, 21, 36, 32, 13, 27, 17, 7].getD i.val 0) % 46, Nat.mod_lt _ (by decide)⟩
  let inverse (i : Fin 46) : Fin 46 :=
    ⟨(#[14, 2, 10, 25, 31, 37, 16, 45, 32, 26, 12, 30, 38, 42, 7, 5, 34, 44, 35, 27, 29, 39, 6, 22, 13, 15, 17, 43, 23, 3, 1, 4, 41, 36, 8, 33, 40, 0, 11, 28, 20, 24, 9, 18, 21, 19].getD i.val 0) % 46, Nat.mod_lt _ (by decide)⟩
  let table (i : Fin 46) : ℤ := #[0, 720, 722, 720, 720, 720, 722, 720, 722, 722, 720, 720, 722, 720, 720, 722, 720, 720, 720, 720, 722, 720, 720, 722, 720, 720, 722, 720, 720, 720, 720, 722, 720, 720, 722, 720, 720, 722, 722, 720, 722, 720, 720, 720, 722, 720].getD i.val 0
  have hLeft : Function.LeftInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have hRight : Function.RightInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have htable : ∀ t : Fin 46,
      (∑ a : Fin 46, |((raw a : ℕ) : ℤ) - ((raw (a+t) : ℕ) : ℤ)|) = table t := by
    intro t
    fin_cases t <;> decide +kernel
  let rowValue (r : Fin 46) : ℤ := ∑ s : Fin 46,
    if r < s then |3 * table (r-s) - (46 : ℤ) * (46+1)| else 0
  let rowTable (r : Fin 46) : ℤ := #[120, 118, 114, 112, 110, 108, 104, 102, 98, 94, 92, 90, 86, 84, 82, 78, 76, 74, 72, 70, 66, 64, 62, 58, 56, 54, 50, 48, 46, 44, 42, 38, 36, 34, 30, 28, 26, 22, 18, 16, 12, 10, 8, 6, 2, 0].getD r.val 0
  have hrows : ∀ r, rowValue r = rowTable r := by
    intro r
    fin_cases r <;> decide +kernel
  have hsum : (∑ r : Fin 46, rowValue r) = 2760 := by
    simp_rw [hrows]
    decide +kernel
  exact good_of raw inverse hLeft hRight table htable 2760 hsum (by norm_num)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem good49 : Good 49 := by
  let raw (i : Fin 49) : Fin 49 :=
    ⟨(#[41, 1, 19, 15, 34, 32, 2, 29, 43, 26, 33, 14, 40, 48, 18, 38, 4, 28, 10, 39, 21, 8, 9, 24, 7, 13, 5, 22, 37, 20, 11, 46, 3, 6, 35, 45, 36, 44, 25, 0, 17, 23, 27, 16, 30, 31, 12, 42, 47].getD i.val 0) % 49, Nat.mod_lt _ (by decide)⟩
  let inverse (i : Fin 49) : Fin 49 :=
    ⟨(#[39, 1, 6, 32, 16, 26, 33, 24, 21, 22, 18, 30, 46, 25, 11, 3, 43, 40, 14, 2, 29, 20, 27, 41, 23, 38, 9, 42, 17, 7, 44, 45, 5, 10, 4, 34, 36, 28, 15, 19, 12, 0, 47, 8, 37, 35, 31, 48, 13].getD i.val 0) % 49, Nat.mod_lt _ (by decide)⟩
  let table (i : Fin 49) : ℤ := #[0, 816, 816, 818, 816, 818, 816, 818, 816, 818, 816, 816, 818, 816, 816, 816, 816, 816, 816, 816, 816, 818, 818, 816, 818, 818, 816, 818, 818, 816, 816, 816, 816, 816, 816, 816, 816, 818, 816, 816, 818, 816, 818, 816, 818, 816, 818, 816, 816].getD i.val 0
  have hLeft : Function.LeftInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have hRight : Function.RightInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have htable : ∀ t : Fin 49,
      (∑ a : Fin 49, |((raw a : ℕ) : ℤ) - ((raw (a+t) : ℕ) : ℤ)|) = table t := by
    intro t
    fin_cases t <;> decide +kernel
  let rowValue (r : Fin 49) : ℤ := ∑ s : Fin 49,
    if r < s then |3 * table (r-s) - (49 : ℤ) * (49+1)| else 0
  let rowTable (r : Fin 49) : ℤ := #[128, 126, 124, 120, 118, 114, 112, 108, 106, 102, 100, 98, 94, 92, 90, 88, 86, 84, 82, 80, 78, 74, 70, 68, 64, 60, 58, 54, 50, 48, 46, 44, 42, 40, 38, 36, 34, 30, 28, 26, 22, 20, 16, 14, 10, 8, 4, 2, 0].getD r.val 0
  have hrows : ∀ r, rowValue r = rowTable r := by
    intro r
    fin_cases r <;> decide +kernel
  have hsum : (∑ r : Fin 49, rowValue r) = 3136 := by
    simp_rw [hrows]
    decide +kernel
  exact good_of raw inverse hLeft hRight table htable 3136 hsum (by norm_num)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem good52 : Good 52 := by
  let raw (i : Fin 52) : Fin 52 :=
    ⟨(#[51, 20, 13, 3, 27, 26, 37, 30, 22, 45, 2, 49, 47, 46, 15, 33, 43, 35, 14, 17, 40, 8, 38, 36, 5, 12, 29, 7, 11, 4, 48, 25, 42, 6, 0, 44, 31, 18, 41, 28, 39, 9, 19, 1, 16, 23, 21, 34, 24, 10, 50, 32].getD i.val 0) % 52, Nat.mod_lt _ (by decide)⟩
  let inverse (i : Fin 52) : Fin 52 :=
    ⟨(#[34, 43, 10, 3, 29, 24, 33, 27, 21, 41, 49, 28, 25, 2, 18, 14, 44, 19, 37, 42, 1, 46, 8, 45, 48, 31, 5, 4, 39, 26, 7, 36, 51, 15, 47, 17, 23, 6, 22, 40, 20, 38, 32, 16, 35, 9, 13, 12, 30, 11, 50, 0].getD i.val 0) % 52, Nat.mod_lt _ (by decide)⟩
  let table (i : Fin 52) : ℤ := #[0, 920, 920, 920, 920, 918, 918, 920, 918, 918, 918, 918, 918, 918, 918, 918, 920, 918, 918, 918, 918, 920, 920, 918, 918, 918, 920, 918, 918, 918, 920, 920, 918, 918, 918, 918, 920, 918, 918, 918, 918, 918, 918, 918, 918, 920, 918, 918, 920, 920, 920, 920].getD i.val 0
  have hLeft : Function.LeftInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have hRight : Function.RightInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have htable : ∀ t : Fin 52,
      (∑ a : Fin 52, |((raw a : ℕ) : ℤ) - ((raw (a+t) : ℕ) : ℤ)|) = table t := by
    intro t
    fin_cases t <;> decide +kernel
  let rowValue (r : Fin 52) : ℤ := ∑ s : Fin 52,
    if r < s then |3 * table (r-s) - (52 : ℤ) * (52+1)| else 0
  let rowTable (r : Fin 52) : ℤ := #[136, 132, 128, 124, 120, 118, 116, 112, 110, 108, 106, 104, 102, 100, 98, 96, 92, 90, 88, 86, 84, 80, 76, 74, 72, 70, 66, 64, 62, 60, 56, 52, 50, 48, 46, 44, 40, 38, 36, 34, 32, 30, 28, 26, 24, 20, 18, 16, 12, 8, 4, 0].getD r.val 0
  have hrows : ∀ r, rowValue r = rowTable r := by
    intro r
    fin_cases r <;> decide +kernel
  have hsum : (∑ r : Fin 52, rowValue r) = 3536 := by
    simp_rw [hrows]
    decide +kernel
  exact good_of raw inverse hLeft hRight table htable 3536 hsum (by norm_num)

end OMA.ALatin52

theorem OMA.solution : OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R2.H1 := by
  intro n h3 h52
  have hn : n = 1 ∨ n = 4 ∨ n = 7 ∨ n = 10 ∨ n = 13 ∨ n = 16 ∨ n = 19 ∨ n = 22 ∨ n = 25 ∨ n = 28 ∨ n = 31 ∨ n = 34 ∨ n = 37 ∨ n = 40 ∨ n = 43 ∨ n = 46 ∨ n = 49 ∨ n = 52 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [OMA.ALatin52.good1, OMA.ALatin52.good4, OMA.ALatin52.good7, OMA.ALatin52.good10, OMA.ALatin52.good13, OMA.ALatin52.good16, OMA.ALatin52.good19, OMA.ALatin52.good22, OMA.ALatin52.good25, OMA.ALatin52.good28, OMA.ALatin52.good31, OMA.ALatin52.good34, OMA.ALatin52.good37, OMA.ALatin52.good40, OMA.ALatin52.good43, OMA.ALatin52.good46, OMA.ALatin52.good49, OMA.ALatin52.good52]
