import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R3
import Mathlib
-- Step Erdos647.erdos_647.variants.infinite.R3.H2: hypothesis H2 of reduction Erdos647.erdos_647.variants.infinite.R3
-- Credit: @ehsanmok
-- The divisor count is submultiplicative (divisors (j p) = divisors j * divisors p), so d(jp) <= 2 d(j); every
-- divisor of j other than j is at most j/2, so d(j) <= j/2 + 1 and d(jp) <= 2 (j/2 + 1) <= j + 2.

namespace OMA.AErdos647H2

theorem card_divisors_le (j : ℕ) (hj : 0 < j) : j.divisors.card ≤ j / 2 + 1 := by
  have hsub : j.divisors ⊆ insert j (Finset.Icc 1 (j / 2)) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨c, hc⟩, -⟩ := hd
    rw [Finset.mem_insert, Finset.mem_Icc]
    by_cases hdj : d = j
    · exact Or.inl hdj
    · right
      have hc0 : c ≠ 0 := by rintro rfl; omega
      have hc1 : c ≠ 1 := by rintro rfl; omega
      have hd0 : d ≠ 0 := by rintro rfl; omega
      constructor
      · omega
      · have : 2 ≤ c := by omega
        have : 2 * d ≤ j := by rw [hc]; nlinarith
        omega
  calc j.divisors.card ≤ (insert j (Finset.Icc 1 (j / 2))).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (j / 2)).card + 1 := Finset.card_insert_le _ _
    _ = j / 2 + 1 := by rw [Nat.card_Icc]; omega

end OMA.AErdos647H2

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_infinite_R3.H2 := by
  intro j p hj hp
  have h1 : (j * p).divisors.card ≤ j.divisors.card * p.divisors.card := by
    rw [Nat.divisors_mul]; exact Finset.card_mul_le
  have h2 : p.divisors.card = 2 := by rw [Nat.Prime.divisors hp]; simp [hp.one_lt.ne]
  have h3 := OMA.AErdos647H2.card_divisors_le j hj
  rw [h2] at h1
  omega
