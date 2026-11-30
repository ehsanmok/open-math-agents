import OMAReductions.R_oeis_a036685_R1
import Mathlib
-- Step oeis-a036685.R1.H1: hypothesis H1 of reduction oeis-a036685.R1
-- Credit: @ehsanmok
-- Idea: a literal table of the Grundy values for n ≤ 400; the kernel checks that each entry is the mex of its
-- option set, and strong induction shows every Grundy function agrees with the table there.

namespace OMA.AA036685

/-- Grundy values of Grundy's game for heaps `0..400`, packed in 5-bit fields (entry `n` at bit `5 n`). -/
def T : ℕ :=
  352186383993758311521076591801828964926937464842238914840260659781143894678044291590800229540110318796913013859044511585812296260421289154076547577259385109431317706319908366682641932793402828278779778606092431052337959967933239127561582145546329835424715989490620541170682901272255015243049215130459305140424192630346112360278945801853728026561384950490592934874299231991320044592210261249768677919696412381788434117739398697259638811573290642672197337620136610269989351462063053844400731518389863963286300183652002056087549261526213736213642080135019778525525269056582115998096080287228836125847093248

/-- Table lookup. -/
def t (n : ℕ) : ℕ := (T >>> (5 * n)) % 32

/-- Option values of a heap of size `n`, computed from the table. -/
def opts (n : ℕ) : List ℕ :=
  ((List.range n).filter (fun a => 1 ≤ a ∧ a < n - a)).map (fun a => t a ^^^ t (n - a))

/-- The table entry is the mex of the option values. -/
theorem check : ∀ n < 401, t n ∉ opts n ∧ ∀ m < t n, m ∈ opts n := by
  decide +kernel

/-- The listed zeros. -/
def Z : List ℕ := [0, 1, 2, 4, 7, 10, 20, 23, 26, 50, 53, 270, 273, 276, 282, 285, 288,
  316, 334, 337, 340, 346, 359, 362, 365, 386, 389, 392, 566, 630, 633, 636, 639, 673, 676,
  682, 685, 923, 926, 929, 932, 1222]

theorem zeros : ∀ n < 401, (t n = 0 ↔ n ∈ Z) := by
  decide +kernel

theorem mem_opts {n a : ℕ} (h1 : 1 ≤ a) (h2 : a < n - a) : t a ^^^ t (n - a) ∈ opts n := by
  unfold opts
  exact List.mem_map.2 ⟨a, List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simp [h1, h2]⟩, rfl⟩

theorem of_mem_opts {n m : ℕ} (h : m ∈ opts n) :
    ∃ a, 1 ≤ a ∧ a < n - a ∧ t a ^^^ t (n - a) = m := by
  unfold opts at h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
  have := (List.mem_filter.1 ha).2
  simp only [decide_eq_true_eq] at this
  exact ⟨a, this.1, this.2, rfl⟩

theorem agree (g : ℕ → ℕ) (hg : OMA.S_oeis_a036685.IsGrundyFunction g) :
    ∀ n, n ≤ 400 → g n = t n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  obtain ⟨hA, hB⟩ := check n (by omega)
  rw [hg n]
  set S := {m : ℕ | ∀ a b : ℕ, 1 ≤ a → a < b → a + b = n → (g a ^^^ g b) ≠ m} with hS
  have hmem : t n ∈ S := by
    intro a b h1 h2 h3 h4
    apply hA
    rw [ih a (by omega) (by omega), ih b (by omega) (by omega)] at h4
    have hb : b = n - a := by omega
    subst hb
    rw [← h4]
    exact mem_opts h1 (by omega)
  have hnot : ∀ m < t n, m ∉ S := by
    intro m hm hmS
    obtain ⟨a, h1, h2, h3⟩ := of_mem_opts (hB m hm)
    apply hmS a (n - a) h1 h2 (by omega)
    rw [ih a (by omega) (by omega), ih (n - a) (by omega) (by omega), h3]
  apply le_antisymm (Nat.sInf_le hmem)
  exact not_lt.1 fun hlt => hnot _ hlt (Nat.sInf_mem ⟨_, hmem⟩)

end OMA.AA036685

namespace OMA.R_oeis_a036685_R1

theorem h1 : H1 := by
  intro g hg n hn
  rw [OMA.AA036685.agree g hg n hn, OMA.AA036685.zeros n (by omega)]
  simp [OMA.AA036685.Z]

end OMA.R_oeis_a036685_R1
