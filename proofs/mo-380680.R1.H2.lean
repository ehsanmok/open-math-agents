import OMAReductions.R_mo_380680_R1
import Mathlib
-- Step mo-380680.R1.H2: hypothesis H2 of reduction mo-380680.R1
-- Credit: @ehsanmok
-- Layer-cake: fibre counts of a Folner set of G give level sets in G/N, one of which is Folner.

namespace OMA.AMo380680

open Finset

variable {G Q : Type} [Group G] [Group Q] [DecidableEq G] [DecidableEq Q]

theorem ncard_eq {α : Type} [DecidableEq α] [Mul α] (s : α) (F : Finset α) :
    (((fun x => s * x) '' (F : Set α)) \ (F : Set α)).ncard =
      ((F.image (fun x => s * x)) \ F).card := by
  rw [← Finset.coe_image, ← Finset.coe_sdiff, Set.ncard_coe_finset]

/-- Number of points of `F` in the fibre over `q`. -/
def w (p : G →* Q) (F : Finset G) (q : Q) : ℕ := (F.filter (fun x => p x = q)).card

/-- Level set of the fibre weights. -/
def lev (p : G →* Q) (F : Finset G) (t : ℕ) : Finset Q :=
  (F.image p).filter (fun q => t ≤ w p F q)

omit [DecidableEq G] in
theorem mem_image_of_pos (p : G →* Q) (F : Finset G) (q : Q) (h : 0 < w p F q) :
    q ∈ F.image p := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h
  simp only [Finset.mem_filter] at hx
  exact Finset.mem_image.mpr ⟨x, hx.1, hx.2⟩

omit [DecidableEq G] in
theorem card_eq_sum_w (p : G →* Q) (F : Finset G) :
    F.card = ∑ q ∈ F.image p, w p F q :=
  Finset.card_eq_sum_card_fiberwise (fun _ hx => Finset.mem_image_of_mem p hx)

omit [DecidableEq G] in
theorem layer_cake (p : G →* Q) (F : Finset G) :
    ∑ t ∈ Icc 1 F.card, (lev p F t).card = F.card := by
  conv_rhs => rw [card_eq_sum_w p F]
  simp only [lev, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.card_filter]
  have hle : w p F q ≤ F.card := Finset.card_filter_le _ _
  have : (Icc 1 F.card).filter (fun t => t ≤ w p F q) = Icc 1 (w p F q) := by
    ext t
    simp only [mem_filter, mem_Icc]
    omega
  rw [this, Nat.card_Icc]
  omega

omit [DecidableEq G] in
theorem diff_le (p : G →* Q) (F : Finset G) (s' : Q) (t : ℕ) (ht : 1 ≤ t) :
    (((lev p F t).image (fun q => s' * q)) \ lev p F t).card ≤
      ((F.image p).filter (fun q => w p F (s' * q) < t ∧ t ≤ w p F q)).card := by
  calc _ ≤ (((lev p F t).filter (fun q => s' * q ∉ lev p F t)).image (fun q => s' * q)).card := by
        apply card_le_card
        intro y hy
        simp only [mem_sdiff, mem_image] at hy
        obtain ⟨⟨q, hq, rfl⟩, hn⟩ := hy
        exact mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, hn⟩, rfl⟩
    _ ≤ ((lev p F t).filter (fun q => s' * q ∉ lev p F t)).card := card_image_le
    _ ≤ _ := by
        apply card_le_card
        intro q hq
        simp only [lev, mem_filter] at hq ⊢
        obtain ⟨⟨hqU, htq⟩, hn⟩ := hq
        refine ⟨hqU, ?_, htq⟩
        by_contra hc
        have hc' := not_lt.mp hc
        exact hn ⟨mem_image_of_pos p F _ (by omega), hc'⟩

omit [DecidableEq G] in
theorem sum_diff_le (p : G →* Q) (F : Finset G) (s' : Q) :
    ∑ t ∈ Icc 1 F.card, (((lev p F t).image (fun q => s' * q)) \ lev p F t).card ≤
      ∑ q ∈ F.image p, (w p F q - w p F (s' * q)) := by
  calc _ ≤ ∑ t ∈ Icc 1 F.card,
          ((F.image p).filter (fun q => w p F (s' * q) < t ∧ t ≤ w p F q)).card :=
        sum_le_sum fun t ht => diff_le p F s' t (mem_Icc.mp ht).1
    _ = ∑ q ∈ F.image p,
          ((Icc 1 F.card).filter (fun t => w p F (s' * q) < t ∧ t ≤ w p F q)).card := by
        simp only [card_filter]
        rw [sum_comm]
    _ ≤ _ := by
        apply sum_le_sum
        intro q _
        calc _ ≤ (Ioc (w p F (s' * q)) (w p F q)).card := by
              apply card_le_card
              intro t
              simp only [mem_filter, mem_Ioc]
              tauto
          _ = _ := Nat.card_Ioc _ _

theorem fibre_le (p : G →* Q) (F : Finset G) (s : G) (q : Q) :
    w p F q - w p F (p s * q) ≤
      (((F.image (fun x => s * x)) \ F).filter (fun y => p y = p s * q)).card := by
  have h1 : w p F q ≤ ((F.image (fun x => s * x)).filter (fun y => p y = p s * q)).card := by
    unfold w
    rw [← card_image_of_injective _ (mul_right_injective s)]
    apply card_le_card
    intro y hy
    simp only [mem_image, mem_filter] at hy ⊢
    obtain ⟨x, ⟨hx, hxq⟩, rfl⟩ := hy
    exact ⟨⟨x, hx, rfl⟩, by rw [map_mul, hxq]⟩
  have h2 : ((F.image (fun x => s * x)).filter (fun y => p y = p s * q)) \
      F.filter (fun y => p y = p s * q) ⊆
      ((F.image (fun x => s * x)) \ F).filter (fun y => p y = p s * q) := by
    intro y
    simp only [mem_sdiff, mem_filter]
    tauto
  have h3 := le_card_sdiff (F.filter (fun y => p y = p s * q))
    ((F.image (fun x => s * x)).filter (fun y => p y = p s * q))
  have h4 := card_le_card h2
  unfold w at h1 ⊢
  omega

theorem sum_fibre_le (p : G →* Q) (F : Finset G) (s : G) :
    ∑ q ∈ F.image p, (w p F q - w p F (p s * q)) ≤ ((F.image (fun x => s * x)) \ F).card := by
  calc _ ≤ ∑ q ∈ F.image p,
          (((F.image (fun x => s * x)) \ F).filter (fun y => p y = p s * q)).card :=
        sum_le_sum fun q _ => fibre_le p F s q
    _ = ∑ r ∈ (F.image p).image (fun q => p s * q),
          (((F.image (fun x => s * x)) \ F).filter (fun y => p y = r)).card := by
        rw [Finset.sum_image (g := fun q : Q => p s * q) (fun a _ b _ h => mul_left_cancel h)]
    _ = _ := by
        symm
        apply Finset.card_eq_sum_card_fiberwise
        intro y hy
        simp only [coe_sdiff, coe_image, Set.mem_sdiff, Set.mem_image, mem_coe] at hy
        obtain ⟨⟨x, hx, rfl⟩, _⟩ := hy
        simp only [coe_image, Set.mem_image, mem_coe, map_mul]
        exact ⟨p x, ⟨x, hx, rfl⟩, rfl⟩

theorem folner_of_surj (p : G →* Q) (hp : Function.Surjective p)
    (hG : OMA.S_mo_380680.Folner G) : OMA.S_mo_380680.Folner Q := by
  intro S' ε hε
  set k : ℝ := S'.card + 1 with hk_def
  have hk : 0 < k := by positivity
  obtain ⟨F, hFne, hF⟩ := hG (S'.image (Function.surjInv hp)) (ε / k) (div_pos hε hk)
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast hFne.card_pos
  have key : ∀ s' ∈ S', ((∑ t ∈ Icc 1 F.card,
      (((lev p F t).image (fun q => s' * q)) \ lev p F t).card : ℕ) : ℝ) ≤ ε / k * F.card := by
    intro s' hs'
    have h := hF (Function.surjInv hp s') (mem_image_of_mem _ hs')
    rw [ncard_eq] at h
    have h2 := sum_diff_le p F s'
    have h3 := sum_fibre_le p F (Function.surjInv hp s')
    rw [Function.surjInv_eq hp] at h3
    have h4 := h2.trans h3
    exact le_trans (by exact_mod_cast h4) h.le
  have total : ∑ t ∈ Icc 1 F.card, (∑ s' ∈ S',
      ((((lev p F t).image (fun q => s' * q)) \ lev p F t).card : ℝ)) <
      ∑ t ∈ Icc 1 F.card, ε * ((lev p F t).card : ℝ) := by
    rw [sum_comm]
    calc ∑ s' ∈ S', ∑ t ∈ Icc 1 F.card,
          ((((lev p F t).image (fun q => s' * q)) \ lev p F t).card : ℝ)
        ≤ ∑ s' ∈ S', ε / k * F.card := by
          apply sum_le_sum
          intro s' hs'
          have := key s' hs'
          push_cast at this
          exact this
      _ = S'.card * (ε / k * F.card) := by rw [sum_const, nsmul_eq_mul]
      _ < k * (ε / k * F.card) := by
          apply mul_lt_mul_of_pos_right _ (by positivity)
          rw [hk_def]
          linarith
      _ = ε * F.card := by field_simp
      _ = ∑ t ∈ Icc 1 F.card, ε * ((lev p F t).card : ℝ) := by
          rw [← mul_sum]
          congr 1
          exact_mod_cast (layer_cake p F).symm
  obtain ⟨t, _, hlt⟩ := exists_lt_of_sum_lt total
  have hnn : (0 : ℝ) ≤ ∑ s' ∈ S',
      ((((lev p F t).image (fun q => s' * q)) \ lev p F t).card : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨lev p F t, ?_, ?_⟩
  · have hpos : (0 : ℝ) < ε * ((lev p F t).card : ℝ) := lt_of_le_of_lt hnn hlt
    have : (0 : ℝ) < ((lev p F t).card : ℝ) := pos_of_mul_pos_right hpos hε.le
    exact card_pos.mp (by exact_mod_cast this)
  · intro s' hs'
    rw [ncard_eq]
    exact lt_of_le_of_lt
      (single_le_sum (f := fun s' => ((((lev p F t).image (fun q => s' * q)) \
        lev p F t).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) hs') hlt

end OMA.AMo380680

theorem OMA.solution : OMA.R_mo_380680_R1.H2 := by
  intro G _ N _ hG
  classical
  exact OMA.AMo380680.folner_of_surj (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) hG

