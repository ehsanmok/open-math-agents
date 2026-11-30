import OMAReductions.R_burdzy_brownian_trace_arcs_finite_intersection_R1
import Mathlib

-- Step burdzy-brownian-trace-arcs-finite-intersection.R1.H3: hypothesis H3 of reduction burdzy-brownian-trace-arcs-finite-intersection.R1
-- Credit: @ehsanmok
-- Arc extraction. Zorn gives a minimal closed A in [0,1] containing 0 and 1 such that p agrees at
-- both ends of every gap of A; q = p o (last point of A before t) is continuous and has interval
-- fibres. A continuous monotone H with the same fibres as q (a weighted sum of truncated sup-
-- distances) gives a quotient map onto an interval, and q factors through it as an injective path.

open Set Filter Topology Function
open scoped unitInterval

namespace OMA.ABurdzyArc

section L1

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Closed sets containing both endpoints such that `p` agrees at the two ends of every gap. -/
def Good (p : I → X) (A : Set I) : Prop :=
  IsClosed A ∧ (0 : I) ∈ A ∧ (1 : I) ∈ A ∧
    ∀ a ∈ A, ∀ b ∈ A, a < b → (∀ c ∈ A, c ∉ Ioo a b) → p a = p b

theorem good_univ (p : I → X) : Good p univ := by
  refine ⟨isClosed_univ, mem_univ _, mem_univ _, fun a _ b _ hab h => ?_⟩
  obtain ⟨c, hc⟩ := exists_between hab
  exact absurd hc (h c (mem_univ _))

theorem good_sInter {p : I → X} (hp : Continuous p) {c : Set (Set I)}
    (hc : ∀ A ∈ c, Good p A) (hch : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    Good p (⋂₀ c) := by
  refine ⟨isClosed_sInter fun A hA => (hc A hA).1, mem_sInter.2 fun A hA => (hc A hA).2.1,
    mem_sInter.2 fun A hA => (hc A hA).2.2.1, ?_⟩
  intro a ha b hb hab hgap
  by_contra hne'
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hne'
  have hUa : p ⁻¹' U ∈ 𝓝 a := hp.continuousAt.preimage_mem_nhds (hU.mem_nhds haU)
  have hVb : p ⁻¹' V ∈ 𝓝 b := hp.continuousAt.preimage_mem_nhds (hV.mem_nhds hbV)
  obtain ⟨u, ⟨hau, hub⟩, hu⟩ := exists_Ico_subset_of_mem_nhds' hUa hab
  obtain ⟨c₁, hac₁, hc₁u⟩ := exists_between hau
  obtain ⟨l, ⟨hc₁l, hlb⟩, hl⟩ := exists_Ioc_subset_of_mem_nhds' hVb (hc₁u.trans_le hub)
  obtain ⟨d₁, hld₁, hd₁b⟩ := exists_between hlb
  have hex : ∃ A ∈ c, ∀ z ∈ A, z ∉ Icc c₁ d₁ := by
    by_contra hall
    push_neg at hall
    have : Nonempty c := hne.to_subtype
    have key := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun A : c => (A : Set I) ∩ Icc c₁ d₁) ?_ ?_ ?_ ?_
    · obtain ⟨z, hz⟩ := key
      rw [mem_iInter] at hz
      have hzc : z ∈ ⋂₀ c := mem_sInter.2 fun A hA => (hz ⟨A, hA⟩).1
      have hzI : z ∈ Icc c₁ d₁ := (hz ⟨_, hne.some_mem⟩).2
      exact hgap z hzc ⟨hac₁.trans_le hzI.1, hzI.2.trans_lt hd₁b⟩
    · intro A B
      rcases hch.total A.2 B.2 with h | h
      · exact ⟨A, subset_rfl, inter_subset_inter_left _ h⟩
      · exact ⟨B, inter_subset_inter_left _ h, subset_rfl⟩
    · intro A
      obtain ⟨z, hz, hz'⟩ := hall A A.2
      exact ⟨z, hz, hz'⟩
    · intro A
      exact ((hc A A.2).1.inter isClosed_Icc).isCompact
    · intro A
      exact (hc A A.2).1.inter isClosed_Icc
  obtain ⟨A, hAc, hAK⟩ := hex
  have hGA := hc A hAc
  have haA : a ∈ A := mem_sInter.1 ha A hAc
  have hbA : b ∈ A := mem_sInter.1 hb A hAc
  have ha'A : sSup (A ∩ Iic c₁) ∈ A :=
    (IsClosed.sSup_mem (s := A ∩ Iic c₁) ⟨a, haA, hac₁.le⟩ (hGA.1.inter isClosed_Iic)).1
  have haa' : a ≤ sSup (A ∩ Iic c₁) := le_sSup ⟨haA, hac₁.le⟩
  have ha'c : sSup (A ∩ Iic c₁) ≤ c₁ := sSup_le fun z hz => hz.2
  have hb'A : sInf (A ∩ Ici d₁) ∈ A :=
    (IsClosed.sInf_mem (s := A ∩ Ici d₁) ⟨b, hbA, hd₁b.le⟩ (hGA.1.inter isClosed_Ici)).1
  have hb'b : sInf (A ∩ Ici d₁) ≤ b := sInf_le ⟨hbA, hd₁b.le⟩
  have hdb' : d₁ ≤ sInf (A ∩ Ici d₁) := le_sInf fun z hz => hz.2
  have hlt : sSup (A ∩ Iic c₁) < sInf (A ∩ Ici d₁) :=
    ha'c.trans_lt ((hc₁l.trans_lt hld₁).trans_le hdb')
  have heq := hGA.2.2.2 _ ha'A _ hb'A hlt (by
    intro z hz hzI
    rcases le_or_gt z c₁ with h1 | h1
    · exact absurd (le_sSup ⟨hz, h1⟩ : z ≤ sSup (A ∩ Iic c₁)) (not_le.2 hzI.1)
    rcases le_or_gt d₁ z with h2 | h2
    · exact absurd (sInf_le ⟨hz, h2⟩ : sInf (A ∩ Ici d₁) ≤ z) (not_le.2 hzI.2)
    exact hAK z hz ⟨h1.le, h2.le⟩)
  have hpa : p (sSup (A ∩ Iic c₁)) ∈ U := hu ⟨haa', ha'c.trans_lt hc₁u⟩
  have hpb : p (sInf (A ∩ Ici d₁)) ∈ V := hl ⟨hld₁.trans_le hdb', hb'b⟩
  rw [← heq] at hpb
  exact Set.disjoint_left.1 hUV hpa hpb

theorem exists_minimal {p : I → X} (hp : Continuous p) : ∃ A, Minimal (Good p) A := by
  obtain ⟨m, hm⟩ := zorn_superset {A | Good p A} fun c hc hch => by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨univ, good_univ p, fun s hs => by simp at hs⟩
    · exact ⟨⋂₀ c, good_sInter hp hc hch hne, fun s hs => sInter_subset_of_mem hs⟩
  exact ⟨m, hm⟩

theorem minimal_gap {p : I → X} {A : Set I} (hA : Minimal (Good p) A) {s t : I}
    (hs : s ∈ A) (ht : t ∈ A) (hst : s < t) (h : p s = p t) : ∀ c ∈ A, c ∉ Ioo s t := by
  have hG := hA.prop
  have hA' : Good p (A \ Ioo s t) := by
    refine ⟨hG.1.sdiff isOpen_Ioo, ⟨hG.2.1, fun h0 => ?_⟩, ⟨hG.2.2.1, fun h1 => ?_⟩, ?_⟩
    · exact not_lt.2 (show (0 : I) ≤ s from bot_le) h0.1
    · exact not_lt.2 (show t ≤ (1 : I) from le_top) h1.2
    intro a ha b hb hab hgap
    by_cases hc : ∀ c ∈ A, c ∉ Ioo a b
    · exact hG.2.2.2 a ha.1 b hb.1 hab hc
    push_neg at hc
    obtain ⟨c, hcA, hcab⟩ := hc
    have hcst : c ∈ Ioo s t := by
      by_contra hn
      exact hgap c ⟨hcA, hn⟩ hcab
    have hsA' : s ∈ A \ Ioo s t := ⟨hs, fun h => lt_irrefl s h.1⟩
    have htA' : t ∈ A \ Ioo s t := ⟨ht, fun h => lt_irrefl t h.2⟩
    have h1 : s ≤ a := by
      by_contra h1
      push_neg at h1
      exact hgap s hsA' ⟨h1, hcst.1.trans hcab.2⟩
    have h2 : b ≤ t := by
      by_contra h2
      push_neg at h2
      exact hgap t htA' ⟨hcab.1.trans hcst.2, h2⟩
    have h3 : a = s := by
      by_contra h3
      exact ha.2 ⟨lt_of_le_of_ne h1 (Ne.symm h3), hab.trans_le h2⟩
    have h4 : b = t := by
      by_contra h4
      exact hb.2 ⟨h1.trans_lt hab, lt_of_le_of_ne h2 h4⟩
    rw [h3, h4, h]
  have hEq := hA.eq_of_subset hA' sdiff_subset
  intro c hc hcst
  have hc' : c ∈ A \ Ioo s t := by rw [hEq]; exact hc
  exact hc'.2 hcst

/-- The last point of `A` before `t`. -/
noncomputable def rho (A : Set I) (t : I) : I := sSup (A ∩ Iic t)

theorem rho_le (A : Set I) (t : I) : rho A t ≤ t := sSup_le fun _ hz => hz.2

theorem le_rho {A : Set I} {c t : I} (hc : c ∈ A) (hct : c ≤ t) : c ≤ rho A t :=
  le_sSup ⟨hc, hct⟩

theorem rho_mono (A : Set I) : Monotone (rho A) := fun _ _ hst =>
  sSup_le_sSup (inter_subset_inter_right _ (Iic_subset_Iic.2 hst))

theorem rho_mem {A : Set I} (hA : IsClosed A) (h0 : (0 : I) ∈ A) (t : I) : rho A t ∈ A :=
  (IsClosed.sSup_mem (s := A ∩ Iic t) ⟨0, h0, show (0 : I) ≤ t from bot_le⟩ (hA.inter isClosed_Iic)).1

theorem rho_self {A : Set I} {c : I} (hc : c ∈ A) : rho A c = c :=
  le_antisymm (rho_le A c) (le_rho hc le_rfl)

theorem gap_eq {p : I → X} {A : Set I} (hA : Good p A) {a b : I} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≤ b) (h : ∀ c ∈ A, c ∉ Ioo a b) : p a = p b := by
  rcases hab.lt_or_eq with hab | rfl
  · exact hA.2.2.2 a ha b hb hab h
  · rfl

theorem sSup_mem_of_subset {A S : Set I} (hA : IsClosed A) (h0 : (0 : I) ∈ A) (hS : S ⊆ A) :
    sSup S ∈ A := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [sSup_empty]
    exact h0
  · exact hA.closure_subset_iff.2 hS (sSup_mem_closure hne)

theorem sInf_mem_of_subset {A S : Set I} (hA : IsClosed A) (h1 : (1 : I) ∈ A) (hS : S ⊆ A) :
    sInf S ∈ A := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [sInf_empty]
    exact h1
  · exact hA.closure_subset_iff.2 hS (sInf_mem_closure hne)

theorem cont_rho {p : I → X} (hp : Continuous p) {A : Set I} (hA : Good p A) :
    Continuous fun t => p (rho A t) := by
  refine continuous_iff_continuousAt.2 fun t =>
    continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
  · have h1 := (rho_mono A).tendsto_nhdsLT t
    have hLA : sSup (rho A '' Iio t) ∈ A := sSup_mem_of_subset hA.1 hA.2.1 (by
      rintro _ ⟨s, _, rfl⟩
      exact rho_mem hA.1 hA.2.1 s)
    have hLle : sSup (rho A '' Iio t) ≤ rho A t := sSup_le (by
      rintro _ ⟨s, hs, rfl⟩
      exact rho_mono A (le_of_lt hs))
    have heq : p (sSup (rho A '' Iio t)) = p (rho A t) :=
      gap_eq hA hLA (rho_mem hA.1 hA.2.1 t) hLle (by
        intro c hc hcI
        have hct : c < t := hcI.2.trans_le (rho_le A t)
        have hle : c ≤ sSup (rho A '' Iio t) := le_sSup ⟨c, hct, rho_self hc⟩
        exact not_le.2 hcI.1 hle)
    have key := (hp.tendsto _).comp h1
    rw [heq] at key
    exact key
  · have h1 := (rho_mono A).tendsto_nhdsGT t
    have hRA : sInf (rho A '' Ioi t) ∈ A := sInf_mem_of_subset hA.1 hA.2.2.1 (by
      rintro _ ⟨s, _, rfl⟩
      exact rho_mem hA.1 hA.2.1 s)
    have hleR : rho A t ≤ sInf (rho A '' Ioi t) := le_sInf (by
      rintro _ ⟨s, hs, rfl⟩
      exact rho_mono A (le_of_lt hs))
    have heq : p (rho A t) = p (sInf (rho A '' Ioi t)) :=
      gap_eq hA (rho_mem hA.1 hA.2.1 t) hRA hleR (by
        intro c hc hcI
        rcases le_or_gt c t with hct | hct
        · exact not_le.2 hcI.1 (le_rho hc hct)
        · exact not_le.2 hcI.2 (sInf_le ⟨c, hct, rho_self hc⟩))
    have key := (hp.tendsto _).comp h1
    rw [← heq] at key
    exact key

theorem rho_convex {p : I → X} {A : Set I} (hA : Minimal (Good p) A) {s t : I} (hst : s ≤ t)
    (h : p (rho A s) = p (rho A t)) {u : I} (hsu : s ≤ u) (hut : u ≤ t) :
    p (rho A u) = p (rho A s) := by
  have hG := hA.prop
  have m1 := rho_mono A hsu
  have m2 := rho_mono A hut
  rcases (rho_mono A hst).lt_or_eq with hlt | heq
  · have hgap := minimal_gap hA (rho_mem hG.1 hG.2.1 s) (rho_mem hG.1 hG.2.1 t) hlt h
    have hu := hgap _ (rho_mem hG.1 hG.2.1 u)
    rcases m1.lt_or_eq with h1 | h1
    · rcases m2.lt_or_eq with h2 | h2
      · exact absurd ⟨h1, h2⟩ hu
      · rw [h2, h]
    · rw [h1]
  · have hh : rho A u = rho A s := le_antisymm (m2.trans_eq heq.symm) m1
    rw [hh]

theorem L1 {x y : X} (p : Path x y) : ∃ q : I → X, Continuous q ∧ q 0 = x ∧ q 1 = y ∧
    range q ⊆ range p ∧ ∀ s t : I, s ≤ t → q s = q t → ∀ u, s ≤ u → u ≤ t → q u = q s := by
  obtain ⟨A, hA⟩ := exists_minimal (p := (p : I → X)) p.continuous
  have hG := hA.prop
  refine ⟨fun t => p (rho A t), cont_rho p.continuous hG, ?_, ?_, ?_, ?_⟩
  · simp only [rho_self hG.2.1, Path.source]
  · simp only [rho_self hG.2.2.1, Path.target]
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  · intro s t hst h u hsu hut
    exact rho_convex hA hst h hsu hut

end L1

section L2

variable {X : Type*} [MetricSpace X]

/-- How far `q` gets from `q a` on the time window `[a, t]`, truncated at one. -/
noncomputable def theta (q : I → X) (a t : I) : ℝ :=
  sSup ((fun s : I => min 1 (dist (q a) (q (max a (min s t))))) '' univ)

theorem theta_cont {q : I → X} (hq : Continuous q) (a : I) : Continuous (theta q a) := by
  unfold theta
  exact isCompact_univ.continuous_sSup
    (f := fun t s : I => min 1 (dist (q a) (q (max a (min s t))))) (by fun_prop)

theorem theta_bdd (q : I → X) (a t : I) :
    BddAbove ((fun s : I => min 1 (dist (q a) (q (max a (min s t))))) '' univ) :=
  ⟨1, by
    rintro _ ⟨s, _, rfl⟩
    exact min_le_left _ _⟩

theorem theta_le_one (q : I → X) (a t : I) : theta q a t ≤ 1 :=
  csSup_le (image_nonempty.2 univ_nonempty) (by
    rintro _ ⟨s, _, rfl⟩
    exact min_le_left _ _)

theorem theta_ge (q : I → X) (a t s : I) :
    min 1 (dist (q a) (q (max a (min s t)))) ≤ theta q a t :=
  le_csSup (theta_bdd q a t) ⟨s, mem_univ _, rfl⟩

theorem theta_nonneg (q : I → X) (a t : I) : 0 ≤ theta q a t :=
  (le_min zero_le_one dist_nonneg).trans (theta_ge q a t 0)

theorem theta_mono (q : I → X) (a : I) {t t' : I} (h : t ≤ t') : theta q a t ≤ theta q a t' :=
  csSup_le_csSup (theta_bdd q a t') (image_nonempty.2 univ_nonempty) (by
    rintro _ ⟨s, _, rfl⟩
    exact ⟨min s t, mem_univ _, by simp only [min_assoc, min_eq_left h]⟩)

theorem theta_fib {q : I → X}
    (hconv : ∀ s t : I, s ≤ t → q s = q t → ∀ u, s ≤ u → u ≤ t → q u = q s)
    (a : I) {t t' : I} (h : t ≤ t') (hq : q t = q t') : theta q a t = theta q a t' := by
  have hf : (fun s : I => min 1 (dist (q a) (q (max a (min s t))))) =
      (fun s : I => min 1 (dist (q a) (q (max a (min s t'))))) := by
    funext s
    have key : q (max a (min s t)) = q (max a (min s t')) := by
      rcases le_or_gt s t with hs | hs
      · rw [min_eq_left hs, min_eq_left (hs.trans h)]
      · rw [min_eq_right hs.le]
        rcases le_or_gt a t' with ha | ha
        · have e1 := hconv t t' h hq (max a t) (le_max_right _ _) (max_le ha h)
          have e2 := hconv t t' h hq (max a (min s t')) (le_max_of_le_right (le_min hs.le h))
            (max_le ha (min_le_right _ _))
          rw [e1, e2]
        · rw [max_eq_left (h.trans ha.le), max_eq_left ((min_le_right _ _).trans ha.le)]
    rw [key]
  unfold theta
  rw [hf]

theorem theta_zero (q : I → X) {a t : I} (h : t < a) : theta q a t = 0 := by
  have hf : (fun s : I => min 1 (dist (q a) (q (max a (min s t))))) = fun _ => 0 := by
    funext s
    rw [max_eq_left ((min_le_right s t).trans h.le), dist_self, min_eq_right zero_le_one]
  unfold theta
  rw [hf, univ_nonempty.image_const, csSup_singleton]

theorem theta_pos (q : I → X) {a t : I} (ha : a ≤ t) (hne : q a ≠ q t) : 0 < theta q a t := by
  have key := theta_ge q a t t
  rw [min_self, max_eq_right ha] at key
  exact lt_of_lt_of_le (lt_min one_pos (dist_pos.2 hne)) key

/-- A continuous monotone function whose fibres are those of `q`. -/
noncomputable def Hs (q : I → X) (u : ℕ → I) (t : I) : ℝ := ∑' n, (1 / 2 : ℝ) ^ n * theta q (u n) t

theorem geom_summ : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem term_nonneg (q : I → X) (u : ℕ → I) (t : I) (n : ℕ) :
    0 ≤ (1 / 2 : ℝ) ^ n * theta q (u n) t :=
  mul_nonneg (by positivity) (theta_nonneg q _ t)

theorem term_le (q : I → X) (u : ℕ → I) (t : I) (n : ℕ) :
    (1 / 2 : ℝ) ^ n * theta q (u n) t ≤ (1 / 2 : ℝ) ^ n :=
  mul_le_of_le_one_right (by positivity) (theta_le_one q _ t)

theorem summ (q : I → X) (u : ℕ → I) (t : I) :
    Summable fun n => (1 / 2 : ℝ) ^ n * theta q (u n) t :=
  Summable.of_nonneg_of_le (term_nonneg q u t) (term_le q u t) geom_summ

theorem Hs_cont {q : I → X} (hq : Continuous q) (u : ℕ → I) : Continuous (Hs q u) := by
  unfold Hs
  refine continuous_tsum (fun n => continuous_const.mul (theta_cont hq _)) geom_summ ?_
  intro n t
  rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg q u t n)]
  exact term_le q u t n

theorem Hs_fib {q : I → X}
    (hconv : ∀ s t : I, s ≤ t → q s = q t → ∀ u, s ≤ u → u ≤ t → q u = q s)
    (u : ℕ → I) {t t' : I} (h : t ≤ t') (hq : q t = q t') : Hs q u t = Hs q u t' := by
  unfold Hs
  congr 1
  funext n
  rw [theta_fib hconv _ h hq]

theorem Hs_strict {q : I → X} (hq : Continuous q) {u : ℕ → I} (hu : DenseRange u) {t t' : I}
    (h : t < t') (hne : q t ≠ q t') : Hs q u t < Hs q u t' := by
  have hO : {z : I | q z ≠ q t'} ∈ 𝓝 t := (isOpen_ne_fun hq continuous_const).mem_nhds hne
  obtain ⟨l, ⟨htl, hlt'⟩, hl⟩ := exists_Ico_subset_of_mem_nhds' hO h
  obtain ⟨n, hn⟩ := hu.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 htl)
  have h0 : theta q (u n) t = 0 := theta_zero q hn.1
  have h1 : 0 < theta q (u n) t' := theta_pos q (hn.2.le.trans hlt') (hl ⟨hn.1.le, hn.2⟩)
  unfold Hs
  refine Summable.tsum_lt_tsum (i := n)
    (fun m => mul_le_mul_of_nonneg_left (theta_mono q _ h.le) (by positivity)) ?_
    (summ q u t) (summ q u t')
  rw [h0, mul_zero]
  exact mul_pos (by positivity) h1

theorem Hs_level {q : I → X} (hq : Continuous q)
    (hconv : ∀ s t : I, s ≤ t → q s = q t → ∀ u, s ≤ u → u ≤ t → q u = q s)
    {u : ℕ → I} (hu : DenseRange u) (s t : I) : Hs q u s = Hs q u t ↔ q s = q t := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne (fun e : s = t => hne (congrArg q e)) with hlt | hlt
    · exact (Hs_strict hq hu hlt hne).ne h
    · exact (Hs_strict hq hu hlt (Ne.symm hne)).ne h.symm
  · intro h
    rcases le_total s t with hst | hts
    · exact Hs_fib hconv u hst h
    · exact (Hs_fib hconv u hts h.symm).symm

end L2

section L3

theorem L3 {X : Type*} [TopologicalSpace X] [T2Space X] {q : I → X} (hq : Continuous q)
    {H : I → ℝ} (hH : Continuous H) (hlev : ∀ s t, H s = H t ↔ q s = q t) (h01 : H 0 < H 1) :
    ∃ γ : I → X, Continuous γ ∧ Injective γ ∧ γ 0 = q 0 ∧ γ 1 = q 1 ∧ range γ ⊆ range q := by
  let Hr : I → range H := rangeFactorization H
  have hHr : Continuous Hr := hH.subtype_mk _
  have hQ : Topology.IsQuotientMap Hr :=
    Topology.IsQuotientMap.of_surjective_continuous rangeFactorization_surjective hHr
  let c : range H → I := fun v => v.2.choose
  have hc : ∀ v, H (c v) = v := fun v => v.2.choose_spec
  let F : range H → X := fun v => q (c v)
  have hF : Continuous F := by
    rw [hQ.continuous_iff]
    have hFq : F ∘ Hr = q := funext fun t => (hlev _ _).1 (by rw [hc]; rfl)
    rw [hFq]
    exact hq
  have hd : 0 ≤ H 1 - H 0 := (sub_pos.2 h01).le
  have hmem : ∀ z : I, H 0 + (z : ℝ) * (H 1 - H 0) ∈ range H := fun z =>
    intermediate_value_univ 0 1 hH
      ⟨le_add_of_nonneg_right (mul_nonneg z.2.1 hd), by
        have := mul_le_of_le_one_left hd z.2.2
        linarith⟩
  let g : I → range H := fun z => ⟨H 0 + (z : ℝ) * (H 1 - H 0), hmem z⟩
  have hg : Continuous g :=
    (continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _
  refine ⟨F ∘ g, hF.comp hg, ?_, ?_, ?_, ?_⟩
  · intro z w hzw
    have h1 : H (c (g z)) = H (c (g w)) := (hlev _ _).2 hzw
    rw [hc, hc] at h1
    have h2 : (z : ℝ) * (H 1 - H 0) = (w : ℝ) * (H 1 - H 0) := by
      have h3 : H 0 + (z : ℝ) * (H 1 - H 0) = H 0 + (w : ℝ) * (H 1 - H 0) := h1
      linarith
    exact Subtype.ext (mul_right_cancel₀ (sub_pos.2 h01).ne' h2)
  · show q (c (g 0)) = q 0
    exact (hlev _ _).1 (by rw [hc]; simp [g])
  · show q (c (g 1)) = q 1
    exact (hlev _ _).1 (by rw [hc]; simp [g])
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, rfl⟩

end L3

end OMA.ABurdzyArc

theorem OMA.solution : OMA.R_burdzy_brownian_trace_arcs_finite_intersection_R1.H3 := by
  intro x y hxy p
  obtain ⟨q, hq, hq0, hq1, hqr, hconv⟩ := OMA.ABurdzyArc.L1 p
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq I
  have hlev := OMA.ABurdzyArc.Hs_level hq hconv hu
  have h01 : OMA.ABurdzyArc.Hs q u 0 < OMA.ABurdzyArc.Hs q u 1 :=
    OMA.ABurdzyArc.Hs_strict hq hu (show (0 : I) < 1 from bot_lt_top)
      (by rw [hq0, hq1]; exact hxy)
  obtain ⟨γ, hγ, hinj, hγ0, hγ1, hγr⟩ :=
    OMA.ABurdzyArc.L3 hq (OMA.ABurdzyArc.Hs_cont hq u) hlev h01
  exact ⟨⟨⟨γ, hγ⟩, hγ0.trans hq0, hγ1.trans hq1⟩, hinj, hγr.trans hqr⟩
