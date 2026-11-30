import OMAReductions.R_arxiv_2609_28509_R1
import Mathlib
-- Step arxiv-2609.28509.R1.H2: hypothesis H2 of reduction arxiv-2609.28509.R1
-- Credit: @ehsanmok
-- Rogers-Selberg route at z = q^k: both (q;q)_inf G(q^k) and an explicit alternating series E_k
-- satisfy D k = D (k+1) + q^(k+1) D (k+2) (E via a telescoping certificate) and tend to (q;q)_inf,
-- so they agree; E_1 regroups into the theta series. summable_majorant is copied from the reduction file.

namespace OMA.ARogersRamanujan

open OMA.S_arxiv_2609_28509
open Filter Topology

/-- exponent m(5m-1)/2 -/
def e : ℕ → ℕ
  | 0 => 0
  | m + 1 => e m + 5 * m + 2

def R (q : ℝ) (k m : ℕ) : ℝ := ∏ j ∈ Finset.range k, (1 - q ^ (m + j + 1))

def tE (q : ℝ) (k m : ℕ) : ℝ :=
  (-1) ^ m * q ^ (2 * k * m + e m) * (1 - q ^ (3 * k + 6 * m + 3)) * R q k m

def sE (q : ℝ) (k M : ℕ) : ℝ :=
  (-1) ^ M * q ^ (2 * k * M + e M) * ((1 - q ^ M) * R q k M) *
    (q ^ (6 * M + 4 + 3 * k) - q ^ (5 * M + 3 + 2 * k) - q ^ (3 * M + 1 + k) - q ^ M - 1)

noncomputable def G (q : ℝ) (k : ℕ) : ℝ := ∑' m : ℕ, q ^ (m ^ 2 + k * m) / R q m 0

noncomputable def E (q : ℝ) (k : ℕ) : ℝ := ∑' m : ℕ, tE q k m

noncomputable def J (q : ℝ) : ℝ := ∏' n : ℕ, (1 - q ^ (n + 1))

lemma e_spec (m : ℕ) : 2 * e m + m = 5 * m ^ 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [e]
    nlinarith [ih]

lemma le_e (m : ℕ) : m ^ 2 ≤ e m := by
  have := e_spec m
  nlinarith

lemma le_e' (m : ℕ) : m ≤ e m := by
  have := le_e m
  nlinarith

lemma toNat_one (n : ℕ) : ((n : ℤ) * (5 * (n : ℤ) - 1) / 2).toNat = e n := by
  have h0 := e_spec n
  have h : (n : ℤ) * (5 * (n : ℤ) - 1) = 2 * (e n : ℤ) := by
    have : ((2 * e n + n : ℕ) : ℤ) = ((5 * n ^ 2 : ℕ) : ℤ) := by rw [h0]
    push_cast at this
    linarith
  rw [h, Int.mul_ediv_cancel_left _ two_ne_zero]
  simp

lemma toNat_two (n : ℕ) :
    ((-((n : ℤ) + 1)) * (5 * (-((n : ℤ) + 1)) - 1) / 2).toNat = e n + 6 * n + 3 := by
  have h0 := e_spec n
  have h : (-((n : ℤ) + 1)) * (5 * (-((n : ℤ) + 1)) - 1) = 2 * ((e n + 6 * n + 3 : ℕ) : ℤ) := by
    have : ((2 * e n + n : ℕ) : ℤ) = ((5 * n ^ 2 : ℕ) : ℤ) := by rw [h0]
    push_cast at this ⊢
    linarith
  rw [h, Int.mul_ediv_cancel_left _ two_ne_zero]
  omega

lemma R_zero (q : ℝ) (m : ℕ) : R q 0 m = 1 := by simp [R]

lemma summable_sign {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (s g : ℕ → ℕ) (hg : ∀ m, m ≤ g m) :
    Summable (fun m : ℕ => (-1 : ℝ) ^ (s m) * x ^ (g m)) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hx0.le hx1) ?_
  intro m
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    Real.norm_of_nonneg hx0.le]
  exact pow_le_pow_of_le_one hx0.le hx1.le (hg m)

lemma theta_one_real {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun n : ℤ => (-1 : ℝ) ^ n.natAbs * x ^ (n * (5 * n - 1) / 2).toNat) (E x 0) := by
  have ha := summable_sign hx0 hx1 (fun m => m) e le_e'
  have hb := summable_sign hx0 hx1 (fun m => m + 1) (fun m => e m + 6 * m + 3)
    (fun m => by have := le_e' m; omega)
  have h1 : HasSum (fun n : ℕ => (-1 : ℝ) ^ (n : ℤ).natAbs *
      x ^ ((n : ℤ) * (5 * (n : ℤ) - 1) / 2).toNat) (∑' m, (-1 : ℝ) ^ m * x ^ (e m)) := by
    convert ha.hasSum using 1
    funext n
    rw [toNat_one]
    simp
  have h2 : HasSum (fun n : ℕ => (-1 : ℝ) ^ (-((n : ℤ) + 1)).natAbs *
      x ^ ((-((n : ℤ) + 1)) * (5 * (-((n : ℤ) + 1)) - 1) / 2).toNat)
      (∑' m, (-1 : ℝ) ^ (m + 1) * x ^ (e m + 6 * m + 3)) := by
    convert hb.hasSum using 1
    funext n
    rw [toNat_two, show (-((n : ℤ) + 1)).natAbs = n + 1 by omega]
  have h := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ =>
    (-1 : ℝ) ^ n.natAbs * x ^ (n * (5 * n - 1) / 2).toNat) h1 h2
  convert h using 1
  unfold E
  rw [← ha.tsum_add hb]
  apply tsum_congr
  intro m
  simp only [tE, R_zero]
  ring

lemma cast_G (x : ℝ) (k : ℕ) : rogersRamanujan (x : ℂ) k = ((G x k : ℝ) : ℂ) := by
  unfold rogersRamanujan G
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro m
  simp [qPochhammer, R]

lemma multipliable_J {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Multipliable (fun n : ℕ => 1 - x ^ (n + 1)) := by
  have hs : Summable (fun n : ℕ => ‖-x ^ (n + 1)‖) := by
    have h := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hx0.le hx1)
    simpa [Real.norm_of_nonneg hx0.le] using h
  simpa [sub_eq_add_neg] using multipliable_one_add_of_summable hs

lemma cast_J {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∏' n : ℕ, (1 - (x : ℂ) ^ (n + 1)) = ((J x : ℝ) : ℂ) := by
  have h := (multipliable_J hx0 hx1).hasProd.map Complex.ofRealHom Complex.continuous_ofReal
  unfold J
  change _ = Complex.ofRealHom _
  rw [← h.tprod_eq]
  apply tprod_congr
  intro n
  simp

lemma R_succ_left (q : ℝ) (k m : ℕ) : R q (k + 1) m = R q k m * (1 - q ^ (m + k + 1)) := by
  simp [R, Finset.prod_range_succ]

lemma R_succ_right (q : ℝ) (k m : ℕ) :
    (1 - q ^ (m + 1)) * R q k (m + 1) = R q k m * (1 - q ^ (m + k + 1)) := by
  rw [← R_succ_left]
  unfold R
  rw [Finset.prod_range_succ']
  simp only [add_zero]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  ring_nf

lemma cert (q : ℝ) (k m : ℕ) :
    tE q k m - tE q (k + 1) m - q ^ (k + 1) * tE q (k + 2) m = sE q k (m + 1) - sE q k m := by
  have h1 := R_succ_left q k m
  have h2 : R q (k + 2) m = R q k m * (1 - q ^ (m + k + 1)) * (1 - q ^ (m + k + 2)) := by
    rw [show k + 2 = (k + 1) + 1 from rfl, R_succ_left, R_succ_left]
    ring_nf
  have h3 := R_succ_right q k m
  unfold tE sE
  rw [h1, h2, h3]
  simp only [e]
  ring

section bounds

variable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
include hq0 hq1

lemma R_pos (k m : ℕ) : 0 < R q k m :=
  Finset.prod_pos (fun j _ => sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega)))

lemma R_le_one (k m : ℕ) : R q k m ≤ 1 :=
  Finset.prod_le_one (fun j _ => (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))).le)
    (fun j _ => sub_le_self _ (pow_nonneg hq0.le _))

lemma R_ge (m : ℕ) : (1 - q) ^ m ≤ R q m 0 := by
  have hc : (1 - q) ^ m = ∏ _j ∈ Finset.range m, (1 - q) := by simp
  rw [hc]
  unfold R
  apply Finset.prod_le_prod
  · intro i _
    linarith
  · intro j _
    have : q ^ (0 + j + 1) ≤ q := pow_le_of_le_one hq0.le hq1.le (by omega)
    linarith

end bounds

/-- The majorant `ρ^(n²) / (1 - ρ)^n` is summable for `0 < ρ < 1`
(copied from summable_majorant in the reduction file). -/
lemma summable_majorant {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    Summable (fun n : ℕ => ρ ^ (n ^ 2) / (1 - ρ) ^ n) := by
  have hc : 0 < 1 - ρ := by linarith
  have hlim : Tendsto (fun n : ℕ => ρ ^ n / (1 - ρ)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).div_const (1 - ρ)
  have hev : ∀ᶠ n : ℕ in atTop, ρ ^ n / (1 - ρ) < 1 / 2 :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
  filter_upwards [hev] with n hn
  have hpos : 0 ≤ ρ ^ n / (1 - ρ) := by positivity
  have hrw : ρ ^ (n ^ 2) / (1 - ρ) ^ n = (ρ ^ n / (1 - ρ)) ^ n := by
    rw [div_pow, ← pow_mul, pow_two]
  rw [Real.norm_eq_abs, hrw, abs_of_nonneg (pow_nonneg hpos n)]
  exact pow_le_pow_left₀ hpos hn.le n

lemma summable_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : Summable (fun m : ℕ => q ^ (m ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun m => pow_nonneg hq0.le _) (fun m => ?_)
    (summable_geometric_of_lt_one hq0.le hq1)
  exact pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_self_pow (by norm_num) m)

section core

variable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
include hq0 hq1

lemma norm_g_le (k m : ℕ) : ‖q ^ (m ^ 2 + k * m) / R q m 0‖ ≤ q ^ (m ^ 2) / (1 - q) ^ m := by
  have hR := R_pos hq0 hq1 m 0
  rw [Real.norm_of_nonneg (by positivity)]
  have hc : 0 < 1 - q := by linarith
  exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_add_right _ _))
    (by positivity) (R_ge hq0 hq1 m)

lemma norm_tE_le' (k m : ℕ) : ‖tE q k m‖ ≤ q ^ (2 * k * m + e m) := by
  unfold tE
  have hR := R_pos hq0 hq1 k m
  have hR1 := R_le_one hq0 hq1 k m
  have hp : q ^ (3 * k + 6 * m + 3) ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hp0 : 0 ≤ q ^ (3 * k + 6 * m + 3) := pow_nonneg hq0.le _
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (pow_nonneg hq0.le _), Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg hR.le]
  have hq2 : 0 ≤ q ^ (2 * k * m + e m) := pow_nonneg hq0.le _
  calc q ^ (2 * k * m + e m) * (1 - q ^ (3 * k + 6 * m + 3)) * R q k m
      ≤ q ^ (2 * k * m + e m) * (1 - q ^ (3 * k + 6 * m + 3)) :=
        mul_le_of_le_one_right (mul_nonneg hq2 (by linarith)) hR1
    _ ≤ q ^ (2 * k * m + e m) := mul_le_of_le_one_right hq2 (by linarith)

lemma norm_tE_le (k m : ℕ) : ‖tE q k m‖ ≤ q ^ (m ^ 2) :=
  (norm_tE_le' hq0 hq1 k m).trans
    (pow_le_pow_of_le_one hq0.le hq1.le (by have := le_e m; omega))

lemma summable_g (k : ℕ) : Summable (fun m : ℕ => q ^ (m ^ 2 + k * m) / R q m 0) :=
  Summable.of_norm_bounded (summable_majorant hq0 hq1) (norm_g_le hq0 hq1 k)

lemma summable_tE (k : ℕ) : Summable (fun m : ℕ => tE q k m) :=
  Summable.of_norm_bounded (summable_sq hq0 hq1) (norm_tE_le hq0 hq1 k)

end core

lemma tsum_telescope {f s : ℕ → ℝ} (hf : Summable f) (h : ∀ m, f m = s (m + 1) - s m)
    (h0 : s 0 = 0) (hs : Tendsto s atTop (𝓝 0)) : ∑' m, f m = 0 := by
  apply HasSum.tsum_eq
  rw [hf.hasSum_iff_tendsto_nat]
  have : (fun n => ∑ i ∈ Finset.range n, f i) = s := by
    funext n
    rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_range_sub, h0, sub_zero]
  rw [this]
  exact hs

section rec

variable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
include hq0 hq1

lemma sE_tendsto (k : ℕ) : Tendsto (sE q k) atTop (𝓝 0) := by
  have hb : ∀ M, ‖sE q k M‖ ≤ q ^ (M ^ 2) * 5 := by
    intro M
    unfold sE
    have hR := R_pos hq0 hq1 k M
    have hR1 := R_le_one hq0 hq1 k M
    have a0 : 0 ≤ q ^ M := pow_nonneg hq0.le _
    have a1 : q ^ M ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have b0 : 0 ≤ q ^ (6 * M + 4 + 3 * k) := pow_nonneg hq0.le _
    have b1 : q ^ (6 * M + 4 + 3 * k) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have c0 : 0 ≤ q ^ (5 * M + 3 + 2 * k) := pow_nonneg hq0.le _
    have c1 : q ^ (5 * M + 3 + 2 * k) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have d0 : 0 ≤ q ^ (3 * M + 1 + k) := pow_nonneg hq0.le _
    have d1 : q ^ (3 * M + 1 + k) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have x1 : ‖(-1 : ℝ) ^ M * q ^ (2 * k * M + e M)‖ ≤ q ^ (M ^ 2) := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (pow_nonneg hq0.le _)]
      exact pow_le_pow_of_le_one hq0.le hq1.le (by have := le_e M; omega)
    have x2 : ‖(1 - q ^ M) * R q k M‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) hR.le)]
      nlinarith
    have x3 : ‖q ^ (6 * M + 4 + 3 * k) - q ^ (5 * M + 3 + 2 * k) - q ^ (3 * M + 1 + k) -
        q ^ M - 1‖ ≤ 5 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    rw [norm_mul, norm_mul]
    calc ‖(-1 : ℝ) ^ M * q ^ (2 * k * M + e M)‖ * ‖(1 - q ^ M) * R q k M‖ *
        ‖q ^ (6 * M + 4 + 3 * k) - q ^ (5 * M + 3 + 2 * k) - q ^ (3 * M + 1 + k) - q ^ M - 1‖
        ≤ q ^ (M ^ 2) * 1 * 5 :=
          mul_le_mul (mul_le_mul x1 x2 (norm_nonneg _) (pow_nonneg hq0.le _)) x3
            (norm_nonneg _) (by positivity)
      _ = q ^ (M ^ 2) * 5 := by ring
  refine squeeze_zero_norm hb ?_
  simpa using (summable_sq hq0 hq1).tendsto_atTop_zero.mul_const 5

lemma E_rec (k : ℕ) : E q k = E q (k + 1) + q ^ (k + 1) * E q (k + 2) := by
  have s1 := summable_tE hq0 hq1 k
  have s2 := summable_tE hq0 hq1 (k + 1)
  have s3 := (summable_tE hq0 hq1 (k + 2)).mul_left (q ^ (k + 1))
  have h := tsum_telescope ((s1.sub s2).sub s3) (cert q k) (by simp [sE])
    (sE_tendsto hq0 hq1 k)
  rw [(s1.sub s2).tsum_sub s3, s1.tsum_sub s2, tsum_mul_left] at h
  unfold E
  linarith

/-- the negated telescoping certificate for `G` -/
noncomputable def sG (q : ℝ) (k m : ℕ) : ℝ := -(q ^ (m ^ 2 + k * m) * (1 - q ^ m) / R q m 0)

omit hq0 hq1 in
lemma certG_aux (q : ℝ) (m : ℕ) : R q (m + 1) 0 = R q m 0 * (1 - q ^ (m + 1)) := by
  rw [R_succ_left]
  simp

lemma certG (k m : ℕ) :
    q ^ (m ^ 2 + k * m) / R q m 0 - q ^ (m ^ 2 + (k + 1) * m) / R q m 0 -
      q ^ (k + 1) * (q ^ (m ^ 2 + (k + 2) * m) / R q m 0) = sG q k (m + 1) - sG q k m := by
  have hR := (R_pos hq0 hq1 m 0).ne'
  have h1 : 1 - q ^ (m + 1) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))).ne'
  unfold sG
  rw [certG_aux]
  field_simp
  ring

lemma sG_tendsto (k : ℕ) : Tendsto (sG q k) atTop (𝓝 0) := by
  have hb : ∀ M, ‖sG q k M‖ ≤ q ^ (M ^ 2) / (1 - q) ^ M := by
    intro M
    unfold sG
    have hR := R_pos hq0 hq1 M 0
    have a0 : 0 ≤ q ^ M := pow_nonneg hq0.le _
    have a1 : q ^ M ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hc : 0 < 1 - q := by linarith
    rw [norm_neg, Real.norm_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg hq0.le _)
      (by linarith)) hR.le)]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (R_ge hq0 hq1 M)
    calc q ^ (M ^ 2 + k * M) * (1 - q ^ M) ≤ q ^ (M ^ 2 + k * M) :=
          mul_le_of_le_one_right (pow_nonneg hq0.le _) (by linarith)
      _ ≤ q ^ (M ^ 2) := pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_add_right _ _)
  exact squeeze_zero_norm hb (summable_majorant hq0 hq1).tendsto_atTop_zero

lemma G_rec (k : ℕ) : G q k = G q (k + 1) + q ^ (k + 1) * G q (k + 2) := by
  have s1 := summable_g hq0 hq1 k
  have s2 := summable_g hq0 hq1 (k + 1)
  have s3 := (summable_g hq0 hq1 (k + 2)).mul_left (q ^ (k + 1))
  have h := tsum_telescope ((s1.sub s2).sub s3) (certG hq0 hq1 k) (by simp [sG])
    (sG_tendsto hq0 hq1 k)
  rw [(s1.sub s2).tsum_sub s3, s1.tsum_sub s2, tsum_mul_left] at h
  unfold G
  linarith

end rec

lemma unique {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (d : ℕ → ℝ)
    (hrec : ∀ k, d k = d (k + 1) + q ^ (k + 1) * d (k + 2))
    (hlim : Tendsto d atTop (𝓝 0)) : ∀ k, d k = 0 := by
  have habs : Tendsto (fun k => |d k|) atTop (𝓝 0) := by simpa using hlim.abs
  obtain ⟨K1, hK1⟩ := eventually_atTop.mp (habs.eventually (ge_mem_nhds one_pos))
  have hpow : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  obtain ⟨K2, hK2⟩ := eventually_atTop.mp
    (hpow.eventually (ge_mem_nhds (show (0 : ℝ) < (1 - q) / 2 by linarith)))
  obtain ⟨K, hK1le, hK2le⟩ : ∃ K, K1 ≤ K ∧ K2 ≤ K := ⟨K1 + K2, by omega, by omega⟩
  have tele : ∀ k n, d k = d (k + n) + ∑ i ∈ Finset.range n, q ^ (k + i + 1) * d (k + i + 2) := by
    intro k n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, Finset.sum_range_succ, hrec (k + n), show k + (n + 1) = k + n + 1 from rfl]
      ring
  have geo : ∀ k n, ∑ i ∈ Finset.range n, q ^ (k + i + 1) ≤ q ^ (k + 1) / (1 - q) := by
    intro k n
    have h1 : ∑ i ∈ Finset.range n, q ^ (k + i + 1) =
        q ^ (k + 1) * ∑ i ∈ Finset.range n, q ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1, le_div_iff₀ (by linarith), mul_assoc, mul_comm (∑ i ∈ Finset.range n, q ^ i),
      mul_neg_geom_sum]
    exact mul_le_of_le_one_right (pow_nonneg hq0 _) (sub_le_self _ (pow_nonneg hq0 _))
  have step : ∀ N : ℕ, ∀ k, K ≤ k → |d k| ≤ (1 / 2 : ℝ) ^ N := by
    intro N
    induction N with
    | zero =>
      intro k hk
      simpa using hK1 k (by omega)
    | succ N ih =>
      intro k hk
      have hb : ∀ n, |d k| ≤ |d (k + n)| + (1 / 2 : ℝ) ^ (N + 1) := by
        intro n
        rw [tele k n]
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        have h1 : q ^ (k + 1) ≤ (1 - q) / 2 := hK2 (k + 1) (by omega)
        have h2 : q ^ (k + 1) / (1 - q) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        calc |∑ i ∈ Finset.range n, q ^ (k + i + 1) * d (k + i + 2)|
            ≤ ∑ i ∈ Finset.range n, |q ^ (k + i + 1) * d (k + i + 2)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range n, q ^ (k + i + 1) * (1 / 2 : ℝ) ^ N := by
              apply Finset.sum_le_sum
              intro i _
              rw [abs_mul, abs_of_nonneg (pow_nonneg hq0 _)]
              exact mul_le_mul_of_nonneg_left (ih _ (by omega)) (pow_nonneg hq0 _)
          _ = (∑ i ∈ Finset.range n, q ^ (k + i + 1)) * (1 / 2 : ℝ) ^ N := by
              rw [Finset.sum_mul]
          _ ≤ (q ^ (k + 1) / (1 - q)) * (1 / 2 : ℝ) ^ N :=
              mul_le_mul_of_nonneg_right (geo k n) (by positivity)
          _ ≤ (1 / 2) * (1 / 2 : ℝ) ^ N := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (1 / 2 : ℝ) ^ (N + 1) := by ring
      have ht0 : Tendsto (fun n => |d (k + n)|) atTop (𝓝 0) := by
        have := (tendsto_add_atTop_iff_nat k).mpr habs
        exact this.congr (fun n => by rw [add_comm])
      have ht := ht0.add_const ((1 / 2 : ℝ) ^ (N + 1))
      rw [zero_add] at ht
      exact ge_of_tendsto' ht hb
  have hz : ∀ k, K ≤ k → d k = 0 := by
    intro k hk
    have : |d k| ≤ 0 := ge_of_tendsto'
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) (fun N => step N k hk)
    exact abs_nonpos_iff.mp this
  have back : ∀ n k, K ≤ k + n → d k = 0 := by
    intro n
    induction n with
    | zero => intro k hk; exact hz k (by omega)
    | succ n ih =>
      intro k hk
      rw [hrec k, ih (k + 1) (by omega), ih (k + 2) (by omega)]
      ring
  intro k
  exact back K k (by omega)

section lim

variable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
include hq0 hq1

lemma G_tendsto : Tendsto (G q) atTop (𝓝 1) := by
  have hab : ∀ m : ℕ, Tendsto (fun k : ℕ => q ^ (m ^ 2 + k * m) / R q m 0) atTop
      (𝓝 (if m = 0 then 1 else 0)) := by
    intro m
    rcases m with _ | m
    · simp [R]
    · simp only [Nat.add_one_ne_zero, if_false]
      have e1 : (fun k : ℕ => q ^ ((m + 1) ^ 2 + k * (m + 1)) / R q (m + 1) 0) =
          fun k : ℕ => (q ^ ((m + 1) ^ 2) / R q (m + 1) 0) * (q ^ (m + 1)) ^ k := by
        funext k
        rw [pow_add, mul_comm k, pow_mul]
        ring
      rw [e1]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hq0.le _)
        (pow_lt_one₀ hq0.le hq1 (by omega))).const_mul (q ^ ((m + 1) ^ 2) / R q (m + 1) 0)
  have h := tendsto_tsum_of_dominated_convergence (summable_majorant hq0 hq1) hab
    (Eventually.of_forall (fun k m => norm_g_le hq0 hq1 k m))
  rw [tsum_ite_eq] at h
  exact h

lemma E_tendsto : Tendsto (E q) atTop (𝓝 (J q)) := by
  have hab : ∀ m : ℕ, Tendsto (fun k : ℕ => tE q k m) atTop
      (𝓝 (if m = 0 then J q else 0)) := by
    intro m
    rcases m with _ | m
    · simp only [if_true]
      have hP : Tendsto (fun k : ℕ => R q k 0) atTop (𝓝 (J q)) := by
        have := (multipliable_J hq0 hq1).tendsto_prod_tprod_nat
        unfold J
        refine this.congr (fun n => ?_)
        simp [R]
      have hQ : Tendsto (fun k : ℕ => 1 - q ^ (3 * k + 3)) atTop (𝓝 1) := by
        have h3 : Tendsto (fun k : ℕ => q ^ 3 * (q ^ 3) ^ k) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hq0.le _)
            (pow_lt_one₀ hq0.le hq1 (by norm_num))).const_mul (q ^ 3)
        have h4 := h3.const_sub 1
        rw [sub_zero] at h4
        refine h4.congr (fun k => ?_)
        rw [← pow_mul, ← pow_add]
        ring_nf
      have := hQ.mul hP
      rw [one_mul] at this
      refine this.congr (fun k => ?_)
      simp [tE, e]
    · simp only [Nat.add_one_ne_zero, if_false]
      refine squeeze_zero_norm (fun k => (norm_tE_le' hq0 hq1 k (m + 1)).trans ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hq0.le (2 * (m + 1)))
          (pow_lt_one₀ hq0.le hq1 (by omega)))
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)
  have h := tendsto_tsum_of_dominated_convergence (summable_sq hq0 hq1) hab
    (Eventually.of_forall (fun k m => norm_tE_le hq0 hq1 k m))
  rw [tsum_ite_eq] at h
  exact h

theorem core (k : ℕ) : J q * G q k = E q k := by
  have hrec : ∀ k, (J q * G q k - E q k) =
      (J q * G q (k + 1) - E q (k + 1)) + q ^ (k + 1) * (J q * G q (k + 2) - E q (k + 2)) := by
    intro k
    rw [G_rec hq0 hq1 k, E_rec hq0 hq1 k]
    ring
  have hlim : Tendsto (fun k => J q * G q k - E q k) atTop (𝓝 0) := by
    have := ((G_tendsto hq0 hq1).const_mul (J q)).sub (E_tendsto hq0 hq1)
    simpa using this
  exact sub_eq_zero.mp (unique hq0.le hq1 _ hrec hlim k)

end lim


lemma two_le_e (m : ℕ) : 2 * m ≤ e m := by
  have := e_spec m
  nlinarith

lemma toNat_three (n : ℕ) : ((n : ℤ) * (5 * (n : ℤ) - 3) / 2).toNat = e n - n := by
  have h0 := e_spec n
  have h2 := two_le_e n
  have h : (n : ℤ) * (5 * (n : ℤ) - 3) = 2 * ((e n - n : ℕ) : ℤ) := by
    have : ((2 * e n + n : ℕ) : ℤ) = ((5 * n ^ 2 : ℕ) : ℤ) := by rw [h0]
    push_cast [Nat.cast_sub (show n ≤ e n by omega)] at this ⊢
    linarith
  rw [h, Int.mul_ediv_cancel_left _ two_ne_zero]
  omega

lemma toNat_four (n : ℕ) :
    ((-((n : ℤ) + 1)) * (5 * (-((n : ℤ) + 1)) - 3) / 2).toNat = e n + 7 * n + 4 := by
  have h0 := e_spec n
  have h : (-((n : ℤ) + 1)) * (5 * (-((n : ℤ) + 1)) - 3) = 2 * ((e n + 7 * n + 4 : ℕ) : ℤ) := by
    have : ((2 * e n + n : ℕ) : ℤ) = ((5 * n ^ 2 : ℕ) : ℤ) := by rw [h0]
    push_cast at this ⊢
    linarith
  rw [h, Int.mul_ediv_cancel_left _ two_ne_zero]
  omega

lemma theta_three_real {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun n : ℤ => (-1 : ℝ) ^ n.natAbs * x ^ (n * (5 * n - 3) / 2).toNat) (E x 1) := by
  set a : ℕ → ℝ := fun m => (-1 : ℝ) ^ m * x ^ (e m - m) with ha_def
  set b : ℕ → ℝ := fun m => (-1 : ℝ) ^ (m + 1) * x ^ (e m + 7 * m + 4) with hb_def
  set p : ℕ → ℝ := fun m => (-1 : ℝ) ^ m * x ^ (e m + 2 * m) with hp_def
  set r : ℕ → ℝ := fun m => (-1 : ℝ) ^ m * x ^ (e m + 3 * m + 1) with hr_def
  have ha : Summable a := summable_sign hx0 hx1 (fun m => m) (fun m => e m - m)
    (fun m => by have := two_le_e m; omega)
  have hb : Summable b := summable_sign hx0 hx1 (fun m => m + 1) (fun m => e m + 7 * m + 4)
    (fun m => by omega)
  have hp : Summable p := summable_sign hx0 hx1 (fun m => m) (fun m => e m + 2 * m)
    (fun m => by omega)
  have hr : Summable r := summable_sign hx0 hx1 (fun m => m) (fun m => e m + 3 * m + 1)
    (fun m => by omega)
  have h1 : HasSum (fun n : ℕ => (-1 : ℝ) ^ (n : ℤ).natAbs *
      x ^ ((n : ℤ) * (5 * (n : ℤ) - 3) / 2).toNat) (∑' m, a m) := by
    convert ha.hasSum using 1
    funext n
    rw [toNat_three]
    simp [ha_def]
  have h2 : HasSum (fun n : ℕ => (-1 : ℝ) ^ (-((n : ℤ) + 1)).natAbs *
      x ^ ((-((n : ℤ) + 1)) * (5 * (-((n : ℤ) + 1)) - 3) / 2).toNat) (∑' m, b m) := by
    convert hb.hasSum using 1
    funext n
    rw [toNat_four, show (-((n : ℤ) + 1)).natAbs = n + 1 by omega]
  have h := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ =>
    (-1 : ℝ) ^ n.natAbs * x ^ (n * (5 * n - 3) / 2).toNat) h1 h2
  convert h using 1
  -- shifted sums
  have hA2 : HasSum (fun m => a (m + 2)) (∑' m, a m - (a 0 + a 1)) := by
    have := (hasSum_nat_add_iff' (f := a) 2).mpr ha.hasSum
    simpa [Finset.sum_range_succ] using this
  have hR1 : HasSum (fun m => r (m + 1)) (∑' m, r m - r 0) := by
    have := (hasSum_nat_add_iff' (f := r) 1).mpr hr.hasSum
    simpa using this
  have hP1 : HasSum (fun m => p (m + 1)) (∑' m, p m - p 0) := by
    have := (hasSum_nat_add_iff' (f := p) 1).mpr hp.hasSum
    simpa using this
  have hbp : b = fun m => p (m + 1) := by
    funext m
    simp only [hb_def, hp_def, e]
    ring_nf
  have hB : ∑' m, b m = ∑' m, p m - p 0 := by
    rw [hbp]
    exact hP1.tsum_eq
  have hsum := ((hp.hasSum.sub hr.hasSum).add hR1).add hA2
  have hE : E x 1 = ∑' m, (p m - r m + r (m + 1) + a (m + 2)) := by
    unfold E
    apply tsum_congr
    intro m
    have hR : R x 1 m = 1 - x ^ (m + 1) := by simp [R]
    have hsub : e (m + 2) - (m + 2) = e m + 9 * m + 7 := by
      simp only [e]
      omega
    simp only [tE, hR, ha_def, hp_def, hr_def, hsub]
    simp only [e]
    ring
  rw [hE, hsum.tsum_eq, hB]
  have e0 : a 0 = 1 := by simp [ha_def, e]
  have e1 : a 1 = -x := by simp [ha_def, e]
  have e2 : r 0 = x := by simp [hr_def, e]
  have e3 : p 0 = 1 := by simp [hp_def, e]
  rw [e0, e1, e2, e3]
  ring

end OMA.ARogersRamanujan

open OMA.S_arxiv_2609_28509 OMA.ARogersRamanujan in
theorem OMA.solution : OMA.R_arxiv_2609_28509_R1.H2 := by
  intro x hx0 hx1
  rw [cast_J hx0 hx1, cast_G, ← Complex.ofReal_mul, core hx0 hx1 1,
    ← (theta_three_real hx0 hx1).tsum_eq, Complex.ofReal_tsum]
  push_cast
  rfl
