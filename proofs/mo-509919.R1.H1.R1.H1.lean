import OMAReductions.R_mo_509919_R1_H1_R1
import Mathlib.Tactic
-- Step mo-509919.R1.H1.R1.H1: hypothesis H1 of reduction mo-509919.R1.H1.R1
-- Credit: @ehsanmok
-- A nonempty prefix is all divisors up to its maximum D. With D at least 2 and at most three prime
-- factors, enumerate D among the subproducts of n = abc; each case dies by a residue mod the
-- smallest prime, a size bound, or parity, except D = ab, a = 2, b = 5, c = 13, n = 130.

namespace OMA.AMo509919
open OMA.S_mo_509919

/-- The native prefix is downward closed among divisors (by mem_prefix_of_dvd_le). -/
theorem mem_prefix_of_dvd_le {n k x y : ℕ} (hn : n ≠ 0) (hx : x ∣ n) (hxy : x ≤ y)
    (hy : y ∈ n.divisors.sort.take k) : x ∈ n.divisors.sort.take k := by
  let l := n.divisors.sort
  have hsort : l.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hmem : x ∈ l := (Finset.mem_sort (· ≤ ·)).mpr (Nat.mem_divisors.mpr ⟨hx,hn⟩)
  rw [← List.take_append_drop k l] at hsort hmem
  rcases List.mem_append.mp hmem with h | h
  · exact h
  · have he := (List.pairwise_append.mp hsort).2.2 y hy x h
    exact (le_antisymm hxy he) ▸ hy

/-- A nonempty prefix is the set of all divisors up to its maximum. -/
theorem cut {n k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ n.divisors.card)
    (hw : n = sumSqSmallestDivisors k n) :
    ∃ D, n ≠ 0 ∧ D ∣ n ∧ n = ∑ d ∈ n.divisors.filter (· ≤ D), d ^ 2 := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hk'
    omega
  set l := n.divisors.sort (· ≤ ·) with hl
  set w := l.take k with hwdef
  have hnd : w.Nodup := (Finset.sort_nodup _ _).sublist (List.take_sublist _ _)
  have hlen : w.length = k := by
    rw [hwdef, List.length_take, hl, Finset.length_sort]
    omega
  have hne : w.toFinset.Nonempty := by
    rcases w with _ | ⟨x, t⟩
    · simp at hlen
      omega
    · exact ⟨x, by simp⟩
  set D := w.toFinset.max' hne with hD
  have hDw : D ∈ w := List.mem_toFinset.mp (Finset.max'_mem _ _)
  have hdiv : ∀ x ∈ w, x ∣ n := fun x hx =>
    Nat.dvd_of_mem_divisors ((Finset.mem_sort _).mp (List.mem_of_mem_take hx))
  have hWeq : w.toFinset = n.divisors.filter (· ≤ D) := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_filter]
    constructor
    · intro hx
      exact ⟨Nat.mem_divisors.mpr ⟨hdiv x hx, hn⟩,
        Finset.le_max' _ x (List.mem_toFinset.mpr hx)⟩
    · rintro ⟨hx, hxD⟩
      exact mem_prefix_of_dvd_le hn (Nat.dvd_of_mem_divisors hx) hxD hDw
  refine ⟨D, hn, hdiv D hDw, ?_⟩
  rw [← hWeq, List.sum_toFinset _ hnd]
  exact hw

/-- One prime dividing every selected divisor except 1 is impossible. -/
theorem toolM {n D p : ℕ} (hn : n ≠ 0) (hD : 1 ≤ D) (hp : p.Prime) (hpn : p ∣ n)
    (hS : n = ∑ d ∈ n.divisors.filter (· ≤ D), d ^ 2)
    (hq : ∀ q, q.Prime → q ∣ n → q ≤ D → q = p) : False := by
  have h1 : 1 ∈ n.divisors.filter (· ≤ D) := by simp [hn, hD]
  rw [← Finset.add_sum_erase _ _ h1] at hS
  have hX : p ∣ ∑ d ∈ (n.divisors.filter (· ≤ D)).erase 1, d ^ 2 := by
    apply Finset.dvd_sum
    intro d hd
    obtain ⟨hd1, hd⟩ := Finset.mem_erase.mp hd
    obtain ⟨hdn, hdD⟩ := Finset.mem_filter.mp hd
    have hdn' := Nat.dvd_of_mem_divisors hdn
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn' (Nat.pos_of_ne_zero hn)
    have hm := Nat.minFac_prime hd1
    have hmd := Nat.minFac_dvd d
    have hml := Nat.minFac_le hdpos
    have he := hq _ hm (hmd.trans hdn') (hml.trans hdD)
    rw [he] at hmd
    exact hmd.trans (dvd_pow_self d two_ne_zero)
  rw [hS] at hpn
  have h1' : p ∣ 1 ^ 2 := (Nat.dvd_add_left hX).mp hpn
  simp at h1'
  exact hp.one_lt.ne' h1'

theorem filter_eq {n D : ℕ} (T : Finset ℕ) (hn : n ≠ 0)
    (h1 : ∀ d, d ∣ n → d ≤ D → d ∈ T) (h2 : ∀ d ∈ T, d ∣ n ∧ d ≤ D) :
    n.divisors.filter (· ≤ D) = T := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, -⟩, hdD⟩
    exact h1 d hd hdD
  · intro hd
    exact ⟨⟨(h2 d hd).1, hn⟩, (h2 d hd).2⟩

theorem enum3 {a b c d : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (h : d ∣ a * b * c) :
    d = 1 ∨ d = a ∨ d = b ∨ d = c ∨ d = a * b ∨ d = a * c ∨ d = b * c ∨ d = a * b * c := by
  obtain ⟨x, z, hx, hz, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hx
  rcases (Nat.dvd_prime ha).mp hu with rfl | rfl <;>
  rcases (Nat.dvd_prime hb).mp hv with rfl | rfl <;>
  rcases (Nat.dvd_prime hc).mp hz with rfl | rfl <;> simp

theorem enum2 {a b d : ℕ} (ha : a.Prime) (hb : b.Prime) (h : d ∣ a * b) :
    d = 1 ∨ d = a ∨ d = b ∨ d = a * b := by
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
  rcases (Nat.dvd_prime ha).mp hu with rfl | rfl <;>
  rcases (Nat.dvd_prime hb).mp hv with rfl | rfl <;> simp

theorem prods {a b c : ℕ} (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) (hc2 : 2 ≤ c) :
    2 * b ≤ a * b ∧ a * 2 ≤ a * b ∧ 2 * c ≤ a * c ∧ a * 2 ≤ a * c ∧ 2 * c ≤ b * c ∧
    b * 2 ≤ b * c ∧ a * b * 2 ≤ a * b * c ∧ 2 * (b * c) ≤ a * (b * c) ∧
    a * c * 2 ≤ a * c * b :=
  ⟨Nat.mul_le_mul_right b ha2, Nat.mul_le_mul_left a hb2, Nat.mul_le_mul_right c ha2,
    Nat.mul_le_mul_left a hc2, Nat.mul_le_mul_right c hb2, Nat.mul_le_mul_left b hc2,
    Nat.mul_le_mul_left (a * b) hc2, Nat.mul_le_mul_right (b * c) ha2,
    Nat.mul_le_mul_left (a * c) hb2⟩

/-- D = b with a < b ≤ c: the selected divisors are 1, a, b and the sum is too small. -/
theorem caseB {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hab : a < b)
    (hbc : b ≤ c) (hS : a * b * c = ∑ d ∈ (a * b * c).divisors.filter (· ≤ b), d ^ 2) :
    False := by
  have ha2 := ha.two_le
  have hb2 := hb.two_le
  have hc2 := hc.two_le
  have hn : a * b * c ≠ 0 := by positivity
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := prods ha2 hb2 hc2
  have hT : (a * b * c).divisors.filter (· ≤ b) = {1, a, b} := by
    apply filter_eq _ hn
    · intro d hd hdD
      rcases enum3 ha hb hc hd with h | h | h | h | h | h | h | h <;> subst d <;>
        first | (simp; done) | (simp; omega)
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with h | h | h <;> subst d
      · exact ⟨one_dvd _, by omega⟩
      · exact ⟨⟨b * c, by ring⟩, by omega⟩
      · exact ⟨⟨a * c, by ring⟩, le_rfl⟩
  rw [hT, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton] at hS
  have h1 : 2 * b * c ≤ a * b * c := Nat.mul_le_mul_right c (Nat.mul_le_mul_right b ha2)
  have h2 : b * b ≤ b * c := Nat.mul_le_mul_left b hbc
  have h3 : (a + 1) * (a + 1) ≤ b * b := Nat.mul_le_mul hab hab
  nlinarith

/-- D = c with a < b < c < ab: four selected divisors, a parity clash. -/
theorem caseC {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hab : a < b)
    (hbc : b < c) (hcab : c < a * b)
    (hS : a * b * c = ∑ d ∈ (a * b * c).divisors.filter (· ≤ c), d ^ 2) : False := by
  have ha2 := ha.two_le
  have hb2 := hb.two_le
  have hc2 := hc.two_le
  have hn : a * b * c ≠ 0 := by positivity
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := prods ha2 hb2 hc2
  have hT : (a * b * c).divisors.filter (· ≤ c) = {1, a, b, c} := by
    apply filter_eq _ hn
    · intro d hd hdD
      rcases enum3 ha hb hc hd with h | h | h | h | h | h | h | h <;> subst d <;>
        first | (simp; done) | (simp; omega)
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with h | h | h | h <;> subst d
      · exact ⟨one_dvd _, by omega⟩
      · exact ⟨⟨b * c, by ring⟩, by omega⟩
      · exact ⟨⟨a * c, by ring⟩, by omega⟩
      · exact ⟨⟨a * b, by ring⟩, le_rfl⟩
  rw [hT, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_singleton] at hS
  have hbo : b % 2 = 1 := hb.eq_two_or_odd.resolve_left (by omega)
  have hco : c % 2 = 1 := hc.eq_two_or_odd.resolve_left (by omega)
  rcases ha.eq_two_or_odd with h2 | hao
  · subst a
    have := congrArg (· % 2) hS
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hbo, hco] at this
  · have := congrArg (· % 2) hS
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hao, hbo, hco] at this

/-- D = c with n = a*a*c and a < c < a*a: the equation a*a*c = 1 + a^2 + c^2 fails. -/
theorem caseAAC {a c : ℕ} (ha : a.Prime) (hc : c.Prime) (hac : a < c) (hcaa : c < a * a)
    (hS : a * a * c = ∑ d ∈ (a * a * c).divisors.filter (· ≤ c), d ^ 2) : False := by
  have ha2 := ha.two_le
  have hc2 := hc.two_le
  have hn : a * a * c ≠ 0 := by positivity
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := prods ha2 ha2 hc2
  have hT : (a * a * c).divisors.filter (· ≤ c) = {1, a, c} := by
    apply filter_eq _ hn
    · intro d hd hdD
      rcases enum3 ha ha hc hd with h | h | h | h | h | h | h | h <;> subst d <;>
        first | (simp; done) | (simp; omega)
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with h | h | h <;> subst d
      · exact ⟨one_dvd _, by omega⟩
      · exact ⟨⟨a * c, by ring⟩, by omega⟩
      · exact ⟨⟨a * a, by ring⟩, le_rfl⟩
  rw [hT, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton] at hS
  obtain ⟨m, hm⟩ : ∃ m, a * a = c + m + 1 := ⟨a * a - c - 1, by omega⟩
  have e1 : a * a * c = (c + m + 1) * c := by rw [hm]
  have e2 : a ^ 2 = c + m + 1 := by rw [sq, hm]
  have key : m * c = m + 2 := by linarith
  have hc3 : c < 4 := by
    by_contra h
    have h4 : m * 4 ≤ m + 2 := key ▸ Nat.mul_le_mul_left m (by omega : 4 ≤ c)
    have hm0 : m = 0 := by omega
    subst hm0
    simp at key
  have hc3' : c = 3 := by omega
  subst hc3'
  have hm1 : m = 1 := by omega
  subst hm1
  have ha3 : a = 2 := by omega
  subst ha3
  omega

/-- D = a*b with a < b and a*b < c: forces (a, b, c) = (2, 5, 13). -/
theorem caseE {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hab : a < b)
    (hcab : a * b < c)
    (hS : a * b * c = ∑ d ∈ (a * b * c).divisors.filter (· ≤ a * b), d ^ 2) :
    a * b * c = 130 := by
  have ha2 := ha.two_le
  have hb2 := hb.two_le
  have hc2 := hc.two_le
  have hn : a * b * c ≠ 0 := by positivity
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := prods ha2 hb2 hc2
  have hT : (a * b * c).divisors.filter (· ≤ a * b) = {1, a, b, a * b} := by
    apply filter_eq _ hn
    · intro d hd hdD
      rcases enum3 ha hb hc hd with h | h | h | h | h | h | h | h <;> subst d <;>
        first | (simp; done) | (simp; omega)
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with h | h | h | h <;> subst d
      · exact ⟨one_dvd _, by linarith⟩
      · exact ⟨⟨b * c, by ring⟩, by linarith⟩
      · exact ⟨⟨a * c, by ring⟩, by linarith⟩
      · exact ⟨⟨c, by ring⟩, le_rfl⟩
  have n1 : a ∉ ({b, a * b} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro h <;> linarith
  have n2 : b ∉ ({a * b} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    intro h
    linarith
  have n0 : 1 ∉ ({a, b, a * b} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨by omega, by omega, by linarith⟩
  rw [hT, Finset.sum_insert n0, Finset.sum_insert n1, Finset.sum_insert n2,
    Finset.sum_singleton] at hS
  have hbo : b % 2 = 1 := hb.eq_two_or_odd.resolve_left (by omega)
  have hco : c % 2 = 1 := hc.eq_two_or_odd.resolve_left (by linarith)
  rcases ha.eq_two_or_odd with h2 | hao
  · subst a
    have h5 : b ∣ 5 := by
      have hd : b ∣ 2 * b * c := ⟨2 * c, by ring⟩
      rw [hS, show 1 ^ 2 + (2 ^ 2 + (b ^ 2 + (2 * b) ^ 2)) = 5 + b * (5 * b) by ring] at hd
      exact (Nat.dvd_add_left (dvd_mul_right b _)).mp hd
    have hb5 := Nat.le_of_dvd (by norm_num) h5
    interval_cases b
    all_goals first | (norm_num at h5; done) | (norm_num at hb; done) | omega
  · exfalso
    have := congrArg (· % 2) hS
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hao, hbo, hco] at this

/-- The case analysis once the prefix is all divisors up to D with D at least 2. -/
theorem core {n D : ℕ} (hΩ : n.primeFactorsList.length ≤ 3) (hn : n ≠ 0) (hDn : D ∣ n)
    (hD2 : 2 ≤ D) (hS : n = ∑ d ∈ n.divisors.filter (· ≤ D), d ^ 2) : n = 130 := by
  have hlt : D ^ 2 < n := by
    have hsub : ({1, D} : Finset ℕ) ⊆ n.divisors.filter (· ≤ D) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h <;> subst x <;> simp [hn, hDn] <;> omega
    have := Finset.sum_le_sum_of_subset (f := fun d => d ^ 2) hsub
    rw [Finset.sum_pair (by omega)] at this
    omega
  have hP : ∀ q, q.Prime → q ∣ n → q ∈ n.primeFactorsList := fun q hq hqn =>
    (Nat.mem_primeFactorsList hn).mpr ⟨hq, hqn⟩
  have hpr : ∀ q ∈ n.primeFactorsList, q.Prime := fun q hq => Nat.prime_of_mem_primeFactorsList hq
  have hprod := Nat.prod_primeFactorsList hn
  have hsort := (Nat.primeFactorsList_sorted n).pairwise
  rcases hL : n.primeFactorsList with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, t⟩⟩⟩⟩
  · rw [hL] at hprod
    simp at hprod
    subst n
    have := Nat.le_of_dvd one_pos hDn
    omega
  · rw [hL] at hprod hpr
    simp at hprod hpr
    subst n
    rcases (Nat.dvd_prime hpr).mp hDn with h | h <;> subst D
    · omega
    · nlinarith
  · rw [hL] at hprod hsort hP hpr
    simp at hprod hsort hpr hP
    subst n
    obtain ⟨ha, hb⟩ := hpr
    have ha2 := ha.two_le
    have hb2 := hb.two_le
    rcases enum2 ha hb hDn with h | h | h | h <;> subst D
    · omega
    · exfalso
      refine toolM hn (by omega) ha (dvd_mul_right a b) hS ?_
      intro q hq hqn hqD
      rcases hP q hq hqn with h | h <;> omega
    · nlinarith
    · nlinarith
  · rw [hL] at hprod hsort hP hpr
    simp at hprod hsort hpr hP
    obtain ⟨ha, hb, hc⟩ := hpr
    obtain ⟨⟨hab, hac⟩, hbc⟩ := hsort
    have hn3 : n = a * b * c := by rw [← hprod]; ring
    clear hprod
    subst n
    have ha2 := ha.two_le
    have hb2 := hb.two_le
    have hc2 := hc.two_le
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := prods ha2 hb2 hc2
    have hP' : ∀ q, q.Prime → q ∣ a * b * c → q = a ∨ q = b ∨ q = c := hP
    rcases enum3 ha hb hc hDn with h | h | h | h | h | h | h | h <;> subst D
    · omega
    · -- D = a
      exfalso
      refine toolM hn (by omega) ha ⟨b * c, by ring⟩ hS ?_
      intro q hq hqn hqD
      rcases hP' q hq hqn with h | h | h <;> omega
    · -- D = b
      rcases (show a < b ∨ b = a by omega) with hab' | hab'
      · exact (caseB ha hb hc hab' hbc hS).elim
      · subst b
        exfalso
        refine toolM hn (by omega) ha ⟨a * c, by ring⟩ hS ?_
        intro q hq hqn hqD
        rcases hP' q hq hqn with h | h | h <;> omega
    · -- D = c
      have hcab : c < a * b := by nlinarith
      rcases (show a < b ∨ b = a by omega) with hab' | hab' <;>
        rcases (show b < c ∨ c = b by omega) with hbc' | hbc'
      · exact (caseC ha hb hc hab' hbc' hcab hS).elim
      · subst c
        exact (caseB ha hb hb hab' le_rfl hS).elim
      · subst b
        exact (caseAAC ha hc hbc' hcab hS).elim
      · subst c
        subst b
        exfalso
        refine toolM hn (by omega) ha ⟨a * a, by ring⟩ hS ?_
        intro q hq hqn hqD
        rcases hP' q hq hqn with h | h | h <;> omega
    · -- D = a * b
      have hcab : a * b < c := by nlinarith
      rcases (show a < b ∨ b = a by omega) with hab' | hab'
      · exact caseE ha hb hc hab' hcab hS
      · subst b
        exfalso
        have hT : ∀ q, q.Prime → q ∣ a * a * c → q ≤ a * a → q = a := by
          intro q hq hqn hqD
          rcases hP' q hq hqn with h | h | h
          · exact h
          · exact h
          · omega
        exact toolM hn (by linarith) ha ⟨a * c, by ring⟩ hS hT
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
  · simp [hL] at hΩ
    omega

end OMA.AMo509919

theorem OMA.solution : OMA.R_mo_509919_R1_H1_R1.H1 := by
  intro n k hΩ hk hw
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · left
    rw [hw]
    simp [OMA.S_mo_509919.sumSqSmallestDivisors]
  obtain ⟨D, hn, hDn, hS⟩ := OMA.AMo509919.cut hk1 hk hw
  have hD1 : 1 ≤ D := Nat.pos_of_dvd_of_pos hDn (Nat.pos_of_ne_zero hn)
  rcases (show D = 1 ∨ 2 ≤ D by omega) with rfl | hD2
  · right; left
    have h1 : n.divisors.filter (· ≤ 1) = {1} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hd, -⟩, hd1⟩
        have := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
        omega
      · rintro rfl
        exact ⟨⟨one_dvd _, hn⟩, le_rfl⟩
    rw [h1] at hS
    simpa using hS
  · right; right
    exact OMA.AMo509919.core hΩ hn hDn hD2 hS
