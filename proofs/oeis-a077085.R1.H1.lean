import OMAReductions.R_oeis_a077085_R1
import Mathlib.Tactic
-- Step oeis-a077085.R1.H1: hypothesis H1 of reduction oeis-a077085.R1
-- Credit: @ehsanmok
-- Each orbit edge f y = z (71 values met) is proved from explicit prime factorizations of y and of
-- sigma y + phi y via multiplicativity; every listed x then reaches 12960 within 15 steps along its orbit.

open Function OMA.S_oeis_a077085 ArithmeticFunction

namespace OMA.Aoeis_a077085H1

/-- The number with prime-power factorization `L`. -/
def pp (L : List (ℕ × ℕ)) : ℕ := (L.map fun q => q.1 ^ q.2).prod

/-- Euler's totient computed from the factorization `L`. -/
def phiL (L : List (ℕ × ℕ)) : ℕ := (L.map fun q => q.1 ^ (q.2 - 1) * (q.1 - 1)).prod

/-- The divisor sum computed from the factorization `L`. -/
def sigL (L : List (ℕ × ℕ)) : ℕ := (L.map fun q => (q.1 ^ (q.2 + 1) - 1) / (q.1 - 1)).prod

theorem key : ∀ L : List (ℕ × ℕ), (L.map Prod.fst).Pairwise (· < ·) →
    (∀ q ∈ L, q.1.Prime ∧ 0 < q.2) →
      Nat.totient (pp L) = phiL L ∧ sigma 1 (pp L) = sigL L
  | [], _, _ => by simp [pp, phiL, sigL]
  | (p, k) :: L, hs, hv => by
    simp only [List.map_cons, List.pairwise_cons] at hs
    simp only [List.forall_mem_cons] at hv
    obtain ⟨⟨hp, hk⟩, hv'⟩ := hv
    have ih := key L hs.2 hv'
    have cop : Nat.Coprime (p ^ k) (pp L) := by
      unfold pp
      rw [Nat.coprime_list_prod_right_iff]
      intro n hn
      rw [List.mem_map] at hn
      obtain ⟨⟨q, j⟩, hq, rfl⟩ := hn
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp (hv' _ hq).1).mpr
        (ne_of_lt (hs.1 q (List.mem_map_of_mem (f := Prod.fst) hq))))
    have hpp : pp ((p, k) :: L) = p ^ k * pp L := by
      simp only [pp, List.map_cons, List.prod_cons]
    rw [hpp]
    constructor
    · rw [Nat.totient_mul cop, Nat.totient_prime_pow hp hk, ih.1]
      simp only [phiL, List.map_cons, List.prod_cons]
    · rw [isMultiplicative_sigma.map_mul_of_coprime cop, sigma_one_apply_prime_pow hp,
        Nat.geomSum_eq hp.two_le, ih.2]
      simp only [sigL, List.map_cons, List.prod_cons]

theorem edge (L1 L2 : List (ℕ × ℕ)) {y z : ℕ}
    (s1 : (L1.map Prod.fst).Pairwise (· < ·)) (v1 : ∀ q ∈ L1, q.1.Prime ∧ 0 < q.2)
    (s2 : (L2.map Prod.fst).Pairwise (· < ·)) (v2 : ∀ q ∈ L2, q.1.Prime ∧ 0 < q.2)
    (h1 : pp L1 = y) (h2 : pp L2 = sigL L1 + phiL L1) (h3 : phiL L2 = z) : f y = z := by
  subst h1
  obtain ⟨a1, b1⟩ := key L1 s1 v1
  obtain ⟨a2, _⟩ := key L2 s2 v2
  unfold f
  rw [a1, b1, ← h2, a2, h3]

theorem e534 : f 534 = 624 :=
  edge [(2, 1), (3, 1), (89, 1)] [(2, 3), (157, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e556 : f 556 = 624 :=
  edge [(2, 2), (139, 1)] [(2, 3), (157, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e557 : f 557 = 556 :=
  edge [(557, 1)] [(2, 1), (557, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e580 : f 580 = 624 :=
  edge [(2, 2), (5, 1), (29, 1)] [(2, 2), (7, 1), (53, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e624 : f 624 = 960 :=
  edge [(2, 4), (3, 1), (13, 1)] [(2, 3), (241, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e702 : f 702 = 624 :=
  edge [(2, 1), (3, 3), (13, 1)] [(2, 3), (3, 1), (79, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e710 : f 710 = 784 :=
  edge [(2, 1), (5, 1), (71, 1)] [(2, 3), (197, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e738 : f 738 = 624 :=
  edge [(2, 1), (3, 2), (41, 1)] [(2, 1), (3, 1), (313, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e739 : f 739 = 738 :=
  edge [(739, 1)] [(2, 1), (739, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e740 : f 740 = 624 :=
  edge [(2, 2), (5, 1), (37, 1)] [(2, 2), (3, 1), (157, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e748 : f 748 = 912 :=
  edge [(2, 2), (11, 1), (17, 1)] [(2, 3), (229, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e784 : f 784 = 1400 :=
  edge [(2, 4), (7, 2)] [(3, 1), (701, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e789 : f 789 = 624 :=
  edge [(3, 1), (263, 1)] [(2, 2), (5, 1), (79, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e822 : f 822 = 960 :=
  edge [(2, 1), (3, 1), (137, 1)] [(2, 3), (241, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e823 : f 823 = 822 :=
  edge [(823, 1)] [(2, 1), (823, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e841 : f 841 = 960 :=
  edge [(29, 2)] [(3, 2), (11, 1), (17, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e852 : f 852 = 960 :=
  edge [(2, 2), (3, 1), (71, 1)] [(2, 3), (7, 1), (41, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e853 : f 853 = 852 :=
  edge [(853, 1)] [(2, 1), (853, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e900 : f 900 = 3060 :=
  edge [(2, 2), (3, 2), (5, 2)] [(3061, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e912 : f 912 = 1376 :=
  edge [(2, 4), (3, 1), (19, 1)] [(2, 4), (173, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e913 : f 913 = 912 :=
  edge [(11, 1), (83, 1)] [(2, 2), (457, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e916 : f 916 = 1032 :=
  edge [(2, 2), (229, 1)] [(2, 1), (1033, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e924 : f 924 = 960 :=
  edge [(2, 2), (3, 1), (7, 1), (11, 1)] [(2, 4), (3, 1), (61, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e931 : f 931 = 624 :=
  edge [(7, 2), (19, 1)] [(2, 3), (3, 1), (79, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e938 : f 938 = 624 :=
  edge [(2, 1), (7, 1), (67, 1)] [(2, 2), (3, 1), (13, 2)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e960 : f 960 = 1392 :=
  edge [(2, 6), (3, 1), (5, 1)] [(2, 3), (7, 1), (59, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e961 : f 961 = 1280 :=
  edge [(31, 2)] [(3, 1), (641, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e962 : f 962 = 624 :=
  edge [(2, 1), (13, 1), (37, 1)] [(2, 2), (3, 1), (13, 2)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e1020 : f 1020 = 1280 :=
  edge [(2, 2), (3, 1), (5, 1), (17, 1)] [(2, 4), (5, 1), (41, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e1021 : f 1021 = 1020 :=
  edge [(1021, 1)] [(2, 1), (1021, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e1029 : f 1029 = 1092 :=
  edge [(3, 1), (7, 3)] [(2, 2), (547, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e1032 : f 1032 = 960 :=
  edge [(2, 3), (3, 1), (43, 1)] [(2, 5), (3, 1), (31, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e1033 : f 1033 = 1032 :=
  edge [(1033, 1)] [(2, 1), (1033, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e1034 : f 1034 = 1092 :=
  edge [(2, 1), (11, 1), (47, 1)] [(2, 2), (547, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e1065 : f 1065 = 960 :=
  edge [(3, 1), (5, 1), (71, 1)] [(2, 4), (11, 1), (13, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e1089 : f 1089 = 2388 :=
  edge [(3, 2), (11, 2)] [(2389, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e1092 : f 1092 = 1696 :=
  edge [(2, 2), (3, 1), (7, 1), (13, 1)] [(2, 5), (107, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e1093 : f 1093 = 1092 :=
  edge [(1093, 1)] [(2, 1), (1093, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e1098 : f 1098 = 924 :=
  edge [(2, 1), (3, 2), (61, 1)] [(2, 1), (3, 1), (463, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e1126 : f 1126 = 924 :=
  edge [(2, 1), (563, 1)] [(2, 1), (7, 2), (23, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e1136 : f 1136 = 1392 :=
  edge [(2, 4), (71, 1)] [(2, 3), (349, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e1280 : f 1280 = 1788 :=
  edge [(2, 8), (5, 1)] [(2, 1), (1789, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e1376 : f 1376 = 960 :=
  edge [(2, 5), (43, 1)] [(2, 2), (3, 1), (7, 1), (41, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e1392 : f 1392 = 2080 :=
  edge [(2, 4), (3, 1), (29, 1)] [(2, 3), (521, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e1400 : f 1400 = 960 :=
  edge [(2, 3), (5, 2), (7, 1)] [(2, 3), (3, 1), (5, 2), (7, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e1600 : f 1600 = 4356 :=
  edge [(2, 6), (5, 2)] [(23, 1), (199, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e1696 : f 1696 = 2016 :=
  edge [(2, 5), (53, 1)] [(2, 1), (29, 1), (73, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e1788 : f 1788 = 2392 :=
  edge [(2, 2), (3, 1), (149, 1)] [(2, 3), (599, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e2016 : f 2016 = 2160 :=
  edge [(2, 5), (3, 2), (7, 1)] [(2, 3), (3, 4), (11, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e2080 : f 2080 = 1600 :=
  edge [(2, 5), (5, 1), (13, 1)] [(2, 2), (3, 1), (5, 1), (101, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e2160 : f 2160 = 2656 :=
  edge [(2, 4), (3, 3), (5, 1)] [(2, 4), (3, 1), (167, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e2388 : f 2388 = 2944 :=
  edge [(2, 2), (3, 1), (199, 1)] [(2, 3), (17, 1), (47, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e2392 : f 2392 = 2016 :=
  edge [(2, 3), (13, 1), (23, 1)] [(2, 4), (3, 1), (127, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e2656 : f 2656 = 3024 :=
  edge [(2, 5), (83, 1)] [(2, 2), (13, 1), (127, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e2944 : f 2944 = 3760 :=
  edge [(2, 7), (23, 1)] [(2, 3), (941, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e3024 : f 3024 = 5376 :=
  edge [(2, 4), (3, 3), (7, 1)] [(2, 5), (337, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e3060 : f 3060 = 3528 :=
  edge [(2, 2), (3, 2), (5, 1), (17, 1)] [(2, 2), (3, 1), (883, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e3528 : f 3528 = 8064 :=
  edge [(2, 3), (3, 2), (7, 2)] [(3, 3), (449, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e3760 : f 3760 = 3840 :=
  edge [(2, 4), (5, 1), (47, 1)] [(2, 5), (5, 2), (13, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e3840 : f 3840 = 6000 :=
  edge [(2, 8), (3, 1), (5, 1)] [(2, 3), (11, 1), (151, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e4356 : f 4356 = 12960 :=
  edge [(2, 2), (3, 2), (11, 2)] [(31, 1), (433, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e5376 : f 5376 = 8064 :=
  edge [(2, 8), (3, 1), (7, 1)] [(2, 5), (13, 1), (43, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e6000 : f 6000 = 7680 :=
  edge [(2, 4), (3, 1), (5, 3)] [(2, 4), (7, 1), (11, 1), (17, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e7680 : f 7680 = 8640 :=
  edge [(2, 9), (3, 1), (5, 1)] [(2, 3), (5, 2), (7, 1), (19, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e8064 : f 8064 = 9600 :=
  edge [(2, 7), (3, 2), (7, 1)] [(2, 3), (3, 1), (1201, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e8640 : f 8640 = 10912 :=
  edge [(2, 6), (3, 3), (5, 1)] [(2, 4), (3, 1), (683, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e9600 : f 9600 = 13664 :=
  edge [(2, 7), (3, 1), (5, 2)] [(2, 2), (5, 1), (1709, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e10912 : f 10912 = 9600 :=
  edge [(2, 5), (11, 1), (31, 1)] [(2, 6), (3, 1), (151, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e12288 : f 12288 = 13824 :=
  edge [(2, 12), (3, 1)] [(2, 2), (5, 1), (19, 1), (97, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e13664 : f 13664 = 12288 :=
  edge [(2, 5), (7, 1), (61, 1)] [(2, 4), (3, 2), (257, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e13824 : f 13824 = 12960 :=
  edge [(2, 9), (3, 3)] [(2, 3), (3, 1), (7, 1), (271, 1)] (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem step {y z : ℕ} (n : ℕ) (h : f y = z) (hz : f^[n] z = 12960) :
    f^[n + 1] y = 12960 := by
  rw [iterate_succ_apply, h, hz]

theorem o534 : ∃ i ≤ 15, f^[i] 534 = 12960 :=
  ⟨7, by norm_num, step _ e534 (step _ e624 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl))))))⟩

theorem o556 : ∃ i ≤ 15, f^[i] 556 = 12960 :=
  ⟨7, by norm_num, step _ e556 (step _ e624 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl))))))⟩

theorem o557 : ∃ i ≤ 15, f^[i] 557 = 12960 :=
  ⟨8, by norm_num, step _ e557 (step _ e556 (step _ e624 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl)))))))⟩

theorem o580 : ∃ i ≤ 15, f^[i] 580 = 12960 :=
  ⟨7, by norm_num, step _ e580 (step _ e624 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl))))))⟩

theorem o624 : ∃ i ≤ 15, f^[i] 624 = 12960 :=
  ⟨6, by norm_num, step _ e624 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl)))))⟩

theorem o702 : ∃ i ≤ 15, f^[i] 702 = 12960 :=
  ⟨7, by norm_num, step _ e702 (step _ e624 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl))))))⟩

theorem o710 : ∃ i ≤ 15, f^[i] 710 = 12960 :=
  ⟨8, by norm_num, step _ e710 (step _ e784 (step _ e1400 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl)))))))⟩

theorem o738 : ∃ i ≤ 15, f^[i] 738 = 12960 :=
  ⟨7, by norm_num, step _ e738 (step _ e624 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl))))))⟩

theorem o739 : ∃ i ≤ 15, f^[i] 739 = 12960 :=
  ⟨8, by norm_num, step _ e739 (step _ e738 (step _ e624 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl)))))))⟩

theorem o740 : ∃ i ≤ 15, f^[i] 740 = 12960 :=
  ⟨7, by norm_num, step _ e740 (step _ e624 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl))))))⟩

theorem o748 : ∃ i ≤ 15, f^[i] 748 = 12960 :=
  ⟨8, by norm_num, step _ e748 (step _ e912 (step _ e1376 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl)))))))⟩

theorem o784 : ∃ i ≤ 15, f^[i] 784 = 12960 :=
  ⟨7, by norm_num, step _ e784 (step _ e1400 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl))))))⟩

theorem o789 : ∃ i ≤ 15, f^[i] 789 = 12960 :=
  ⟨7, by norm_num, step _ e789 (step _ e624 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl))))))⟩

theorem o822 : ∃ i ≤ 15, f^[i] 822 = 12960 :=
  ⟨6, by norm_num, step _ e822 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl)))))⟩

theorem o823 : ∃ i ≤ 15, f^[i] 823 = 12960 :=
  ⟨7, by norm_num, step _ e823 (step _ e822 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl))))))⟩

theorem o841 : ∃ i ≤ 15, f^[i] 841 = 12960 :=
  ⟨6, by norm_num, step _ e841 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl)))))⟩

theorem o852 : ∃ i ≤ 15, f^[i] 852 = 12960 :=
  ⟨6, by norm_num, step _ e852 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl)))))⟩

theorem o853 : ∃ i ≤ 15, f^[i] 853 = 12960 :=
  ⟨7, by norm_num, step _ e853 (step _ e852 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl))))))⟩

theorem o900 : ∃ i ≤ 15, f^[i] 900 = 12960 :=
  ⟨8, by norm_num, step _ e900 (step _ e3060 (step _ e3528 (step _ e8064 (step _ e9600 (step _ e13664 (step _ e12288 (step _ e13824 rfl)))))))⟩

theorem o912 : ∃ i ≤ 15, f^[i] 912 = 12960 :=
  ⟨7, by norm_num, step _ e912 (step _ e1376 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl))))))⟩

theorem o913 : ∃ i ≤ 15, f^[i] 913 = 12960 :=
  ⟨8, by norm_num, step _ e913 (step _ e912 (step _ e1376 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl)))))))⟩

theorem o916 : ∃ i ≤ 15, f^[i] 916 = 12960 :=
  ⟨7, by norm_num, step _ e916 (step _ e1032 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl))))))⟩

theorem o924 : ∃ i ≤ 15, f^[i] 924 = 12960 :=
  ⟨6, by norm_num, step _ e924 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl)))))⟩

theorem o931 : ∃ i ≤ 15, f^[i] 931 = 12960 :=
  ⟨7, by norm_num, step _ e931 (step _ e624 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl))))))⟩

theorem o938 : ∃ i ≤ 15, f^[i] 938 = 12960 :=
  ⟨7, by norm_num, step _ e938 (step _ e624 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl))))))⟩

theorem o960 : ∃ i ≤ 15, f^[i] 960 = 12960 :=
  ⟨5, by norm_num, step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl))))⟩

theorem o961 : ∃ i ≤ 15, f^[i] 961 = 12960 :=
  ⟨14, by norm_num, step _ e961 (step _ e1280 (step _ e1788 (step _ e2392 (step _ e2016 (step _ e2160 (step _ e2656 (step _ e3024 (step _ e5376 (step _ e8064 (step _ e9600 (step _ e13664 (step _ e12288 (step _ e13824 rfl)))))))))))))⟩

theorem o962 : ∃ i ≤ 15, f^[i] 962 = 12960 :=
  ⟨7, by norm_num, step _ e962 (step _ e624 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl))))))⟩

theorem o1020 : ∃ i ≤ 15, f^[i] 1020 = 12960 :=
  ⟨14, by norm_num, step _ e1020 (step _ e1280 (step _ e1788 (step _ e2392 (step _ e2016 (step _ e2160 (step _ e2656 (step _ e3024 (step _ e5376 (step _ e8064 (step _ e9600 (step _ e13664 (step _ e12288 (step _ e13824 rfl)))))))))))))⟩

theorem o1021 : ∃ i ≤ 15, f^[i] 1021 = 12960 :=
  ⟨15, by norm_num, step _ e1021 (step _ e1020 (step _ e1280 (step _ e1788 (step _ e2392 (step _ e2016 (step _ e2160 (step _ e2656 (step _ e3024 (step _ e5376 (step _ e8064 (step _ e9600 (step _ e13664 (step _ e12288 (step _ e13824 rfl))))))))))))))⟩

theorem o1029 : ∃ i ≤ 15, f^[i] 1029 = 12960 :=
  ⟨13, by norm_num, step _ e1029 (step _ e1092 (step _ e1696 (step _ e2016 (step _ e2160 (step _ e2656 (step _ e3024 (step _ e5376 (step _ e8064 (step _ e9600 (step _ e13664 (step _ e12288 (step _ e13824 rfl))))))))))))⟩

theorem o1032 : ∃ i ≤ 15, f^[i] 1032 = 12960 :=
  ⟨6, by norm_num, step _ e1032 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl)))))⟩

theorem o1033 : ∃ i ≤ 15, f^[i] 1033 = 12960 :=
  ⟨7, by norm_num, step _ e1033 (step _ e1032 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl))))))⟩

theorem o1034 : ∃ i ≤ 15, f^[i] 1034 = 12960 :=
  ⟨13, by norm_num, step _ e1034 (step _ e1092 (step _ e1696 (step _ e2016 (step _ e2160 (step _ e2656 (step _ e3024 (step _ e5376 (step _ e8064 (step _ e9600 (step _ e13664 (step _ e12288 (step _ e13824 rfl))))))))))))⟩

theorem o1065 : ∃ i ≤ 15, f^[i] 1065 = 12960 :=
  ⟨6, by norm_num, step _ e1065 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl)))))⟩

theorem o1089 : ∃ i ≤ 15, f^[i] 1089 = 12960 :=
  ⟨13, by norm_num, step _ e1089 (step _ e2388 (step _ e2944 (step _ e3760 (step _ e3840 (step _ e6000 (step _ e7680 (step _ e8640 (step _ e10912 (step _ e9600 (step _ e13664 (step _ e12288 (step _ e13824 rfl))))))))))))⟩

theorem o1092 : ∃ i ≤ 15, f^[i] 1092 = 12960 :=
  ⟨12, by norm_num, step _ e1092 (step _ e1696 (step _ e2016 (step _ e2160 (step _ e2656 (step _ e3024 (step _ e5376 (step _ e8064 (step _ e9600 (step _ e13664 (step _ e12288 (step _ e13824 rfl)))))))))))⟩

theorem o1093 : ∃ i ≤ 15, f^[i] 1093 = 12960 :=
  ⟨13, by norm_num, step _ e1093 (step _ e1092 (step _ e1696 (step _ e2016 (step _ e2160 (step _ e2656 (step _ e3024 (step _ e5376 (step _ e8064 (step _ e9600 (step _ e13664 (step _ e12288 (step _ e13824 rfl))))))))))))⟩

theorem o1098 : ∃ i ≤ 15, f^[i] 1098 = 12960 :=
  ⟨7, by norm_num, step _ e1098 (step _ e924 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl))))))⟩

theorem o1126 : ∃ i ≤ 15, f^[i] 1126 = 12960 :=
  ⟨7, by norm_num, step _ e1126 (step _ e924 (step _ e960 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl))))))⟩

theorem o1136 : ∃ i ≤ 15, f^[i] 1136 = 12960 :=
  ⟨5, by norm_num, step _ e1136 (step _ e1392 (step _ e2080 (step _ e1600 (step _ e4356 rfl))))⟩

end OMA.Aoeis_a077085H1

open OMA.Aoeis_a077085H1 in
theorem OMA.solution : OMA.R_oeis_a077085_R1.H1 := by
  unfold OMA.R_oeis_a077085_R1.H1
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨o534, o556, o557, o580, o624, o702, o710, o738, o739, o740, o748, o784, o789, o822, o823, o841, o852, o853, o900, o912, o913, o916, o924, o931, o938, o960, o961, o962, o1020, o1021, o1029, o1032, o1033, o1034, o1065, o1089, o1092, o1093, o1098, o1126, o1136⟩
