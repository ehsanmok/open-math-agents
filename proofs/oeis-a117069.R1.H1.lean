import OMAReductions.R_oeis_a117069_R1
import Mathlib.Tactic
-- Step oeis-a117069.R1.H1: hypothesis H1 of reduction oeis-a117069.R1
-- Credit: @ehsanmok
-- Nat.nth Nat.Prime bridged to the first 301 primes by a kernel-checked gap walk (Nat.nth_count);
-- the difference table is computed row by row as lists and the prefix prime/composite counts
-- are checked by decide +kernel, with primality of values below 2025 by trial division.

namespace OMA.AA117069

def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993]

def AL : List ℕ := [4, 5, 11, 3, 37, 21, 13, 5, 3, 13, 5, 3, 5, 11, 3, 5, 11, 5, 11, 5, 3, 5, 107, 91, 59, 43, 27, 11, 5, 11, 669, 11, 621, 13, 499, 13, 451, 13, 355, 13, 331, 11, 213, 13, 163, 11, 69, 13, 19, 13, 5, 11, 3, 5, 3, 5, 3, 5, 3, 5, 11, 5, 195, 19, 157, 19, 61, 19, 61, 19, 3, 5, 3, 13, 5, 3, 5, 11, 93, 11, 45, 13, 27, 11, 3, 5, 3, 13, 5, 3, 13, 5, 11, 3, 13, 3, 5, 3, 5, 11, 5, 3, 13, 3, 5, 11, 5, 11, 5, 11, 5, 11, 3, 5, 11, 5, 11, 3, 5, 3, 5, 3, 5, 3, 5, 11, 3, 13, 3, 13, 3, 13, 5, 11, 5, 3, 5, 11, 3, 5, 11, 5, 3, 13, 3, 5, 3, 5, 3, 5, 3, 13, 3, 13, 3, 13, 3, 13, 3, 5, 11, 3, 13, 3, 5, 11, 3, 13, 5, 3, 13, 3, 5, 11, 5, 11, 5, 11, 3, 13, 3, 5, 3, 13, 5, 11, 5, 11, 3, 13, 5, 11, 5, 11, 5, 11, 5, 11, 5, 3, 5, 3, 13, 3, 13, 5, 11, 5, 3, 5, 3, 13, 5, 3, 5, 3, 13, 5, 11, 3, 13, 3, 13, 3, 13, 3, 13, 3, 13, 5, 3, 5, 3, 5, 3, 5, 3, 5, 3, 5, 3, 5, 3, 13, 3, 365, 349, 5, 11, 309, 293, 3, 5, 35, 27, 11, 5, 11, 5, 11, 3, 13, 5, 11, 5, 11, 3, 5, 11, 5, 3, 5, 3, 5, 11, 3, 13, 3, 5, 3, 13, 3, 13, 5, 11, 3, 13, 5, 11, 3, 5, 11, 5, 3, 5, 11, 3, 5, 3, 13, 3]

def PC : List ℕ := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 21, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 29, 30, 30, 31, 31, 32, 33, 34, 34, 35, 36, 37, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 67, 68, 68, 69, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 231, 232, 233, 234, 234, 235, 236, 237, 237, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283]

def CC : List ℕ := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17]

/-- Trial division by `d < 45`; exact for `n < 2025`. -/
def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 45).all (fun d => decide (d < 2) || decide (n < d * d) || decide (n % d ≠ 0))

theorem isPrimeB_iff (n : ℕ) (hn : n < 2025) : isPrimeB n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true] at h
    obtain ⟨h2, h⟩ := h
    by_contra hp
    have hpos : 0 < n := by omega
    have hsq := Nat.minFac_sq_le_self hpos hp
    have hmp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hd := Nat.minFac_dvd n
    have h2' := hmp.two_le
    have hmod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hd
    have hsq' : n.minFac * n.minFac ≤ n := by rw [← pow_two]; exact hsq
    have hd45 : n.minFac < 45 := by nlinarith
    have hh := h n.minFac hd45
    revert hh hmod hsq' h2'
    generalize n.minFac * n.minFac = s
    generalize n % n.minFac = r
    generalize n.minFac = d
    intro h2' hsq' hmod hh
    omega
  · intro hp
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true]
    refine ⟨hp.two_le, fun d _ => ?_⟩
    by_cases hd2 : d < 2
    · simp [hd2]
    by_cases hdd : n < d * d
    · simp [hdd]
    have hmod : n % d ≠ 0 := by
      intro h0
      have hdv : d ∣ n := Nat.dvd_of_mod_eq_zero h0
      rcases hp.eq_one_or_self_of_dvd d hdv with h | h
      · omega
      · subst h
        have := hp.two_le
        nlinarith
    simp [hmod]

theorem isPrimeB_false (n : ℕ) (hn : n < 2025) (h : ¬ n.Prime) : isPrimeB n = false := by
  cases hb : isPrimeB n
  · rfl
  · exact absurd ((isPrimeB_iff n hn).1 hb) h

def gapOK (p q : ℕ) : Bool :=
  decide (p < q) && isPrimeB q && (List.range (q - p - 1)).all (fun k => !isPrimeB (p + 1 + k))

theorem gaps_check :
    (List.range 300).all (fun i => gapOK (PL.getD i 0) (PL.getD (i + 1) 0)) = true := by
  decide +kernel

theorem PL_lt : (List.range 301).all (fun i => decide (PL.getD i 0 < 2025)) = true := by
  decide +kernel

theorem nth_PL : ∀ i, i ≤ 300 → Nat.nth Nat.Prime i = PL.getD i 0 := by
  intro i
  induction i with
  | zero => intro _; rw [Nat.nth_prime_zero_eq_two]; rfl
  | succ i ih =>
    intro hi
    have hp := ih (by omega)
    have hg := List.all_eq_true.mp gaps_check i (List.mem_range.mpr (by omega))
    have hb1 := of_decide_eq_true (List.all_eq_true.mp PL_lt (i + 1) (List.mem_range.mpr (by omega)))
    generalize PL.getD i 0 = p at hp hg
    generalize PL.getD (i + 1) 0 = q at hg hb1 ⊢
    simp only [gapOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.not_eq_eq_eq_not, Bool.not_true] at hg
    obtain ⟨⟨hpq, hqB⟩, hmid⟩ := hg
    have hq : q.Prime := (isPrimeB_iff q hb1).1 hqB
    have hcp : Nat.count Nat.Prime p = i := by
      rw [← hp]; exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
    have hpp : p.Prime := by rw [← hp]; exact Nat.prime_nth_prime i
    have key : ∀ k, p + 1 + k ≤ q → Nat.count Nat.Prime (p + 1 + k) = i + 1 := by
      intro k
      induction k with
      | zero => intro _; rw [Nat.add_zero, Nat.count_succ, hcp, if_pos hpp]
      | succ k ihk =>
        intro hk
        rw [← Nat.add_assoc, Nat.count_succ, ihk (by omega)]
        have hnp : ¬ (p + 1 + k).Prime := by
          intro hpr
          have h1 := hmid k (by omega)
          rw [(isPrimeB_iff _ (by omega)).2 hpr] at h1
          exact absurd h1 (by decide)
        rw [if_neg hnp]
    have hcq : Nat.count Nat.Prime q = i + 1 := by
      have := key (q - p - 1) (by omega)
      rwa [show p + 1 + (q - p - 1) = q by omega] at this
    rw [← hcq]
    exact Nat.nth_count hq

def step (l : List ℕ) : List ℕ := List.zipWith Nat.dist l.tail l

def row0 : List ℕ := PL.map (fun p => p ^ 2)

def leads : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | k + 1, r => r.headD 0 :: leads k (step r)

theorem leads_eq : leads 301 row0 = AL := by decide +kernel

theorem leads_getD (k : ℕ) :
    ∀ (r : List ℕ) (j : ℕ), j < k → (leads k r).getD j 0 = (step^[j] r).headD 0 := by
  induction k with
  | zero => intro r j h; omega
  | succ k ih =>
    intro r j h
    cases j with
    | zero => simp [leads]
    | succ j =>
      simp only [leads, List.getD_cons_succ, Function.iterate_succ_apply]
      exact ih _ _ (by omega)

theorem step_length (l : List ℕ) : (step l).length = l.length - 1 := by
  simp only [step, List.length_zipWith, List.length_tail]; omega

theorem iter_length (j : ℕ) : (step^[j] row0).length = 301 - j := by
  induction j with
  | zero => decide +kernel
  | succ j ih => rw [Function.iterate_succ_apply', step_length, ih]; omega

theorem step_getD (l : List ℕ) (i : ℕ) (h : i + 1 < l.length) :
    (step l).getD i 0 = Nat.dist (l.getD (i + 1) 0) (l.getD i 0) := by
  have h1 : i < (step l).length := by rw [step_length]; omega
  have h2 : i < l.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h, List.getElem?_eq_getElem h2]
  simp [step]

theorem map_sq_getD (l : List ℕ) (i : ℕ) :
    (l.map (fun p => p ^ 2)).getD i 0 = (l.getD i 0) ^ 2 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp

theorem D_eq : ∀ j i, i + j ≤ 300 → OMA.S_oeis_a117069.D j i = (step^[j] row0).getD i 0 := by
  intro j
  induction j with
  | zero =>
    intro i hi
    rw [OMA.S_oeis_a117069.D, nth_PL i (by omega), Function.iterate_zero_apply, row0, map_sq_getD]
  | succ j ih =>
    intro i hi
    rw [OMA.S_oeis_a117069.D, ih (i + 1) (by omega), ih i (by omega), Function.iterate_succ_apply',
      step_getD _ _ (by rw [iter_length]; omega)]

theorem a_eq (j : ℕ) (hj : j ≤ 300) : OMA.S_oeis_a117069.a j = AL.getD j 0 := by
  rw [OMA.S_oeis_a117069.a, D_eq j 0 (by omega), ← leads_eq, leads_getD 301 row0 j (by omega)]
  cases step^[j] row0 <;> rfl

def pB (x : ℕ) : ℕ := if isPrimeB x then 1 else 0

def cB (x : ℕ) : ℕ := if (decide (1 < x) && !isPrimeB x) then 1 else 0

theorem pB_eq (x : ℕ) (hx : x < 2025) : pB x = if x.Prime then 1 else 0 := by
  unfold pB
  by_cases h : x.Prime
  · rw [if_pos ((isPrimeB_iff x hx).2 h), if_pos h]
  · rw [isPrimeB_false x hx h, if_neg h]; rfl

theorem cB_eq (x : ℕ) (hx : x < 2025) : cB x = if (1 < x ∧ ¬ x.Prime) then 1 else 0 := by
  unfold cB
  by_cases h : x.Prime
  · rw [(isPrimeB_iff x hx).2 h]; simp [h]
  · rw [isPrimeB_false x hx h]
    by_cases h1 : 1 < x <;> simp [h, h1]

theorem chkP : (List.range 300).all
    (fun n => PC.getD (n + 1) 0 == PC.getD n 0 + pB (AL.getD (n + 1) 0)) = true := by
  decide +kernel

theorem chkC : (List.range 300).all
    (fun n => CC.getD (n + 1) 0 == CC.getD n 0 + cB (AL.getD (n + 1) 0)) = true := by
  decide +kernel

theorem chkLt : (List.range 300).all
    (fun n => decide (CC.getD (n + 1) 0 < PC.getD (n + 1) 0)) = true := by
  decide +kernel

theorem chkB : (List.range 301).all (fun n => decide (AL.getD n 0 < 2025)) = true := by
  decide +kernel

theorem cnt_eq : ∀ n, n ≤ 300 →
    ((Finset.Icc 1 n).filter (fun j => (OMA.S_oeis_a117069.a j).Prime)).card = PC.getD n 0 ∧
    ((Finset.Icc 1 n).filter (fun j => 1 < OMA.S_oeis_a117069.a j ∧
      ¬ (OMA.S_oeis_a117069.a j).Prime)).card = CC.getD n 0 := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [Finset.Icc_eq_empty (by norm_num)]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hP := beq_iff_eq.mp (List.all_eq_true.mp chkP n (List.mem_range.mpr (by omega)))
    have hC := beq_iff_eq.mp (List.all_eq_true.mp chkC n (List.mem_range.mpr (by omega)))
    have hb := of_decide_eq_true (List.all_eq_true.mp chkB (n + 1) (List.mem_range.mpr (by omega)))
    have ha := a_eq (n + 1) hn
    constructor
    · rw [Finset.card_filter, Finset.sum_Icc_succ_top (by omega), ← Finset.card_filter, h1, ha, hP,
        pB_eq _ hb]
    · rw [Finset.card_filter, Finset.sum_Icc_succ_top (by omega), ← Finset.card_filter, h2, ha, hC,
        cB_eq _ hb]

end OMA.AA117069

theorem OMA.solution : OMA.R_oeis_a117069_R1.H1 := by
  intro n hn hle
  obtain ⟨h1, h2⟩ := OMA.AA117069.cnt_eq n hle
  rw [h1, h2]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact of_decide_eq_true
    (List.all_eq_true.mp OMA.AA117069.chkLt m (List.mem_range.mpr (by omega)))
