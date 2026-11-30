import OMAReductions.R_oeis_a093504_R1
import Mathlib
-- Step oeis-a093504.R1.H1: hypothesis H1 of reduction oeis-a093504.R1
-- Credit: @ehsanmok
-- Table of b(0..501) checked against the sInf definition with exact primality below 360^2
-- (membership in the primes below 360, or coprime to their product); a kernel Bool scan then finds
-- that b k, b (k + 1) are successive primes for k <= 500 exactly at k = 0, 1, 5, 13.

namespace OMA.AA093504

open OMA.S_oeis_a093504

/-- The primes below 360. -/
def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359]

theorem PL_cover : (List.range 360).all (fun x => PL.contains x || Nat.blt x 2 ||
    PL.any (fun d => Nat.blt d x && Nat.beq (x % d) 0)) = true := by
  decide +kernel

theorem PL_ok : PL.all (fun x => Nat.ble 2 x && Nat.blt x 360 &&
    PL.all (fun d => Nat.ble x d || Nat.blt 0 (x % d))) = true := by
  decide +kernel

theorem PL_complete : ∀ x < 360, x.Prime → x ∈ PL := by
  intro x hx hp
  have h := List.all_eq_true.mp PL_cover x (List.mem_range.mpr hx)
  simp only [Bool.or_eq_true, List.contains_iff_mem, Nat.blt_eq, List.any_eq_true,
    Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with (h | h) | ⟨d, hd, hdx, hmod⟩
  · exact h
  · exact absurd hp.two_le (by omega)
  · exfalso
    have hd2 := List.all_eq_true.mp PL_ok d hd
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hd2
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1 <;> omega

theorem PL_bounds (x : ℕ) (hx : x ∈ PL) : 2 ≤ x ∧ x < 360 := by
  have h := List.all_eq_true.mp PL_ok x hx
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  exact ⟨h.1.1, h.1.2⟩

theorem PL_prime (x : ℕ) (hx : x ∈ PL) : x.Prime := by
  have h := List.all_eq_true.mp PL_ok x hx
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨h2, h360⟩, hall⟩ := h
  by_contra hp
  have hlt := (Nat.not_prime_iff_minFac_lt h2).mp hp
  have hmp := Nat.minFac_prime (show x ≠ 1 by omega)
  have hmem := PL_complete _ (by omega) hmp
  have hq := hall _ hmem
  rcases hq with hq | hq
  · omega
  · have := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x); omega

/-- The product of the primes below 360. -/
def P : ℕ := 33145029365917644537041586451002838777754047982048976093256545773949681076083753038263261851007891975336318712022358509317861766127318306017798990

theorem P_eq : P = PL.prod := by decide +kernel

theorem dvd_P (d : ℕ) (hd : d ∈ PL) : d ∣ P := by
  rw [P_eq]; exact List.dvd_prod hd

/-- Exact primality below 360 ^ 2. -/
def isPrimeB (m : ℕ) : Bool :=
  Nat.ble 2 m && Nat.blt m 129600 && (PL.contains m || Nat.beq (Nat.gcd m P) 1)

theorem isPrimeB_sound (m : ℕ) (h : isPrimeB m = true) : m.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq,
    List.contains_iff_mem] at h
  obtain ⟨⟨h2, hlt⟩, hm | hg⟩ := h
  · exact PL_prime m hm
  · by_contra hp
    have hp1 : m ≠ 1 := by omega
    have hmp := Nat.minFac_prime hp1
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have hm : m.minFac < 360 := by nlinarith
    have hmem := PL_complete _ hm hmp
    have hdg := Nat.dvd_gcd (Nat.minFac_dvd m) (dvd_P _ hmem)
    rw [hg] at hdg
    exact hmp.ne_one (Nat.dvd_one.mp hdg)

theorem isPrimeB_complete (m : ℕ) (hm : m.Prime) (hlt : m < 129600) : isPrimeB m = true := by
  simp only [isPrimeB, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq,
    List.contains_iff_mem]
  refine ⟨⟨hm.two_le, hlt⟩, ?_⟩
  by_cases hin : m ∈ PL
  · exact Or.inl hin
  · right
    rcases (Nat.dvd_prime hm).mp (Nat.gcd_dvd_left m P) with h | h
    · exact h
    · exfalso
      have hdvd : m ∣ P := h ▸ Nat.gcd_dvd_right m P
      rw [P_eq] at hdvd
      obtain ⟨a, ha, hma⟩ := (Nat.prime_iff.mp hm).dvd_prod_iff.mp hdvd
      have hb := PL_bounds a ha
      have hle := Nat.le_of_dvd (by omega) hma
      exact hin (PL_complete m (by omega) hm)

theorem isPrimeB_iff (m : ℕ) (hlt : m < 129600) : isPrimeB m = true ↔ m.Prime :=
  ⟨isPrimeB_sound m, fun h => isPrimeB_complete m h hlt⟩

/-- The values b 0, ..., b 501. -/
def B : List ℕ := [2, 3, 5, 11, 17, 23, 29, 37, 47, 59, 71, 83, 97, 113, 127, 149, 167, 191, 211, 233, 257, 281, 307, 331, 359, 389, 419, 449, 479, 509, 541, 577, 613, 647, 683, 719, 757, 797, 839, 881, 929, 971, 1013, 1061, 1109, 1163, 1213, 1277, 1327, 1381, 1433, 1487, 1543, 1597, 1657, 1721, 1777, 1847, 1907, 1973, 2039, 2111, 2179, 2243, 2309, 2377, 2447, 2521, 2591, 2663, 2741, 2819, 2897, 2971, 3049, 3137, 3217, 3299, 3389, 3469, 3557, 3643, 3727, 3821, 3907, 4001, 4091, 4201, 4289, 4391, 4481, 4583, 4679, 4783, 4877, 4973, 5077, 5179, 5279, 5381, 5483, 5591, 5693, 5801, 5923, 6029, 6143, 6257, 6367, 6481, 6599, 6719, 6833, 6947, 7069, 7187, 7307, 7433, 7559, 7681, 7817, 7949, 8081, 8209, 8353, 8501, 8627, 8761, 8893, 9029, 9161, 9293, 9431, 9587, 9721, 9857, 10007, 10151, 10289, 10429, 10589, 10733, 10883, 11027, 11171, 11317, 11467, 11617, 11777, 11927, 12097, 12251, 12409, 12569, 12739, 12899, 13063, 13229, 13397, 13567, 13729, 13901, 14071, 14243, 14407, 14591, 14759, 14929, 15101, 15271, 15443, 15619, 15791, 15971, 16183, 16361, 16547, 16729, 16921, 17107, 17291, 17477, 17659, 17851, 18041, 18229, 18427, 18617, 18839, 19031, 19231, 19423, 19661, 19861, 20063, 20261, 20477, 20681, 20879, 21089, 21313, 21517, 21727, 21937, 22147, 22367, 22573, 22783, 22993, 23203, 23417, 23629, 23857, 24071, 24317, 24533, 24749, 24967, 25189, 25409, 25633, 25867, 26099, 26339, 26573, 26801, 27031, 27259, 27487, 27733, 27967, 28201, 28433, 28669, 28909, 29147, 29383, 29629, 29867, 30109, 30367, 30631, 30881, 31139, 31387, 31643, 31891, 32141, 32401, 32653, 32909, 33161, 33413, 33679, 33937, 34211, 34469, 34729, 35023, 35291, 35569, 35831, 36097, 36373, 36637, 36913, 37181, 37463, 37747, 38039, 38317, 38593, 38867, 39157, 39439, 39719, 40009, 40289, 40577, 40867, 41149, 41443, 41729, 42013, 42299, 42589, 42899, 43189, 43481, 43777, 44071, 44371, 44683, 44983, 45281, 45587, 45887, 46187, 46489, 46807, 47111, 47417, 47737, 48049, 48353, 48661, 48973, 49297, 49613, 49927, 50261, 50581, 50893, 51217, 51539, 51859, 52177, 52501, 52837, 53161, 53503, 53831, 54163, 54493, 54829, 55163, 55501, 55829, 56167, 56501, 56843, 57179, 57527, 57881, 58217, 58567, 58907, 59263, 59611, 59951, 60293, 60637, 61001, 61357, 61703, 62053, 62401, 62753, 63103, 63463, 63823, 64187, 64553, 64919, 65287, 65647, 66029, 66403, 66763, 67129, 67489, 67853, 68219, 68597, 68963, 69337, 69709, 70079, 70451, 70823, 71209, 71593, 71971, 72353, 72727, 73121, 73517, 73897, 74279, 74687, 75079, 75479, 75869, 76253, 76649, 77041, 77431, 77839, 78229, 78623, 79031, 79423, 79817, 80221, 80621, 81017, 81421, 81839, 82237, 82651, 83059, 83471, 83873, 84299, 84713, 85121, 85531, 85991, 86399, 86813, 87223, 87641, 88069, 88493, 88919, 89363, 89779, 90197, 90617, 91079, 91499, 91921, 92347, 92779, 93229, 93683, 94109, 94541, 94993, 95429, 95869, 96323, 96757, 97213, 97649, 98101, 98543, 98981, 99431, 99871, 100313, 100769, 101221, 101681, 102139, 102587, 103043, 103511, 103963, 104417, 104869, 105323, 105817, 106273, 106727, 107183, 107641, 108107, 108571, 109037, 109507, 109987, 110459, 110923, 111409, 111893, 112361, 112831, 113327, 113797, 114269, 114743, 115223, 115727, 116201, 116681, 117163, 117643, 118127, 118619, 119099, 119591, 120077, 120563, 121061, 121547, 122033, 122527, 123017, 123517, 124021, 124513, 125017, 125527, 126023, 126541, 127037, 127541, 128047, 128549, 129049, 129553]

/-- Step check: a, c prime, c is at least a + n + 1, and nothing in between is prime. -/
def good (n a c : ℕ) : Bool :=
  isPrimeB a && isPrimeB c && Nat.ble (a + n + 1) c && Nat.blt c 129600 &&
    (List.range' (a + n + 1) (c - (a + n + 1))).all (fun m => !isPrimeB m)

theorem gaps : (List.range 501).all (fun n => good n (B.getD n 0) (B.getD (n + 1) 0)) = true := by
  decide +kernel

theorem good_spec (n a c : ℕ) (h : good n a c = true) :
    a.Prime ∧ c.Prime ∧ a + n + 1 ≤ c ∧ c < 129600 ∧
      ∀ m, a + n + 1 ≤ m → m < c → ¬ m.Prime := by
  simp only [good, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true,
    Bool.not_eq_true', List.mem_range'_1] at h
  obtain ⟨⟨⟨⟨ha, hc⟩, hle⟩, hlt⟩, hall⟩ := h
  refine ⟨isPrimeB_sound a ha, isPrimeB_sound c hc, hle, hlt, ?_⟩
  intro m h1 h2 hp
  have := hall m ⟨h1, by omega⟩
  rw [isPrimeB_complete m hp (by omega)] at this
  exact Bool.noConfusion this

theorem sInf_eq (n a c : ℕ) (h : good n a c = true) :
    sInf {p : ℕ | p.Prime ∧ a + (n + 1) ≤ p} = c := by
  obtain ⟨_, hc, hle, _, hgap⟩ := good_spec n a c h
  apply le_antisymm
  · exact Nat.sInf_le ⟨hc, by omega⟩
  · apply le_csInf (show Set.Nonempty {p : ℕ | p.Prime ∧ a + (n + 1) ≤ p} from ⟨c, hc, by omega⟩)
    rintro p ⟨hp, hpl⟩
    by_contra hlt
    exact hgap p (by omega) (by omega) hp

theorem b_eq : ∀ n, n ≤ 501 → b n = B.getD n 0
  | 0, _ => rfl
  | n + 1, h => by
    have ih := b_eq n (by omega)
    have hg := List.all_eq_true.mp gaps n (List.mem_range.mpr (by omega))
    show sInf {p : ℕ | p.Prime ∧ b n + (n + 1) ≤ p} = _
    rw [ih]
    exact sInf_eq _ _ _ hg

/-- No prime strictly between a and c. -/
def succB (a c : ℕ) : Bool := (List.range' (a + 1) (c - a - 1)).all (fun m => !isPrimeB m)

theorem succ_iff (k : ℕ) (hk : k ≤ 500) :
    Successive (b k) (b (k + 1)) ↔ succB (B.getD k 0) (B.getD (k + 1) 0) = true := by
  rw [b_eq k (by omega), b_eq (k + 1) (by omega)]
  have hg := List.all_eq_true.mp gaps k (List.mem_range.mpr (by omega))
  obtain ⟨ha, hc, hle, hlt, _⟩ := good_spec _ _ _ hg
  simp only [Successive, succB, List.all_eq_true, Bool.not_eq_true', List.mem_range'_1]
  constructor
  · rintro ⟨_, _, _, hr⟩ m ⟨h1, h2⟩
    cases hm : isPrimeB m
    · rfl
    · exact absurd (isPrimeB_sound m hm) (hr m (by omega) (by omega))
  · intro hall
    refine ⟨ha, hc, by omega, ?_⟩
    intro r h1 h2 hp
    have := hall r ⟨by omega, by omega⟩
    rw [isPrimeB_complete r hp (by omega)] at this
    exact Bool.noConfusion this

theorem final : (List.range 501).all (fun k =>
    succB (B.getD k 0) (B.getD (k + 1) 0) == [0, 1, 5, 13].contains k) = true := by
  decide +kernel

theorem succ_cases (k : ℕ) (hk : k ≤ 500) (hs : Successive (b k) (b (k + 1))) :
    k = 0 ∨ k = 1 ∨ k = 5 ∨ k = 13 := by
  have h := List.all_eq_true.mp final k (List.mem_range.mpr (by omega))
  rw [(succ_iff k hk).mp hs] at h
  simpa using h

theorem B0 : B.getD 0 0 = 2 := by decide +kernel
theorem B1 : B.getD 1 0 = 3 := by decide +kernel
theorem B5 : B.getD 5 0 = 23 := by decide +kernel
theorem B13 : B.getD 13 0 = 113 := by decide +kernel

theorem S0 : succB (B.getD 0 0) (B.getD 1 0) = true := by decide +kernel
theorem S1 : succB (B.getD 1 0) (B.getD 2 0) = true := by decide +kernel
theorem S5 : succB (B.getD 5 0) (B.getD 6 0) = true := by decide +kernel
theorem S13 : succB (B.getD 13 0) (B.getD 14 0) = true := by decide +kernel

end OMA.AA093504

open OMA.S_oeis_a093504 OMA.AA093504 in
theorem OMA.solution : OMA.R_oeis_a093504_R1.H1 := by
  intro x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, rfl, hs⟩
    rw [b_eq k (by omega)]
    rcases succ_cases k hk hs with rfl | rfl | rfl | rfl
    · rw [B0]; simp
    · rw [B1]; simp
    · rw [B5]; simp
    · rw [B13]; simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by norm_num, by rw [b_eq 0 (by norm_num), B0], (succ_iff 0 (by norm_num)).mpr S0⟩
    · exact ⟨1, by norm_num, by rw [b_eq 1 (by norm_num), B1], (succ_iff 1 (by norm_num)).mpr S1⟩
    · exact ⟨5, by norm_num, by rw [b_eq 5 (by norm_num), B5], (succ_iff 5 (by norm_num)).mpr S5⟩
    · exact ⟨13, by norm_num, by rw [b_eq 13 (by norm_num), B13],
        (succ_iff 13 (by norm_num)).mpr S13⟩
