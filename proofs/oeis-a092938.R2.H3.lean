import OMAReductions.R_oeis_a092938_R2
import Mathlib.Tactic
-- Step oeis-a092938.R2.H3: hypothesis H3 of reduction oeis-a092938.R2
-- Credit: @ehsanmok
-- Every prime q with 3 < q <= 1000000 has a prime p <= 601 with 2 q - p prime. Kernel check over all n = 30 i + r
-- (r coprime to 30, i < 33792): gcd(n, product of primes below 1440) is a proper divisor of n, or a witness p in a fixed list of odd primes, with
-- 2 n - p prime because it is coprime to that product (completeness of the prime list checked by decide).

namespace OMA.Aoeis_a092938H3

/-- The primes below 1440. -/
def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439]

theorem PL_cover : (List.range 1440).all (fun x => PL.contains x || Nat.blt x 2 || PL.any (fun d => Nat.blt d x && Nat.beq (x % d) 0)) = true := by
  decide +kernel

theorem PL_two : PL.all (fun x => Nat.ble 2 x) = true := by decide +kernel

theorem PL_complete : ∀ x < 1440, x.Prime → x ∈ PL := by
  intro x hx hp
  have h := List.all_eq_true.mp PL_cover x (List.mem_range.mpr hx)
  simp only [Bool.or_eq_true, List.contains_iff_mem, Nat.blt_eq, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with (h | h) | ⟨d, hd, hdx, hmod⟩
  · exact h
  · exact absurd hp.two_le (by omega)
  · exfalso
    have hd2 : 2 ≤ d := by simpa using List.all_eq_true.mp PL_two d hd
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1 <;> omega

/-- Trial division, used only below 1440. -/
def tdiv (m : ℕ) : Bool := Nat.ble 2 m && Nat.blt m 2073600 && PL.all (fun d => Nat.blt m (d * d) || Nat.ble 1 (m % d) || Nat.beq m d)

theorem tdiv_sound (m : ℕ) (h : tdiv m = true) : m.Prime := by
  simp only [tdiv, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true] at h
  obtain ⟨⟨h2, hlt⟩, hall⟩ := h
  by_contra hp
  have hp1 : m ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hm : m.minFac < 1440 := by nlinarith
  have hmem := PL_complete _ hm hmp
  have hq := hall _ hmem
  simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hq
  rcases hq with (hq | hq) | hq
  · nlinarith
  · have := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m); omega
  · rw [← hq] at hmp; exact hp hmp

/-- The product of the primes below 1440. -/
def P : ℕ := 1403519010219287761549105830431220115755908413698112402748418880315884822596879293195353045690685174041492985799236753957781188402079980573316101102666807053847184258236821659375569589235746486543818085860902038788031602227174811136665087840096167533994647561557762306861914286029184373220260568165151582350802890385875943883713925628048069319405160692851470700004963624188234830031335295593981090598844125637247807533443311519141169288269353400525081573843336158246625830959364476287275278180827877943032585405737572786797481860243176192353446951602347780070789223688351904177520911765416241103624390

theorem P_eq : P = PL.prod := by decide +kernel

theorem dvd_P (d : ℕ) (hd : d ∈ PL) : d ∣ P := by
  rw [P_eq]; exact List.dvd_prod hd

/-- Primality below 1440 ^ 2: coprime to every prime below 1440, or trial division for small m. -/
def primeB (m : ℕ) : Bool := Nat.ble 2 m && Nat.blt m 2073600 && (Nat.beq (Nat.gcd m P) 1 || Nat.blt m 1440 && tdiv m)

theorem primeB_sound (m : ℕ) (h : primeB m = true) : m.Prime := by
  simp only [primeB, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨h2, hlt⟩, hg | ⟨_, ht⟩⟩ := h
  · by_contra hp
    have hp1 : m ≠ 1 := by omega
    have hmp := Nat.minFac_prime hp1
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have hm : m.minFac < 1440 := by nlinarith
    have hmem := PL_complete _ hm hmp
    have hdg := Nat.dvd_gcd (Nat.minFac_dvd m) (dvd_P _ hmem)
    rw [hg] at hdg
    exact hmp.ne_one (Nat.dvd_one.mp hdg)
  · exact tdiv_sound m ht

/-- The odd primes up to 601. -/
def P2 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601]

theorem P2_prime : P2.all primeB = true := by decide +kernel

/-- Either gcd(n, P) is a proper divisor of n, or a prime p < n with 2 n - p prime. -/
def test (n : ℕ) : Bool :=
  Nat.blt n 2 || (Nat.blt 1 (Nat.gcd n P) && Nat.blt (Nat.gcd n P) n) || P2.any (fun p => Nat.blt p n && primeB (2 * n - p))

theorem test_sound (n : ℕ) (hn : n.Prime) (h : test n = true) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (2 * n - p).Prime := by
  simp only [test, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with (h0 | ⟨h1, h2⟩) | ⟨p, hp, hpn, hpr⟩
  · exact absurd hn.two_le (by omega)
  · exfalso
    rcases (Nat.dvd_prime hn).mp (Nat.gcd_dvd_left n P) with h3 | h3 <;> omega
  · exact ⟨p, primeB_sound p (List.all_eq_true.mp P2_prime p hp), hpn, primeB_sound _ hpr⟩

/-- The residues mod 30 coprime to 30. -/
def R : List ℕ := [1, 7, 11, 13, 17, 19, 23, 29]

/-- Checks test on 30 i + r for r in R and the 2 ^ k indices i starting at s. -/
def chkB : ℕ → ℕ → Bool
  | 0, s => R.all (fun r => test (30 * s + r))
  | k + 1, s => chkB k s && chkB k (s + 2 ^ k)

theorem chkB_sound : ∀ (k s : ℕ), chkB k s = true → ∀ i, s ≤ i → i < s + 2 ^ k → ∀ r ∈ R, test (30 * i + r) = true := by
  intro k
  induction k with
  | zero =>
    intro s h i h1 h2
    simp only [pow_zero] at h2
    rw [show i = s by omega]
    simpa [chkB, List.all_eq_true] using h
  | succ k ih =>
    intro s h i h1 h2
    simp only [chkB, Bool.and_eq_true] at h
    rw [pow_succ] at h2
    by_cases hc : i < s + 2 ^ k
    · exact ih s h.1 i h1 hc
    · exact ih (s + 2 ^ k) h.2 i (by omega) (by omega)

theorem mod30 (n : ℕ) (hn : n.Prime) (h5 : 5 < n) : n % 30 ∈ R := by
  have h2 : ¬ 2 ∣ n := fun h => by rcases (Nat.dvd_prime hn).mp h with h | h <;> omega
  have h3 : ¬ 3 ∣ n := fun h => by rcases (Nat.dvd_prime hn).mp h with h | h <;> omega
  have h5' : ¬ 5 ∣ n := fun h => by rcases (Nat.dvd_prime hn).mp h with h | h <;> omega
  have h30 : n % 30 < 30 := Nat.mod_lt n (by norm_num)
  have hd := Nat.div_add_mod n 30
  simp only [R, List.mem_cons, List.not_mem_nil, or_false]
  interval_cases hr : n % 30 <;> omega

theorem c0 : chkB 10 0 = true := by
  decide +kernel

theorem c1 : chkB 10 1024 = true := by
  decide +kernel

theorem c2 : chkB 10 2048 = true := by
  decide +kernel

theorem c3 : chkB 10 3072 = true := by
  decide +kernel

theorem c4 : chkB 10 4096 = true := by
  decide +kernel

theorem c5 : chkB 10 5120 = true := by
  decide +kernel

theorem c6 : chkB 10 6144 = true := by
  decide +kernel

theorem c7 : chkB 10 7168 = true := by
  decide +kernel

theorem c8 : chkB 10 8192 = true := by
  decide +kernel

theorem c9 : chkB 10 9216 = true := by
  decide +kernel

theorem c10 : chkB 10 10240 = true := by
  decide +kernel

theorem c11 : chkB 10 11264 = true := by
  decide +kernel

theorem c12 : chkB 10 12288 = true := by
  decide +kernel

theorem c13 : chkB 10 13312 = true := by
  decide +kernel

theorem c14 : chkB 10 14336 = true := by
  decide +kernel

theorem c15 : chkB 10 15360 = true := by
  decide +kernel

theorem c16 : chkB 10 16384 = true := by
  decide +kernel

theorem c17 : chkB 10 17408 = true := by
  decide +kernel

theorem c18 : chkB 10 18432 = true := by
  decide +kernel

theorem c19 : chkB 10 19456 = true := by
  decide +kernel

theorem c20 : chkB 10 20480 = true := by
  decide +kernel

theorem c21 : chkB 10 21504 = true := by
  decide +kernel

theorem c22 : chkB 10 22528 = true := by
  decide +kernel

theorem c23 : chkB 10 23552 = true := by
  decide +kernel

theorem c24 : chkB 10 24576 = true := by
  decide +kernel

theorem c25 : chkB 10 25600 = true := by
  decide +kernel

theorem c26 : chkB 10 26624 = true := by
  decide +kernel

theorem c27 : chkB 10 27648 = true := by
  decide +kernel

theorem c28 : chkB 10 28672 = true := by
  decide +kernel

theorem c29 : chkB 10 29696 = true := by
  decide +kernel

theorem c30 : chkB 10 30720 = true := by
  decide +kernel

theorem c31 : chkB 10 31744 = true := by
  decide +kernel

theorem c32 : chkB 10 32768 = true := by
  decide +kernel

end OMA.Aoeis_a092938H3

open OMA.Aoeis_a092938H3 in
theorem OMA.solution : OMA.R_oeis_a092938_R2.H3 := by
  intro q hq h3 hq1
  by_cases h5 : q = 5
  · subst h5
    exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  have h4 : q ≠ 4 := by
    rintro rfl
    norm_num at hq
  have h6 : 5 < q := by omega
  have hR := mod30 q hq h6
  apply test_sound q hq
  have hq30 : q = 30 * (q / 30) + q % 30 := (Nat.div_add_mod q 30).symm
  rw [hq30]
  by_cases h0 : q / 30 < 1024
  · exact chkB_sound 10 0 c0 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h1 : q / 30 < 2048
  · exact chkB_sound 10 1024 c1 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h2 : q / 30 < 3072
  · exact chkB_sound 10 2048 c2 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h3 : q / 30 < 4096
  · exact chkB_sound 10 3072 c3 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h4 : q / 30 < 5120
  · exact chkB_sound 10 4096 c4 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h5 : q / 30 < 6144
  · exact chkB_sound 10 5120 c5 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h6 : q / 30 < 7168
  · exact chkB_sound 10 6144 c6 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h7 : q / 30 < 8192
  · exact chkB_sound 10 7168 c7 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h8 : q / 30 < 9216
  · exact chkB_sound 10 8192 c8 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h9 : q / 30 < 10240
  · exact chkB_sound 10 9216 c9 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h10 : q / 30 < 11264
  · exact chkB_sound 10 10240 c10 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h11 : q / 30 < 12288
  · exact chkB_sound 10 11264 c11 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h12 : q / 30 < 13312
  · exact chkB_sound 10 12288 c12 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h13 : q / 30 < 14336
  · exact chkB_sound 10 13312 c13 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h14 : q / 30 < 15360
  · exact chkB_sound 10 14336 c14 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h15 : q / 30 < 16384
  · exact chkB_sound 10 15360 c15 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h16 : q / 30 < 17408
  · exact chkB_sound 10 16384 c16 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h17 : q / 30 < 18432
  · exact chkB_sound 10 17408 c17 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h18 : q / 30 < 19456
  · exact chkB_sound 10 18432 c18 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h19 : q / 30 < 20480
  · exact chkB_sound 10 19456 c19 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h20 : q / 30 < 21504
  · exact chkB_sound 10 20480 c20 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h21 : q / 30 < 22528
  · exact chkB_sound 10 21504 c21 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h22 : q / 30 < 23552
  · exact chkB_sound 10 22528 c22 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h23 : q / 30 < 24576
  · exact chkB_sound 10 23552 c23 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h24 : q / 30 < 25600
  · exact chkB_sound 10 24576 c24 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h25 : q / 30 < 26624
  · exact chkB_sound 10 25600 c25 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h26 : q / 30 < 27648
  · exact chkB_sound 10 26624 c26 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h27 : q / 30 < 28672
  · exact chkB_sound 10 27648 c27 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h28 : q / 30 < 29696
  · exact chkB_sound 10 28672 c28 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h29 : q / 30 < 30720
  · exact chkB_sound 10 29696 c29 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h30 : q / 30 < 31744
  · exact chkB_sound 10 30720 c30 (q / 30) (by omega) (by norm_num; omega) _ hR
  by_cases h31 : q / 30 < 32768
  · exact chkB_sound 10 31744 c31 (q / 30) (by omega) (by norm_num; omega) _ hR
  exact chkB_sound 10 32768 c32 (q / 30) (by omega) (by norm_num; omega) _ hR

