import OMAReductions.R_Erdos203_erdos_203_R2
import Mathlib.Tactic

-- Step Erdos203.erdos_203.R2.H2: hypothesis H2 of reduction Erdos203.erdos_203.R2
-- Credit: @ehsanmok
theorem OMA.solution : OMA.R_Erdos203_erdos_203_R2.H2 := by
  intro D n p alpha beta r hD hp hp6 hinj hr
  classical
  have cop6 : ∀ i, Nat.Coprime (p i) 6 := fun i => (Nat.Prime.coprime_iff_not_dvd (hp i)).mpr (hp6 i)
  let s : Option (Fin n) → ℕ := fun o => o.elim 6 p
  let a : Option (Fin n) → ℕ := fun o => o.elim 1 r
  have hs : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), s o ≠ 0 := by
    intro o _
    cases o with
    | none => simp [s]
    | some i => exact (hp i).ne_zero
  have pp : Set.Pairwise ((Finset.univ : Finset (Option (Fin n))) : Set (Option (Fin n)))
      (Function.onFun Nat.Coprime s) := by
    intro o _ o' _ hne
    cases o with
    | none =>
      cases o' with
      | none => exact absurd rfl hne
      | some j => exact (cop6 j).symm
    | some i =>
      cases o' with
      | none => exact cop6 i
      | some j =>
        have hij : i ≠ j := fun h => hne (by rw [h])
        exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hij (hinj h))
  obtain ⟨m0, hm0⟩ := Nat.chineseRemainderOfFinset a s Finset.univ hs pp
  let L : ℕ := ∏ o : Option (Fin n), s o
  have hLpos : 0 < L := Finset.prod_pos (fun o _ => Nat.pos_of_ne_zero (hs o (Finset.mem_univ o)))
  let B : ℕ := ∑ i, p i + 5
  have hB : B ≤ m0 + L * B := by
    have h2 : B ≤ L * B := Nat.le_mul_of_pos_left B hLpos
    omega
  have hmod : ∀ o, m0 + L * B ≡ a o [MOD s o] := by
    intro o
    have hd : s o ∣ L * B := Dvd.dvd.mul_right (Finset.dvd_prod_of_mem s (Finset.mem_univ _)) B
    have := Nat.ModEq.add_left m0 ((Nat.modEq_zero_iff_dvd).mpr hd)
    simp only [add_zero] at this
    exact this.trans (hm0 o (Finset.mem_univ _))
  refine ⟨m0 + L * B, ?_, ?_, ?_, ?_⟩
  · have : 5 ≤ B := by simp only [B]; omega
    omega
  · have h1' : (m0 + L * B) % 6 = 1 := hmod none
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h1']
    rfl
  · intro i
    have h1 : p i ≤ ∑ j, p j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (p j)) (Finset.mem_univ i)
    have h3 : m0 + L * B ≤ (m0 + L * B) ^ D := Nat.le_self_pow (by omega) _
    have : B = ∑ j, p j + 5 := rfl
    omega
  · intro i
    have h1 : m0 + L * B ≡ r i [MOD p i] := hmod (some i)
    have h2 : 2 ^ alpha i * 3 ^ beta i * (m0 + L * B) ^ D + 1 ≡
        2 ^ alpha i * 3 ^ beta i * r i ^ D + 1 [MOD p i] :=
      Nat.ModEq.add_right 1 (Nat.ModEq.mul_left _ (Nat.ModEq.pow D h1))
    exact (Nat.modEq_zero_iff_dvd.mp (h2.trans (Nat.modEq_zero_iff_dvd.mpr (hr i))))

