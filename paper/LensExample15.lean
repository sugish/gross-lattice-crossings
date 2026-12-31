import GrossCrossings.Directional.LensSampleMap31
import GrossCrossings.Directional.LensWindow35

open GrossCrossings.Directional LensWindow35 LensProfile31

set_option maxRecDepth 5000
set_option maxHeartbeats 700000

theorem jump171875 (G : Geometry 15 2 171875) :
    T 15 (171875 - 1) + ((2*2+2 : ℕ) : ℕ∞) ≤ T 15 171875 := by
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have hf : (15 : ℕ).factorization = (3 : ℕ).factorization + (5 : ℕ).factorization :=
    Nat.factorization_mul h3.ne_zero h5.ne_zero
  have hf3 : (15 : ℕ).factorization 3 = 1 := by simp [hf, h3.factorization, h5.factorization]
  have hf5 : (15 : ℕ).factorization 5 = 1 := by simp [hf, h3.factorization, h5.factorization]
  apply gap (p := 5) (by decide) (by exact ⟨7, rfl⟩) (by decide) (by decide) G
    (Nat.mem_primeFactors.mpr ⟨h5, by decide, by decide⟩)
  · intro i
    by_cases hi : i < 8
    · interval_cases i <;> decide
    · have h : 171875 < 5 ^ i := lt_of_lt_of_le (show 171875 < 5^8 by decide)
        (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.div_eq_of_lt h]
      decide
  · rw [hf5]
    decide
  · intro l hl hne
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hl
    have hl3 := (hp.dvd_mul.mp (show l ∣ 3*5 from hd)).resolve_right
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp h5).mp h))
    have heq := (Nat.prime_dvd_prime_iff_eq hp h3).mp hl3
    subst l
    rw [hf3]
    refine ⟨⟨2,4,{8,9,10}, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩⟩
    intro i hi
    simp at hi
    rcases hi with rfl | rfl | rfl <;> decide
#print axioms jump171875

theorem next171875 : T 15 171875 = ((687501 : ℕ) : ℕ∞) := by
  have ho : Odd 15 := ⟨7, rfl⟩
  have hsmall : ∀ i : ℕ, (171875 / 5^i) % 5 ≤ (5-1)/2 := by
    intro i
    by_cases hi : i < 8
    · interval_cases i <;> decide
    · have h : 171875 < 5 ^ i := lt_of_lt_of_le (show 171875 < 5^8 by decide)
        (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.div_eq_of_lt h]
      decide
  apply le_antisymm
  · exact LensDiffPlan31.from_difference_odd (by decide : 1 < 15) ho
      (by decide : 171875+1 < 2*171875+1) (LensSampleMap31.difference 15 171875)
  · have hn : ¬15 ∣ (2*171875).choose 171875 := fun h =>
      LensNoCarry35.not_dvd_choose (by decide : Nat.Prime 5) ⟨2,rfl⟩ hsmall
        ((by decide : 5 ∣ 15).trans h)
    exact LensLower32.farber_grant_cyclic ho 171875 171875 le_rfl hn

theorem prev171875 (G : Geometry 15 2 171875) :
    T 15 171874 ≤ ((687495 : ℕ) : ℕ∞) := by
  have h := jump171875 G
  rw [next171875, add_comm] at h
  apply (ENat.add_le_add_iff_left (ENat.natCast_ne_top 6)).mp
  rw [← Nat.cast_add]
  exact h
#print axioms next171875
#print axioms prev171875
