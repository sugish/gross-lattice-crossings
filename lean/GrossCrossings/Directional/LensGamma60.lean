import GrossCrossings.Directional.LensGammaStep60
import GrossCrossings.Directional.LensGammaUpper60
import GrossCrossings.Directional.LensGammaLower60
import GrossCrossings.Directional.LensGammaExponent60
import GrossCrossings.Directional.LensGammaPow60
import GrossCrossings.Directional.LensDeltaDiv60
import GrossCrossings.Directional.DigitExclusion60

/-! # A congruence criterion for both branches of the digit threshold

Each discarded candidate has a smaller nonnegative representative a.
The inequality a < Z is strict, even for the zero representative.
-/

namespace GrossCrossings.Directional.LensGamma60

open LensOpt46 LensData46

theorem modulus_gt {p : ℕ} (hp : p.Prime) (δ a : ℕ) :
    a < p ^ G p δ a := by
  apply lt_modulus hp.two_le
  unfold G
  exact le_trans (Nat.add_le_add_right (Nat.le_add_right 1 δ) _) (Nat.le_add_right _ _)

/-- Distinct forbidden residue classes intersect only by nesting.
The smaller representative determines the larger class. -/
theorem nested {p δ a b Z : ℕ} (hp : p.Prime) (hab : a < b) (hb : b < Z)
    (haZ : p ^ G p δ a ∣ Z-a) (hbZ : p ^ G p δ b ∣ Z-b) :
    G p δ a < G p δ b ∧ p ^ G p δ a ∣ b-a := by
  have hl := DigitExclusion60.exponent_lt hp.two_le hab (modulus_gt hp δ b) haZ hbZ hb.le
  have h := Nat.dvd_sub haZ (dvd_trans (pow_dvd_pow p hl.le) hbZ)
  exact ⟨hl, by rwa [show Z-a-(Z-b) = b-a by omega] at h⟩

/-- Exact rejection of either candidate exponent. -/
theorem rejected_iff {p r δ : ℕ} (hp : p.Prime) (hd : δ ≤ 1) :
    K p (r + e p r + δ) ≠ r ↔
      ∃ a < (p-1)*r, p ^ G p δ a ∣ (p-1)*r - a := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 := hp.two_le
  have hw : 0 < p-1 := by omega
  rw [earlier_iff hp hd]
  constructor
  · rintro ⟨j, hj, hjr, hit⟩
    have ht := Nat.mul_le_mul_left (p-1) hjr
    obtain ⟨a, ha, bound⟩ := upper_window hp ht (Nat.mul_pos hw hj)
    have haz := lt_of_lt_of_le ha ht
    refine ⟨a, haz, (padicValNat_dvd_iff_le (p := p) (Nat.sub_ne_zero_of_lt haz)).mpr ?_⟩
    obtain ⟨hj₀, hdiv⟩ := LensDelta60.complementary_div hw ha
    have hv := val_floor hp ((p-1)*j - 1 - a)
    have hg := exponent_add hp δ a
    omega
  · rintro ⟨a, ha, dvd⟩
    have hv := (padicValNat_dvd_iff_le (p := p) (Nat.sub_ne_zero_of_lt ha)).mp dvd
    have hl := lt_of_lt_of_le (modulus_gt hp δ a) (Nat.pow_le_pow_right hp.pos hv)
    have hjr := (LensDelta60.complementary_div hw ha).1
    have ht := Nat.mul_le_mul_left (p-1) hjr
    have hat : a < (p-1)*(1+a/(p-1)) := by
      rw [Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul hw).mp (by omega)
    have bound := lower_window hp ht hat hl
    have hg := exponent_add hp δ a
    exact ⟨1+a/(p-1), by omega, hjr, by omega⟩

/-- The surviving candidate has exactly the proposed branch. -/
theorem selected_iff {p r δ : ℕ} (hp : p.Prime) (hd : δ ≤ 1) :
    (K p (r + e p r + δ) = r ∧ gamma p (r + e p r + δ) = δ) ↔
      ∀ a < (p-1)*r, ¬ p ^ G p δ a ∣ (p-1)*r - a := by
  constructor
  · rintro ⟨h, -⟩ a ha hdvd
    exact (rejected_iff hp hd).mpr ⟨a, ha, hdvd⟩ h
  · intro h
    have hk : K p (r + e p r + δ) = r := by
      by_contra hn
      obtain ⟨a, ha, hdvd⟩ := (rejected_iff hp hd).mp hn
      exact h a ha hdvd
    exact ⟨hk, by unfold gamma; rw [hk]; omega⟩

#print axioms nested
#print axioms rejected_iff
#print axioms selected_iff

end GrossCrossings.Directional.LensGamma60
