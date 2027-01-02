import GrossCrossings.Directional.LensOpt46

/-! # Valuations at a peak and on its left

The smaller of the valuations of two distinct positive offsets is
bounded by the valuation of their distance. To the left of a peak
whose prime power exceeds the whole left interval we also have the
reverse bound.
-/

namespace GrossCrossings.Directional.LensGamma60

theorem peak_bound {p Z a b : ℕ} (hp : p.Prime) (ha : a < Z) (hb : b < Z)
    (hne : b ≠ a) (h : padicValNat p (Z-b) ≤ padicValNat p (Z-a)) :
    padicValNat p (Z-b) ≤ padicValNat p (a-b+(b-a)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have da := (padicValNat_dvd_iff_le (p := p) (show Z-a ≠ 0 by omega)).mpr h
  have db : p ^ padicValNat p (Z-b) ∣ Z-b :=
    (padicValNat_dvd_iff_le (p := p) (show Z-b ≠ 0 by omega)).mpr le_rfl
  apply (padicValNat_dvd_iff_le (p := p) (show a-b+(b-a) ≠ 0 by omega)).mp
  rw [show a-b = (Z-b)-(Z-a) by omega, show b-a = (Z-a)-(Z-b) by omega]
  exact dvd_add (Nat.dvd_sub db da) (Nat.dvd_sub da db)

theorem left_bound {p Z a b : ℕ} (hp : p.Prime) (ha : a < Z) (hb : b < a)
    (h : a < p ^ padicValNat p (Z-a)) :
    padicValNat p (a-b) ≤ padicValNat p (Z-b) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have dab : p ^ padicValNat p (a-b) ∣ a-b :=
    (padicValNat_dvd_iff_le (p := p) (show a-b ≠ 0 by omega)).mpr le_rfl
  have hle : padicValNat p (a-b) ≤ padicValNat p (Z-a) :=
    (Nat.pow_le_pow_iff_right hp.one_lt).mp
      ((Nat.le_of_dvd (show 0 < a-b by omega) dab).trans
        ((Nat.sub_le a b).trans h.le))
  have da := (padicValNat_dvd_iff_le (p := p) (show Z-a ≠ 0 by omega)).mpr hle
  apply (padicValNat_dvd_iff_le (p := p) (show Z-b ≠ 0 by omega)).mp
  rw [show Z-b = (Z-a)+(a-b) by omega]
  exact dvd_add da dab

#print axioms peak_bound
#print axioms left_bound

end GrossCrossings.Directional.LensGamma60
