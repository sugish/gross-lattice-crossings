import GrossCrossings.Directional.LensAdvanceSelected54

/-! # The binomial prefactor at the square endpoint -/

namespace GrossCrossings.Directional.LensSquare55

/-- Every positive power visible at Q = k = p² has zero prefactor. -/
theorem choose_zero {p : ℕ} (hp : p.Prime) (a i : ℕ) (ha : 1 ≤ a)
    (hi : i+(p-1)*a ≤ p^2-1) : ((p^2).choose a : ZMod p) = 0 := by
  have hle : a ≤ (p-1)*a := Nat.le_mul_of_pos_left a (Nat.sub_pos_of_lt hp.one_lt)
  have hlt : a < p^2 := by omega
  have he := LensStop53.choose_shift (r := 0) hp (dvd_refl (p^2)) hlt
  rw [Nat.add_zero, Nat.choose_eq_zero_of_lt ha, Nat.cast_zero] at he
  exact he

#print axioms choose_zero

end GrossCrossings.Directional.LensSquare55
