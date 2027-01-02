import GrossCrossings.Directional.LensSquareData55

/-! # The divided binomial row is supported on multiples of p

The multiplicative identity for a marked element retains both factors
of p when the index is coprime to p. Dividing out one leaves the other.
-/

namespace GrossCrossings.Directional.LensSquare55

theorem choose_square_dvd {p : ℕ} (hp : p.Prime) (n : ℕ) (h : ¬ p ∣ n) :
    p^2 ∣ (p^2).choose n := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun hz => h (hz ▸ dvd_zero p)
  have he := Nat.add_one_mul_choose_eq (p^2-1) (n-1)
  rw [Nat.sub_add_cancel (show 1 ≤ p^2 from pow_pos hp.pos 2),Nat.sub_add_cancel hn] at he
  have hd : p^2 ∣ (p^2).choose n * n := he ▸ dvd_mul_of_dvd_left (dvd_refl _) _
  exact ((hp.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_right hd

theorem d_zero {p : ℕ} (hp : p.Prime) (n : ℕ) (h : ¬ p ∣ n) : (d p n : ZMod p) = 0 := by
  obtain ⟨k,hk⟩ := choose_square_dvd hp n h
  have he : (p^2).choose n / p = p*k := by
    rw [hk,pow_two,mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
  simp [d,he]

#print axioms choose_square_dvd
#print axioms d_zero

end GrossCrossings.Directional.LensSquare55
