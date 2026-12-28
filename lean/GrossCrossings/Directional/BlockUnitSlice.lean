import GrossCrossings.Directional.BlockUnitLinear

/-!
# Exact coordinate periods of the kernel

For fixed first coordinate the second coordinate lies either in one
residue class or in the empty set. We explicitly distinguish these
cases before any estimate for the resulting lattice-point count.
-/

namespace GrossCrossings.Directional.BlockUnit

open GrossCrossings.Directional.ReturnArithmetic

variable {a b u i j d x y : ℤ}

theorem exists_second_iff (h : LinearTest a b u i j d) (x : ℤ) :
    (∃ y : ℤ, d ∣ pairing a b u i j x y) ↔ (Int.gcd d (a*j-u*i) : ℤ) ∣ x := by
  constructor
  · rintro ⟨y, hy⟩
    exact first_period h hy
  · rintro ⟨k, rfl⟩
    refine ⟨-(b*i-u*j) * Int.gcdB d (a*j-u*i) * k, (b*i-u*j)*Int.gcdA d (a*j-u*i)*k, ?_⟩
    unfold pairing
    rw [Int.gcd_eq_gcd_ab]
    ring

theorem second_iff (hd : 0 < d) (hy : d ∣ pairing a b u i j x y) (z : ℤ) :
    d ∣ pairing a b u i j x z ↔ z ≡ y [ZMOD d / (Int.gcd d (a*j-u*i) : ℤ)] := by
  constructor
  · intro hz
    apply Int.ModEq.cancel_right_div_gcd (c := a*j-u*i) hd
    rw [Int.modEq_iff_dvd, show y*(a*j-u*i)-z*(a*j-u*i) =
      pairing a b u i j x y - pairing a b u i j x z by unfold pairing; ring]
    exact dvd_sub hy hz
  · intro hz
    have h := mul_dvd_mul (Int.gcd_dvd_right d (a*j-u*i)) (Int.modEq_iff_dvd.mp hz)
    rw [Int.mul_ediv_cancel' (Int.gcd_dvd_left d (a*j-u*i))] at h
    rw [show pairing a b u i j x z = pairing a b u i j x y - (a*j-u*i)*(y-z) by
      unfold pairing; ring]
    exact dvd_sub hy h

/-- At an odd modulus, imposing one prescribed parity doubles the period. -/
theorem parity_period {m v w : ℤ} (hm : Odd m) :
    v ≡ w [ZMOD 2*m] ↔ v ≡ w [ZMOD 2] ∧ v ≡ w [ZMOD m] := by
  obtain ⟨k, hk⟩ := hm
  have hc : IsCoprime 2 m := ⟨-k, 1, by linarith⟩
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  constructor
  · exact fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩
  exact fun h => hc.mul_dvd h.1 h.2

/-- The parity cut always leaves exactly one class modulo twice the modulus. -/
theorem parity_residue {m : ℤ} (hm : Odd m) (v y : ℤ) :
    ∃ w : ℤ, ∀ z : ℤ, (z ≡ v [ZMOD 2] ∧ z ≡ y [ZMOD m]) ↔ z ≡ w [ZMOD 2*m] := by
  let w := v*m + y*(1-m)
  have hv : w ≡ v [ZMOD 2] := by
    obtain ⟨k, hk⟩ := hm
    rw [Int.modEq_iff_dvd]
    refine ⟨k*(y-v), ?_⟩
    unfold w
    rw [hk]
    ring
  have hy : w ≡ y [ZMOD m] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨y-v, by unfold w; ring⟩
  refine ⟨w, fun z => ?_⟩
  rw [parity_period hm]
  exact ⟨fun h => ⟨h.1.trans hv.symm, h.2.trans hy.symm⟩,
    fun h => ⟨h.1.trans hv, h.2.trans hy⟩⟩

end GrossCrossings.Directional.BlockUnit
