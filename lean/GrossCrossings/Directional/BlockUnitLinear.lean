import GrossCrossings.Directional.BlockUnitCRT

/-!
# One linear coordinate at every divisor of the determinant

The CRT vector gives a simultaneous congruence, a surjection and a unit
test over every divisor of the determinant. All representatives are
integers. No coefficient of the linear form needs to be a unit on its own.
-/

namespace GrossCrossings.Directional.BlockUnit

open GrossCrossings.Directional.ReturnArithmetic

variable {a b u i j d : ℤ}

theorem pairing_self (a b u i j : ℤ) : pairing a b u i j i j = form a b u i j := by
  unfold pairing form
  ring

theorem square_reduction (hd : d ∣ minor a b u) (i j x y : ℤ) :
    form a b u i j * form a b u x y ≡ pairing a b u i j x y ^ 2 [ZMOD d] := by
  rw [gram, Int.modEq_iff_dvd, sub_add_cancel_left]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left hd _)

theorem onto (hu : IsCoprime d (form a b u i j)) (n : ℤ) :
    ∃ x y : ℤ, pairing a b u i j x y ≡ n [ZMOD d] := by
  obtain ⟨c, f, h⟩ := hu
  refine ⟨f*n*i, f*n*j, ?_⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨c*n, ?_⟩
  rw [← pairing_self] at h
  unfold pairing at h ⊢
  linarith only [congrArg (fun k : ℤ => k*n) h]

theorem unit_iff (hd : d ∣ minor a b u) (hu : IsCoprime d (form a b u i j)) (x y : ℤ) :
    IsCoprime d (form a b u x y) ↔ IsCoprime d (pairing a b u i j x y) := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (square_reduction hd i j x y)
  constructor
  · intro hx
    obtain ⟨c, f, h⟩ := hu.mul_right hx
    refine ⟨c - f*t, f * pairing a b u i j x y, ?_⟩
    linarith only [h, congrArg (fun k : ℤ => f*k) ht]
  · intro hx
    have hc : IsCoprime d (pairing a b u i j x y ^ 2) := hx.pow_right
    obtain ⟨c, f, h⟩ := hc
    refine ⟨c + f*t, f * form a b u i j, ?_⟩
    linarith only [h, congrArg (fun k : ℤ => f*k) ht]

/-- Record both properties in the exact integer coefficients of the linear form. -/
def LinearTest (a b u i j d : ℤ) : Prop :=
  (∀ n : ℤ, ∃ x y : ℤ, (b*i-u*j)*x + (a*j-u*i)*y ≡ n [ZMOD d]) ∧
  (∀ x y : ℤ, IsCoprime d (form a b u x y) ↔
    IsCoprime d ((b*i-u*j)*x + (a*j-u*i)*y))

theorem linear_test (hd : d ∣ minor a b u) (hu : IsCoprime (minor a b u) (form a b u i j)) :
    LinearTest a b u i j d := by
  have hv := hu.of_isCoprime_of_dvd_left hd
  exact ⟨onto hv, unit_iff hd hv⟩

/-- The congruence d | f(v) forces the first-coordinate period gcd(d,f₂).
This proof uses surjectivity and works for composite moduli. -/
theorem first_period (h : LinearTest a b u i j d) {x y : ℤ}
    (hz : d ∣ pairing a b u i j x y) : (Int.gcd d (a*j-u*i) : ℤ) ∣ x := by
  obtain ⟨m, n, he⟩ := h.1 1
  have h₁ := (Int.gcd_dvd_left d (a*j-u*i)).trans (Int.modEq_iff_dvd.mp he)
  have h₂ := (Int.gcd_dvd_left d (a*j-u*i)).trans hz
  have h₃ := Int.gcd_dvd_right d (a*j-u*i)
  have hd := dvd_add (dvd_mul_of_dvd_left h₁ x) (dvd_mul_of_dvd_left h₂ m)
  have hh := dvd_add hd (dvd_mul_of_dvd_left h₃ (n*x-m*y))
  have hs : (1 - ((b*i-u*j)*m+(a*j-u*i)*n))*x + pairing a b u i j x y*m +
      (a*j-u*i)*(n*x-m*y) = x := by unfold pairing; ring
  rw [hs] at hh
  exact hh

end GrossCrossings.Directional.BlockUnit
