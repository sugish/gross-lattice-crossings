import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Additive reciprocity for a pair of quadratic return phases

Write E for D' and k for j'. The signed gap h = jE - kD is kept
throughout. The exponential has positive sign. We multiply the phase
from (8) at the full denominator D by the conjugate at E.
-/

namespace GrossCrossings.Directional.ReciprocalGap

variable {D E h j k a b t s : ℤ}

/-- Move the inverse of 2j modulo D to the inverse of D modulo 2h.
The inverse witnesses are enough, without any squarefreeness assumptions. -/
theorem step (gap : h = j*E-k*D) (ha : D ∣ 2*j*a-1) (ht : 2*h ∣ D*t-1) :
    2*h*D ∣ 2*h*a-E+D*E*t := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := ht
  have hc : IsCoprime (2*h) D := ⟨-v,t,by linear_combination hv⟩
  apply hc.mul_dvd
  · exact ⟨a+E*v,by linear_combination E * hv⟩
  · exact ⟨E*u-2*k*a+E*t,by linear_combination 2*a * gap + E * hu⟩

/-- The signed integer identity behind the small-modulus character.
The two short numerators add because the second phase is conjugated. -/
theorem integer_pair (gap : h = j*E-k*D)
    (ha : D ∣ 2*j*a-1) (hb : E ∣ 2*k*b-1)
    (ht : 2*h ∣ D*t-1) (hs : 2*h ∣ E*s-1) (m n : ℤ) :
    ∃ z : ℤ, 2*h*(-m*a*E+n*b*D) =
      D*E*(m*E*t+n*D*s) - (m*E^2+n*D^2) + 2*h*D*E*z := by
  obtain ⟨u,hu⟩ := step gap ha ht
  have gap' : h = (-k)*D-(-j)*E := by rw [gap]; ring
  have hb' : E ∣ 2*(-k)*(-b)-1 := by rw [show 2*(-k)*(-b)=2*k*b by ring]; exact hb
  obtain ⟨v,hv⟩ := step gap' hb' hs
  exact ⟨-m*u-n*v,by linear_combination -m*E * hu - n*D * hv⟩

end GrossCrossings.Directional.ReciprocalGap
