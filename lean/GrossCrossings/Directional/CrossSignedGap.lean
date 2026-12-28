import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed reciprocal phases across reduced denominators

This file verifies the additive part of (C2), signed reciprocity in (C3),
and the invariance under changing a lifted norm. A congruence of numerators
is used throughout, with no choice of complex logarithms. The character
factors and analytic estimates in `paper/gross-minima/cross-v20.md` are
separate arguments.
-/

namespace GrossCrossings.Directional.CrossSignedGap

variable {g r s t j j' J J' H x y M M' : ℤ}

private theorem combine {a b z : ℤ} (hc : IsCoprime a b)
    (ha : a ∣ z) (hb : b ∣ z) : a * b ∣ z := by
  obtain ⟨u, v, huv⟩ := hc
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  refine ⟨u * n + v * m, ?_⟩
  linarith only [congrArg (fun w => z * w) huv, congrArg (fun w => v * b * w) hm,
    congrArg (fun w => u * a * w) hn]

/-- Split the inverse of j at modulus gr. The inverse x is that of jr
modulo g. The parameter s is allowed to be negative for the second term. -/
private theorem split_inverse (hc : IsCoprime g r)
    (hj : j * J ≡ 1 [ZMOD g * r]) (hx : j * r * x ≡ 1 [ZMOD g])
    (hg : j * s ≡ t [ZMOD r]) (hh : g * t * H ≡ 1 [ZMOD r]) :
    J ≡ s * g * H + x * r [ZMOD g * r] := by
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp hj
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp hx
  obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp hg
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hh
  symm
  rw [Int.modEq_iff_dvd]
  apply combine hc
  · refine ⟨J*v - s*H - r^2*u*x, ?_⟩
    linarith only [congrArg (fun a => J * a) hv, congrArg (fun a => r * x * a) hu]
  · refine ⟨J*(z+w*g*H) - g^2*u*s*H - x, ?_⟩
    linarith only [congrArg (fun a => J * a) hz, congrArg (fun a => J * g * H * a) hw,
      congrArg (fun a => s * g * H * a) hu]

/-- After taking the complex conjugate on the second frequency, the two
large reciprocal numerators add. The gap can be changed by a multiple
of grs after removal of its common factor g. No inverse of t modulo g
is needed. In the notation of the note x = 1/(jr), y = 1/(j's) mod g. -/
theorem reciprocal_pair (hgr : IsCoprime g r) (hgs : IsCoprime g s)
    (hj : j * J ≡ 1 [ZMOD g * r]) (hj' : j' * J' ≡ 1 [ZMOD g * s])
    (hx : j * r * x ≡ 1 [ZMOD g]) (hy : j' * s * y ≡ 1 [ZMOD g])
    (hgap : j * s - j' * r ≡ t [ZMOD g * r * s])
    (hh : g * t * H ≡ 1 [ZMOD r * s]) (M M' : ℤ) :
    -M * J * (g*s) + M' * J' * (g*r) ≡
      -(M*s^2 + M'*r^2)*H*g^2 + (-M*x + M'*y)*g*r*s
        [ZMOD (g*r)*(g*s)] := by
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp hgap
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp hh
  have h₁ : j * s ≡ t [ZMOD r] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨g*s*u-j', ?_⟩
    linarith only [hu]
  have h₂ : j' * (-r) ≡ t [ZMOD s] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨g*r*u+j, ?_⟩
    linarith only [hu]
  have h₃ : g * t * H ≡ 1 [ZMOD r] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨s*v, by linarith only [hv]⟩
  have h₄ : g * t * H ≡ 1 [ZMOD s] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨r*v, by linarith only [hv]⟩
  obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp (split_inverse hgr hj hx h₁ h₃)
  obtain ⟨b, hb⟩ := Int.modEq_iff_dvd.mp (split_inverse hgs hj' hy h₂ h₄)
  rw [Int.modEq_iff_dvd]
  refine ⟨-M*a + M'*b, ?_⟩
  linarith only [congrArg (fun z => M*g*s*z) ha, congrArg (fun z => M'*g*r*z) hb]

/-- Clearing the signed denominator h*c in (C3). This works equally for
negative h and retains the real correction -L/(hc). -/
theorem signed_reciprocity {c h A B : ℤ} (hh : h * A ≡ 1 [ZMOD c])
    (hc : c * B ≡ 1 [ZMOD h]) (L : ℤ) :
    -L * A * h ≡ L * B * c - L [ZMOD c * h] := by
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp hh
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp hc
  have cop : IsCoprime c h := ⟨u, A, by linarith only [hu]⟩
  rw [Int.modEq_iff_dvd]
  apply combine cop
  · refine ⟨L * (B - u), ?_⟩
    linarith only [congrArg (fun z => L * z) hu]
  · refine ⟨L * (A - v), ?_⟩
    linarith only [congrArg (fun z => L * z) hv]

/-- Shift each integral representative independently. -/
theorem lift_invariance (M M' g r s a b : ℤ) :
    (M + a*g*r)*s^2 + (M' + b*g*s)*r^2 ≡ M*s^2 + M'*r^2 [ZMOD r*s] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-g*(a*s+b*r), by ring⟩

end GrossCrossings.Directional.CrossSignedGap
