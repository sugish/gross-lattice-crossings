import GrossCrossings.Directional.ReciprocalGap
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.FieldSimp

/-!
# Exact compression to a character of modulus twice the absolute gap

All phases use the positive standard additive character. Its argument
in the left-hand phase is negative as in (8) of return-v19.md. Only
the second phase is conjugated. The small modulus is always positive,
and its numerator carries the sign of h. The continuous exponential
retains the signed h in its denominator.
-/

namespace GrossCrossings.Directional.ReciprocalGap

open scoped ComplexConjugate

noncomputable section

def phase (D : ℕ) [NeZero D] (j m : ℤ) : ℂ :=
  ZMod.stdAddChar (-(m : ZMod D) * (2 * (j : ZMod D))⁻¹)

def shortPhase (h : ℤ) [NeZero (2*h.natAbs)] (D E m n : ℤ) : ℂ :=
  ZMod.stdAddChar ((h.sign : ZMod (2*h.natAbs)) *
    (((m*E : ℤ) : ZMod (2*h.natAbs)) * (D : ZMod (2*h.natAbs))⁻¹ +
      ((n*D : ℤ) : ZMod (2*h.natAbs)) * (E : ZMod (2*h.natAbs))⁻¹))

def correction (h D E m n : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (-(m*E^2+n*D^2 : ℤ)) / (2*(h : ℂ)*D*E))

private theorem inv_cast (D : ℕ) {a b : ℤ} (h : (D:ℤ) ∣ a*b - 1) :
    (a : ZMod D)⁻¹ = (b : ZMod D) := by
  apply ZMod.inv_eq_of_mul_eq_one
  have he := (ZMod.intCast_eq_intCast_iff 1 (a*b) D).mpr (Int.modEq_iff_dvd.mpr h)
  simpa only [Int.cast_one,Int.cast_mul] using he.symm

variable {D E : ℕ} [NeZero D] [NeZero E] {h : ℤ} [NeZero (2*h.natAbs)]
  {j k a b t s : ℤ}

private theorem phase_exp (ha : (D:ℤ) ∣ 2*j*a - 1) (m : ℤ) :
    phase D j m = Complex.exp (2 * Real.pi * Complex.I * ((-m*a : ℤ) : ℂ) / D) := by
  have he := inv_cast D ha
  push_cast at he
  rw [phase,he,← ZMod.stdAddChar_coe]
  push_cast
  rfl

omit [NeZero (2*h.natAbs)] in
private theorem short_inv {u v : ℤ} (hv : 2*h ∣ u*v-1) :
    (u : ZMod (2*h.natAbs))⁻¹ = v := by
  apply inv_cast
  rw [show ((2*h.natAbs : ℕ) : ℤ) = |2*h| by
    rw [← Int.natCast_natAbs, Int.natAbs_mul]; norm_num]
  exact (abs_dvd _ _).mpr hv

omit [NeZero D] [NeZero E] in
private theorem short_exp (ht : 2*h ∣ (D:ℤ)*t-1) (hs : 2*h ∣ (E:ℤ)*s-1)
    (m n : ℤ) :
    shortPhase h D E m n =
      Complex.exp (2 * Real.pi * Complex.I * ((m*E*t+n*D*s : ℤ) : ℂ) / (2*(h : ℂ))) := by
  let N := 2*h.natAbs
  let w : ℤ := m*E*t+n*D*s
  have hc : shortPhase h D E m n = ZMod.stdAddChar ((h.sign*w : ℤ) : ZMod N) := by
    rw [shortPhase, short_inv ht, short_inv hs]
    unfold w N
    push_cast
    rfl
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne (2*h.natAbs))
  have hh : h ≠ 0 := Int.natAbs_ne_zero.mp (right_ne_zero_of_mul (NeZero.ne (2*h.natAbs)))
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have hr : (N : ℂ) = 2 * (h.sign : ℂ) * h := by
    unfold N
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, ← Int.cast_mul, Int.sign_mul_self,
      Int.cast_natCast]
  rw [hc, ZMod.stdAddChar_coe,Int.cast_mul]
  congr 1
  field_simp
  rw [hr]
  unfold w
  ring

private theorem divided (W A B D E h m n t s z : ℂ)
    (hD : D ≠ 0) (hE : E ≠ 0) (hh : h ≠ 0)
    (he : 2*h*(-m*A*E+n*B*D) =
      D*E*(m*E*t+n*D*s) - (m*E^2+n*D^2) + 2*h*D*E*z) :
    W*(-m*A)/D + W*(n*B)/E =
      W*(m*E*t+n*D*s)/(2*h) + W*(-(m*E^2+n*D^2))/(2*h*D*E) + z*W := by
  field_simp
  linear_combination W * he

/-- Character identity from arbitrary integer representatives of the four inverses. -/
theorem paired_of_inverses (gap : h = j*E-k*D)
    (ha : (D:ℤ) ∣ 2*j*a-1) (hb : (E:ℤ) ∣ 2*k*b-1)
    (ht : 2*h ∣ (D:ℤ)*t-1) (hs : 2*h ∣ (E:ℤ)*s-1) (m n : ℤ) :
    phase D j m * conj (phase E k n) =
      shortPhase h D E m n * correction h D E m n := by
  obtain ⟨z,hz⟩ := integer_pair gap ha hb ht hs m n
  have hh : h ≠ 0 := Int.natAbs_ne_zero.mp (right_ne_zero_of_mul (NeZero.ne (2*h.natAbs)))
  have he := congrArg (Int.cast : ℤ → ℂ) hz
  push_cast at he
  have hc : conj (phase E k n) = phase E k (-n) := by
    rw [phase, phase, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv,
      ← neg_mul, Int.cast_neg]
  rw [hc, phase_exp ha, phase_exp hb, short_exp ht hs, correction,
    ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  have he' := divided (2 * Real.pi * Complex.I) a b D E h m n t s z
    (by exact_mod_cast NeZero.ne D) (by exact_mod_cast NeZero.ne E)
    (by exact_mod_cast hh) he
  rw [neg_neg, he', Complex.exp_add _ ((z : ℂ) * _), Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem witness {A M : ℤ} (hc : IsCoprime A M) : ∃ u, M ∣ A*u-1 := by
  obtain ⟨u,v,he⟩ := hc
  exact ⟨u,-v,by linear_combination he⟩

omit [NeZero (2*h.natAbs)] in
private theorem gap_unit {X Y : ℤ} (gap : h = j*Y-k*X)
    (hj : IsCoprime j X) (hy : IsCoprime Y X) : IsCoprime h X := by
  obtain ⟨u,v,he⟩ := hj.mul_left hy
  exact ⟨u,v+u*k,by rw [gap]; linear_combination he⟩

omit [NeZero D] [NeZero E] [NeZero (2*h.natAbs)] in
/-- The gap is automatically a unit at both original moduli. -/
theorem gap_coprime (gap : h = j*E-k*D) (hDE : D.Coprime E)
    (hj : IsCoprime j (D:ℤ)) (hk : IsCoprime k (E:ℤ)) :
    IsCoprime h (D:ℤ) ∧ IsCoprime h (E:ℤ) := by
  have hc := Nat.isCoprime_iff_coprime.mpr hDE
  have gap' : h = (-k)*D-(-j)*E := by rw [gap]; ring
  exact ⟨gap_unit gap hj hc.symm, gap_unit gap' hk.neg_left hc⟩

/-- The full-denominator paired phase in (8). The only nonzero gap condition
is the typeclass `NeZero (2*h.natAbs)`. Both denominators may be composite. -/
theorem paired (gap : h = j*E-k*D) (hD : Odd D) (hE : Odd E)
    (hDE : D.Coprime E) (hj : IsCoprime j (D:ℤ)) (hk : IsCoprime k (E:ℤ))
    (m n : ℤ) :
    phase D j m * conj (phase E k n) =
      shortPhase h D E m n * correction h D E m n := by
  obtain ⟨hd,he⟩ := gap_coprime gap hDE hj hk
  have h₂D : IsCoprime (2:ℤ) (D:ℤ) := by
    simpa using Nat.isCoprime_iff_coprime.mpr hD.coprime_two_left
  have h₂E : IsCoprime (2:ℤ) (E:ℤ) := by
    simpa using Nat.isCoprime_iff_coprime.mpr hE.coprime_two_left
  obtain ⟨a,ha⟩ := witness (h₂D.mul_left hj)
  obtain ⟨b,hb⟩ := witness (h₂E.mul_left hk)
  obtain ⟨t,ht⟩ := witness (h₂D.mul_left hd).symm
  obtain ⟨s,hs⟩ := witness (h₂E.mul_left he).symm
  exact paired_of_inverses gap ha hb ht hs m n

end

end GrossCrossings.Directional.ReciprocalGap
