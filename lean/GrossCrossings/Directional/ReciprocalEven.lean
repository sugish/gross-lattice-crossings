import GrossCrossings.Directional.ReciprocalPhase
import GrossCrossings.Directional.ReciprocalJacobi

/-!
# Even dual norms halve the reciprocal modulus

For the even-diagonal blocks in the return theorem, the exponent in (8)
has an even numerator. Thus the modulus after pairing is |h|, including
the trivial character when |h| = 1. The correction exponential remains.
-/

namespace GrossCrossings.Directional.ReciprocalGap

open scoped ComplexConjugate

noncomputable section

def halfNorm (A B u x y : ℤ) := B*x^2-u*x*y+A*y^2

theorem norm_even (A B u x y : ℤ) :
    2*B*x^2-2*u*x*y+2*A*y^2 = 2*halfNorm A B u x y := by
  unfold halfNorm
  ring

def residue (h : ℤ) [NeZero h.natAbs] (D E m n : ℤ) : ℂ :=
  ZMod.stdAddChar ((h.sign : ZMod h.natAbs) *
    (((m*E : ℤ) : ZMod h.natAbs) * (D : ZMod h.natAbs)⁻¹ +
      ((n*D : ℤ) : ZMod h.natAbs) * (E : ZMod h.natAbs)⁻¹))

def smooth (h D E m n : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (-(m*E^2+n*D^2 : ℤ)) / ((h : ℂ)*D*E))

private theorem double_char (d : ℕ) [NeZero d] (z : ℤ) :
    ZMod.stdAddChar ((2*z : ℤ) : ZMod (2*d)) = ZMod.stdAddChar (z : ZMod d) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp

private theorem common_inv {h X : ℤ} (hc : IsCoprime (2*h) X) :
    ∃ t : ℤ, (X : ZMod (2*h.natAbs))⁻¹ = t ∧ (X : ZMod h.natAbs)⁻¹ = t := by
  obtain ⟨a,b,he⟩ := hc
  have hd : ((2*h.natAbs:ℕ):ℤ) ∣ X*b-1 := by
    rw [show ((2*h.natAbs : ℕ) : ℤ) = |2*h| by
      rw [← Int.natCast_natAbs, Int.natAbs_mul]; norm_num, abs_dvd]
    exact ⟨-a,by linear_combination he⟩
  have aux (d : ℕ) (hy : (d:ℤ) ∣ X*b-1) : (X : ZMod d)⁻¹ = b := by
    apply ZMod.inv_eq_of_mul_eq_one
    have hz := (ZMod.intCast_eq_intCast_iff 1 (X*b) d).mpr (Int.modEq_iff_dvd.mpr hy)
    simpa only [Int.cast_one, Int.cast_mul] using hz.symm
  refine ⟨b, aux _ hd,aux _ (dvd_trans ?_ hd)⟩
  rw [Nat.cast_mul]
  exact dvd_mul_left _ _

variable {h : ℤ} [NeZero h.natAbs]

theorem halve (D E : ℤ) (hD : IsCoprime (2*h) D) (hE : IsCoprime (2*h) E)
    (m n : ℤ) :
    shortPhase h D E (2*m) (2*n) = residue h D E m n := by
  obtain ⟨t,ht,ht'⟩ := common_inv hD
  obtain ⟨s,hs,hs'⟩ := common_inv hE
  have hh := double_char h.natAbs (h.sign*(m*E*t+n*D*s))
  rw [shortPhase, residue, ht, ht', hs, hs']
  push_cast at hh ⊢
  refine Eq.trans ?_ hh
  congr 1
  ring

omit [NeZero h.natAbs] in
theorem halve_correction (D E m n : ℤ) :
    correction h D E (2*m) (2*n) = smooth h D E m n := by
  unfold correction smooth
  push_cast
  congr 1
  rw [show 2*(h:ℂ)*D*E = 2*(h*D*(E:ℂ)) by ring]
  conv_rhs => rw [← mul_div_mul_left _ _ (show (2:ℂ) ≠ 0 by norm_num)]
  congr 1
  ring

/-- At gap one only the continuous correction remains in the additive phase. -/
theorem unit_gap (hh : h.natAbs = 1) (D E m n : ℤ) : residue h D E m n = 1 := by
  have : Subsingleton (ZMod h.natAbs) := by rw [hh]; infer_instance
  have aux (v : ZMod h.natAbs) : ZMod.stdAddChar v = 1 := by
    rw [Subsingleton.elim v 0, AddChar.map_zero_eq_one]
  exact aux _

variable {D E : ℕ} [NeZero D] [NeZero E] {j k : ℤ}

/-- Full-denominator identity with the half-norm inputs m and n. -/
theorem paired_even (gap : h = j*E-k*D) (hD : Odd D) (hE : Odd E)
    (hDE : D.Coprime E) (hj : IsCoprime j (D:ℤ)) (hk : IsCoprime k (E:ℤ))
    (m n : ℤ) :
    phase D j (2*m) * conj (phase E k (2*n)) =
      residue h D E m n * smooth h D E m n := by
  obtain ⟨hd,he⟩ := gap_coprime gap hDE hj hk
  have h₂D : IsCoprime (2:ℤ) (D:ℤ) := by
    simpa using Nat.isCoprime_iff_coprime.mpr hD.coprime_two_left
  have h₂E : IsCoprime (2:ℤ) (E:ℤ) := by
    simpa using Nat.isCoprime_iff_coprime.mpr hE.coprime_two_left
  rw [paired gap hD hE hDE hj hk,halve _ _ (h₂D.mul_left hd) (h₂E.mul_left he),
    halve_correction]

/-- Include the Jacobi coefficient from (8). This excludes the scalar
normalization and the common Gauss root of unity. -/
def signedPhase (D : ℕ) [NeZero D] (A : ℕ) (j m : ℤ) : ℂ :=
  ((jacobiSym (2*j) D * jacobiSym (2*A) D : ℤ) : ℂ) * phase D j (2*m)

/-- Combined formula. The sign of h matters in both factors. -/
theorem signed_even {A B A' B' : ℕ} {u u' : ℤ}
    (hD : (D:ℤ) = 4*A*B-u^2) (hu : Odd u) (hc : A.Coprime u.natAbs)
    (hE : (E:ℤ) = 4*A'*B'-u'^2) (hu' : Odd u') (hc' : A'.Coprime u'.natAbs)
    (hDE : D.Coprime E) (gap : h = j*E-k*D)
    (hj : IsCoprime j (D:ℤ)) (hk : IsCoprime k (E:ℤ)) (m n : ℤ) :
    signedPhase D A j m * conj (signedPhase E A' k n) =
      (jacobiSym h (D*E) : ℂ) * (residue h D E m n * smooth h D E m n) := by
  have h₁ := det_mod_four hD hu
  have h₂ := det_mod_four hE hu'
  rw [← paired_jacobi hD hu hc hE hu' hc' hDE gap,
    ← paired_even gap (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega)) hDE hj hk]
  simp only [signedPhase, map_mul, map_intCast, Int.cast_mul]
  ring

end

end GrossCrossings.Directional.ReciprocalGap
