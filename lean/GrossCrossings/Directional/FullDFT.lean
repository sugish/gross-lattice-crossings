import GrossCrossings.Directional.CrossDual

/-!
# Full-denominator completion by a single finite Fourier transform

A quadratic form which is a unit multiple of the square of an additive
coordinate on the grid needs only a one-dimensional transform. The
linear packet is independent of the unit numerator. Parseval and the
translation identity determine the magnitude of the common Gauss factor
over any odd modulus, including moduli with repeated factors.
-/

noncomputable section

namespace GrossCrossings.Directional.FullDFT

open Finset ZMod

variable {D : ℕ} [NeZero D] {ι : Type*}

/-- The complete quadratic phase in the linear coordinate. -/
def chirp (two A j : (ZMod D)ˣ) (x : ZMod D) : ℂ :=
  stdAddChar ((↑(j * two⁻¹ * A⁻¹) : ZMod D) * x^2)

def gauss (two A j : (ZMod D)ˣ) : ℂ :=
  (D : ℂ)⁻¹ * ∑ x : ZMod D, chirp two A j x

/-- The transform at frequency r carries the reciprocal unit numerator. -/
def phase (two A j : (ZMod D)ˣ) (r : ZMod D) : ℂ :=
  stdAddChar ((↑((-two⁻¹) * j⁻¹) : ZMod D) * ((A : ZMod D) * r^2))

theorem char_norm (x : ZMod D) : ‖stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

omit [NeZero D] in
private theorem complete_square (two A j : (ZMod D)ˣ) (htwo : (two : ZMod D) = 2)
    (r x : ZMod D) :
    (↑(j * two⁻¹ * A⁻¹) : ZMod D) * x^2 + r*x =
      (↑(j * two⁻¹ * A⁻¹) : ZMod D) * (x + (↑(A*j⁻¹) : ZMod D)*r)^2 +
        (↑((-two⁻¹)*j⁻¹) : ZMod D) * ((A : ZMod D)*r^2) := by
  have h : (↑(j * two⁻¹ * A⁻¹) : ZMod D) * ↑(A*j⁻¹) = ↑two⁻¹ := by
    rw [← Units.val_mul]
    congr 1
    rw [← mul_assoc, inv_mul_cancel_right, mul_comm j, mul_assoc, mul_inv_cancel, mul_one]
  have h₂ : (2 : ZMod D) * ↑two⁻¹ = 1 := by rw [← htwo, Units.mul_inv]
  rw [add_sq, mul_add, mul_add]
  have hlin : (↑(j * two⁻¹ * A⁻¹) : ZMod D) * (2*x*(↑(A*j⁻¹)*r)) = r*x := by
    calc
      _ = 2 * ((↑(j * two⁻¹ * A⁻¹) : ZMod D) * ↑(A*j⁻¹)) * (r*x) := by ring
      _ = _ := by rw [h, h₂, one_mul]
  rw [hlin, add_assoc (_ + _)]
  have hconst : (↑(j * two⁻¹ * A⁻¹) : ZMod D) * (↑(A*j⁻¹)*r)^2 +
      (↑((-two⁻¹)*j⁻¹) : ZMod D) * ((A : ZMod D)*r^2) = 0 := by
    rw [mul_pow, sq (↑(A*j⁻¹) : ZMod D), ← mul_assoc, ← mul_assoc, h]
    simp only [Units.val_mul, Units.val_neg]
    ring
  rw [hconst, add_zero]

/-- Complete the square without evaluating a quadratic character. -/
theorem translated (two A j : (ZMod D)ˣ) (htwo : (two : ZMod D) = 2) (r : ZMod D) :
    (∑ x : ZMod D, chirp two A j x * stdAddChar (r*x)) =
      (∑ x : ZMod D, chirp two A j x) * phase two A j r := by
  rw [← Equiv.sum_comp (Equiv.addRight ((↑(A*j⁻¹) : ZMod D)*r)) (chirp two A j), sum_mul]
  refine sum_congr rfl fun x _ => ?_
  change chirp two A j x * _ = chirp two A j (x + (↑(A*j⁻¹) : ZMod D)*r) * _
  simp only [chirp, phase, ← AddChar.map_add_eq_mul, complete_square two A j htwo r x]

/-- The normalized factor has squared norm exactly 1/D. -/
theorem gauss_sq (two A j : (ZMod D)ˣ) (htwo : (two : ZMod D) = 2) :
    ‖gauss two A j‖^2 = (D : ℝ)⁻¹ := by
  have h := CrossDual.packet_parseval univ (fun x : ZMod D => x) (chirp two A j)
    Function.injective_id
  have hm : ∀ x, ‖chirp two A j x‖ = 1 := fun _ => char_norm _
  have hp : ∀ r, ‖phase two A j r‖ = 1 := fun _ => char_norm _
  simp only [CrossDual.packet, translated two A j htwo, norm_mul, hp, mul_one, hm,
    one_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h
  have hd : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  have he : ‖∑ x : ZMod D, chirp two A j x‖^2 = (D : ℝ) := by
    apply mul_left_cancel₀ hd
    simpa only [mul_one] using h
  rw [gauss, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, he]
  field_simp

/-- Pointwise inversion with the positive sign in the completed phase. -/
theorem inversion (two A j : (ZMod D)ˣ) (htwo : (two : ZMod D) = 2) (x : ZMod D) :
    chirp two A j x =
      gauss two A j * ∑ r : ZMod D, stdAddChar (-(r*x)) * phase two A j r := by
  have hd : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  symm
  rw [gauss, mul_assoc, mul_sum]
  have hs (r : ZMod D) :
      (∑ y : ZMod D, chirp two A j y) * (stdAddChar (-(r*x)) * phase two A j r) =
        ∑ y : ZMod D, chirp two A j y * stdAddChar (r*(y-x)) := by
    rw [mul_comm (stdAddChar _), ← mul_assoc, ← translated two A j htwo, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg]
  simp_rw [hs]
  rw [sum_comm, sum_eq_single x]
  · simp [ZMod.card, hd]
  · intro y _ hy
    rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar D),
      if_neg (sub_ne_zero.mpr hy), Nat.cast_zero, mul_zero]
  · simp

/-- A normalized finite linear packet. The sign matches the DFT convention. -/
def packet (S : Finset ι) (s : ι → ZMod D) (w : ι → ℂ) (r : ZMod D) : ℂ :=
  (D : ℂ)⁻¹ * ∑ v ∈ S, w v * stdAddChar (-(r * s v))

/-- The original single-block coefficient at the full denominator. -/
def coefficient (S : Finset ι) (Q : ι → ZMod D) (w : ι → ℂ)
    (two j : (ZMod D)ˣ) : ℂ :=
  (D : ℂ)⁻¹ * ∑ v ∈ S, w v * stdAddChar ((↑(j * two⁻¹) : ZMod D) * Q v)

/-- Completion for arbitrary complex weights and arbitrary finite support. -/
theorem completion (S : Finset ι) (s Q : ι → ZMod D) (w : ι → ℂ)
    (two A j : (ZMod D)ˣ) (htwo : (two : ZMod D) = 2)
    (hQ : ∀ v ∈ S, (A : ZMod D) * Q v = (s v)^2) :
    coefficient S Q w two j =
      gauss two A j * ∑ r : ZMod D, packet S s w r * phase two A j r := by
  have h (v : ι) (hv : v ∈ S) :
      stdAddChar ((↑(j * two⁻¹) : ZMod D) * Q v) =
        gauss two A j * ∑ r : ZMod D, stdAddChar (-(r * s v)) * phase two A j r := by
    rw [← inversion two A j htwo, chirp, ← hQ v hv, Units.val_mul (j * two⁻¹),
      mul_assoc, ← mul_assoc (↑A⁻¹ : ZMod D), Units.inv_mul, one_mul]
  unfold coefficient packet
  rw [sum_congr rfl (fun v hv => congrArg (fun z : ℂ => w v * z) (h v hv))]
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end GrossCrossings.Directional.FullDFT
