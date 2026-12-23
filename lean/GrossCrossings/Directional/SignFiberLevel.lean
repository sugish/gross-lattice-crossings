import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Real.Sqrt

/-!
# Frame and principal level in the moving Gross plane comparison

This file treats the change of frame and the finite congruence in
`poisson-level.md`, §§2–3, used in §6 of `poisson-fiber-law.md`.
The congruence computation takes place over an arbitrary commutative ring,
so it applies at the primes dividing the conductor or the test level too.
The analytic equidistribution estimate is external to this calculation.
-/

namespace GrossCrossings.Directional.SignFiberLevel

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

section Frames

variable {R : Type*} [CommRing R]

/-- The chosen action of the square root of minus d. -/
def J (d : R) : Mat R := !![0, -1; d, 0]

/-- Columns e₂ and (aI + bJ)e₂. -/
def P (a b : R) : Mat R := !![0, -b; 1, a]

/-- Multiplication by the second basis element in its own order basis. -/
def companion (a b d : R) : Mat R := !![0, -(a^2 + b^2 * d); 1, 2*a]

theorem J_sq (d : R) : J d * J d = (-d) • (1 : Mat R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_two]

theorem change_basis (a b d : R) :
    (a • (1 : Mat R) + b • J d) * P a b = P a b * companion a b d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, P, companion, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

theorem det_P (a b : R) : (P a b).det = b := by
  simp [P, Matrix.det_fin_two]

/-- Integral representatives of P for content one and 2P for content four. -/
def frame (four : Bool) (s : R) : Mat R :=
  if four then !![0, -s; 2, 1] else P 0 (2*s)

theorem det_frame (four : Bool) (s : R) : (frame four s).det = 2*s := by
  cases four <;> simp [frame, Matrix.det_fin_two, P]
  ring

end Frames

section Infinity

/-- The real column matrix and fixed rotation in the plane construction. -/
noncomputable def realBasis (a b d : ℝ) : Mat ℝ := !![1, a; 0, b * Real.sqrt d]

noncomputable def dilation (d : ℝ) : Mat ℝ := !![1, 0; 0, Real.sqrt d]

def rotation : Mat ℝ := !![0, -1; 1, 0]

theorem real_change (a b d : ℝ) (hb : b ≠ 0) (hd : 0 < d) :
    P a b * (realBasis a b d)⁻¹ = (Real.sqrt d)⁻¹ • (dilation d * rotation) := by
  have h : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  have hdet : IsUnit (realBasis a b d).det := by
    simpa [realBasis, Matrix.det_fin_two, isUnit_iff_ne_zero] using mul_ne_zero hb h
  have he : P a b = ((Real.sqrt d)⁻¹ • (dilation d * rotation)) * realBasis a b d := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, dilation, rotation, realBasis, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp
  rw [he, mul_assoc, Matrix.mul_nonsing_inv _ hdet, mul_one]

end Infinity

section Principal

variable {R : Type*} [CommRing R]

/-- Principal congruence, with the difference divisible entry by entry. -/
def AtLevel (q : R) (u : (Mat R)ˣ) : Prop :=
  ∀ i j, q ∣ ((u : Mat R) - 1) i j

theorem atLevel_iff (q : R) (u : (Mat R)ˣ) :
    AtLevel q u ↔ ∃ X : Mat R, (u : Mat R) = 1 + q • X := by
  constructor
  · intro h
    unfold AtLevel at h
    choose x hx using h
    refine ⟨Matrix.of x, ?_⟩
    rw [add_comm, ← sub_eq_iff_eq_add]
    ext i j
    exact hx i j
  · rintro ⟨X, h⟩ i j
    rw [h, add_sub_cancel_left]
    exact ⟨X i j, rfl⟩

/-- Integral witness for conjugation when the input difference contains det C. -/
def transported (C X : Mat R) (q : R) : Mat R :=
  1 + q • (C.adjugate * X * C)

theorem intertwine (C X : Mat R) (q : R) :
    (1 + (C.det * q) • X) * C = C * transported C X q := by
  rw [transported, add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    ← mul_assoc C, ← mul_assoc C, Matrix.mul_adjugate, Matrix.smul_mul, one_mul,
    Matrix.smul_mul, smul_smul, mul_comm q]

theorem det_swap (A B : Mat R) :
    (1 + A * B).det = (1 + B * A).det := by
  simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem transported_det (C X : Mat R) (q : R) :
    (transported C X q).det = (1 + (C.det * q) • X).det := by
  have h := det_swap (q • (C.adjugate * X)) C
  rw [Matrix.smul_mul, Matrix.mul_smul, ← mul_assoc C, Matrix.mul_adjugate,
    Matrix.smul_mul, one_mul, smul_smul, mul_comm q] at h
  exact h

/-- Unit status is preserved even over a ring with zero divisors.
The determinant identity avoids a cancellation hypothesis on the level. -/
theorem principal_transfer (C : Mat R) (q : R) (u : (Mat R)ˣ)
    (hu : AtLevel (C.det * q) u) :
    ∃ v : (Mat R)ˣ, AtLevel q v ∧ (u : Mat R) * C = C * (v : Mat R) := by
  obtain ⟨X, hX⟩ := (atLevel_iff _ _).mp hu
  have hm : IsUnit (transported C X q) := by
    rw [Matrix.isUnit_iff_isUnit_det, transported_det, ← hX,
      ← Matrix.isUnit_iff_isUnit_det]
    exact u.isUnit
  refine ⟨hm.unit, (atLevel_iff _ _).mpr ⟨C.adjugate * X * C, rfl⟩, ?_⟩
  rw [hX]
  exact intertwine C X q

theorem gross_transfer (four : Bool) (s k : R) (u : (Mat R)ˣ)
    (hu : AtLevel (8*k*s) u) :
    ∃ v : (Mat R)ˣ, AtLevel (4*k) v ∧
      (u : Mat R) * frame four s = frame four s * (v : Mat R) := by
  apply principal_transfer
  rwa [det_frame, show 2*s*(4*k) = 8*k*s by ring]

end Principal

section RightTranslation

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Integral units viewed in the ambient matrix group. -/
def ambient (f : R →+* S) : (Mat R)ˣ →* (Mat S)ˣ :=
  Units.map f.mapMatrix.toMonoidHom

/-- Right translation by any unit representative of the projective frame.
The same proof works in a single completion and in a product ring. -/
theorem right_level {X Y : Type*} (f : R →+* S) (four : Bool) (s k : R)
    (g : (Mat S)ˣ) (c : S) (hg : (g : Mat S) = c • f.mapMatrix (frame four s))
    (act : X → (Mat S)ˣ → X)
    (hact : ∀ x a b, act (act x a) b = act x (a * b))
    (Φ : X → Y) (hΦ : ∀ x v, AtLevel (4*k) v → Φ (act x (ambient f v)) = Φ x)
    (x : X) (u : (Mat R)ˣ) (hu : AtLevel (8*k*s) u) :
    Φ (act (act x (ambient f u)) g) = Φ (act x g) := by
  obtain ⟨v, hv, he⟩ := gross_transfer four s k u hu
  have h : ambient f u * g = g * ambient f v := by
    apply Units.ext
    change f.mapMatrix (u : Mat R) * (g : Mat S) = (g : Mat S) * f.mapMatrix (v : Mat R)
    rw [hg, Matrix.mul_smul, Matrix.smul_mul, ← map_mul, he, map_mul]
  rw [hact, h, ← hact, hΦ _ _ hv]

end RightTranslation

section Field

variable {R K : Type*} [CommRing R] [Field K]

/-- The two integral representatives recover the order frames by scalar change. -/
theorem frame_four (s : K) (h : (2 : K) ≠ 0) :
    frame true s = (2 : K) • P (1/2) (s/2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame, P] <;> field_simp

/-- Exact scale of the rational frame in each content. -/
theorem order_scale (f : R →+* K) (four : Bool) (s : R) (h : (2 : K) ≠ 0) :
    (if four then P (1/2) (f s/2) else P 0 (2*f s)) =
      (if four then (2 : K)⁻¹ else 1) • f.mapMatrix (frame four s) := by
  have hf : f 2 = 2 := by rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  have he : f.mapMatrix (frame four s) = frame four (f s) := by
    ext i j
    change f (frame four s i j) = frame four (f s) i j
    cases four <;> fin_cases i <;> fin_cases j <;> simp [frame, P, hf]
  rw [he]
  cases four
  · simp [frame]
  · simp [frame_four _ h, inv_smul_smul₀ h]

theorem companion_conjugate (a b d : K) (hb : b ≠ 0) :
    (P a b)⁻¹ * (a • (1 : Mat K) + b • J d) * P a b = companion a b d := by
  have h : IsUnit (P a b).det := by rwa [det_P, isUnit_iff_ne_zero]
  rw [mul_assoc, change_basis, ← mul_assoc, Matrix.nonsing_inv_mul _ h, one_mul]

/-- Conjugation in a field such as ℚ or a local completion. -/
theorem field_transfer (f : R →+* K) (C : Mat R) (h : f C.det ≠ 0)
    (q : R) (u : (Mat R)ˣ) (hu : AtLevel (C.det * q) u) :
    ∃ v : (Mat R)ˣ, AtLevel q v ∧
      (f.mapMatrix C)⁻¹ * f.mapMatrix (u : Mat R) * f.mapMatrix C = f.mapMatrix (v : Mat R) := by
  obtain ⟨v, hv, he⟩ := principal_transfer C q u hu
  have hdet : IsUnit (f.mapMatrix C).det := by
    rwa [← RingHom.map_det, isUnit_iff_ne_zero]
  refine ⟨v, hv, ?_⟩
  rw [mul_assoc, ← map_mul, he, map_mul, ← mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, one_mul]

end Field

end GrossCrossings.Directional.SignFiberLevel
