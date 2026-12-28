import GrossCrossings.Directional.HaarCone
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Determinant

/-!
# Left and right invariance of the determinant-one surface measure

On the space of all column tuples, left multiplication acts independently
on each column. Right multiplication acts independently on the rows after
passing to basis coordinates. Both ambient determinants are computed before
restricting to the positive-determinant cone.
-/

namespace GrossCrossings.Directional.HaarInvariant

open MeasureTheory Module Matrix

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis (Fin n) ℝ E)

/-- Simultaneous left multiplication on all columns. -/
def left (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : V →ₗ[ℝ] V) : (Fin n → V) →ₗ[ℝ] (Fin n → V) :=
  LinearMap.pi (fun i => g.comp (LinearMap.proj i))

theorem left_apply (g : E →ₗ[ℝ] E) (f : Fin n → E) :
    left n g f = g ∘ f := rfl

theorem matrix_left (g : E →ₗ[ℝ] E) (f : Fin n → E) :
    e.toBasis.toMatrix (left n g f) =
      LinearMap.toMatrix e.toBasis e.toBasis g * e.toBasis.toMatrix f := by
  rw [left_apply, e.toBasis.toMatrix_eq_toMatrix_constr (g ∘ f),
    e.toBasis.toMatrix_eq_toMatrix_constr f, ← LinearMap.toMatrix_comp,
    e.toBasis.constr_comp]

theorem det_left {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : V →ₗ[ℝ] V) :
    LinearMap.det (left n g) = LinearMap.det g ^ n := by
  simpa only [left, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    LinearMap.det_pi (fun _ : Fin n => g)

/-- Right multiplication, including oriented integral changes of basis. -/
def right (A : Matrix (Fin n) (Fin n) ℝ) : (Fin n → E) →ₗ[ℝ] (Fin n → E) where
  toFun f j := ∑ i, A i j • f i
  map_add' f h := by ext j; simp [smul_add, Finset.sum_add_distrib]
  map_smul' r f := by ext j; simp [Finset.smul_sum, smul_smul, mul_comm]

theorem right_apply (A : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → E) (j : Fin n) :
    right A f j = ∑ i, A i j • f i := rfl

theorem matrix_right (A : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → E) :
    e.toBasis.toMatrix (right A f) = e.toBasis.toMatrix f * A := by
  ext i j
  rw [Basis.toMatrix_apply, ← Basis.coord_apply, right_apply, map_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, Basis.coord_apply, Basis.toMatrix_apply, smul_eq_mul, mul_comm]

include e in
theorem det_right (A : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.det (right (E := E) A) = A.det ^ n := by
  let T : (Fin n → E) ≃ₗ[ℝ] (Fin n → Fin n → ℝ) :=
    e.toBasis.toMatrixEquiv.trans (Matrix.ofLinearEquiv ℝ).symm
  have h : T.toLinearMap ∘ₗ right A ∘ₗ T.symm.toLinearMap = left n (Matrix.toLin' Aᵀ) := by
    apply LinearMap.ext
    intro z
    obtain ⟨f, rfl⟩ := T.surjective z
    change T (right A (T.symm (T f))) = _
    rw [T.symm_apply_apply]
    funext i j
    change e.toBasis.toMatrix (right A f) i j = Matrix.toLin' Aᵀ (e.toBasis.toMatrix f i) j
    rw [matrix_right, Matrix.mul_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  rw [← LinearMap.det_conj _ T, h, det_left, LinearMap.det_toLin', Matrix.det_transpose]

include e in
/-- Matrix multiplication on the right respects its original order. -/
theorem right_mul (A B : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → E) :
    right B (right A f) = right (A * B) f := by
  apply e.toBasis.toMatrixEquiv.injective
  change e.toBasis.toMatrix _ = e.toBasis.toMatrix _
  rw [matrix_right, matrix_right, matrix_right, Matrix.mul_assoc]

theorem right_int (A : Matrix (Fin n) (Fin n) ℤ) (f : Fin n → E) (j : Fin n) :
    right (A.map (Int.cast : ℤ → ℝ)) f j = ∑ i, A i j • f i := by
  simp only [right_apply, Matrix.map_apply, Int.cast_smul_eq_zsmul]

private theorem span_le (A : Matrix (Fin n) (Fin n) ℤ) (f : Fin n → E) :
    Submodule.span ℤ (Set.range (right (A.map (Int.cast : ℤ → ℝ)) f)) ≤
      Submodule.span ℤ (Set.range f) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  rw [right_int]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

include e in
/-- An oriented integral column change leaves the represented lattice fixed. -/
theorem same_span (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det = 1) (f : Fin n → E) :
    Submodule.span ℤ (Set.range (right (A.map (Int.cast : ℤ → ℝ)) f)) =
      Submodule.span ℤ (Set.range f) := by
  refine le_antisymm (span_le A f) ?_
  let B := A.map (Int.cast : ℤ → ℝ)
  have h : B * (A.adjugate.map (Int.cast : ℤ → ℝ)) = 1 := by
    change (Int.castRingHom ℝ).mapMatrix A * (Int.castRingHom ℝ).mapMatrix A.adjugate = 1
    rw [← map_mul, Matrix.mul_adjugate, hA, one_smul, map_one]
  have hu : right (1 : Matrix (Fin n) (Fin n) ℝ) f = f := by
    apply e.toBasis.toMatrixEquiv.injective
    change e.toBasis.toMatrix _ = e.toBasis.toMatrix _
    rw [matrix_right, Matrix.mul_one]
  have he := span_le A.adjugate (right B f)
  rw [right_mul e, h, hu] at he
  exact he

open HaarCone

theorem D_left (g : E →ₗ[ℝ] E) (f : Fin n → E) :
    D e (left n g f) = LinearMap.det g * D e f :=
  e.toBasis.det_comp g f

theorem D_right (A : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → E) :
    D e (right A f) = D e f * A.det := by
  rw [D, D, Basis.det_apply, Basis.det_apply, matrix_right, Matrix.det_mul]

/-- A linear transformation fixing the signed determinant commutes with
normalization, including on the degenerate locus. -/
theorem pull_sector (T : (Fin n → E) →ₗ[ℝ] (Fin n → E))
    (hid : ∀ f, D e (T f) = D e f) (a b : ℝ) (S : Set (Fin n → E)) :
    sector e a b (T ⁻¹' S) = T ⁻¹' sector e a b S := by
  ext f
  simp only [sector, Set.mem_ofPred_eq, Set.mem_preimage, normal, hid, map_smul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem preserve_surface (T : (Fin n → E) →ₗ[ℝ] (Fin n → E))
    (hT : LinearMap.det T = 1) (hid : ∀ f, D e (T f) = D e f) :
    MeasurePreserving T (surface e) (surface e) := by
  have hm := T.continuous_of_finiteDimensional.measurable
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS, surface_apply e (hS.preimage hm), surface_apply e hS,
    pull_sector e T hid, Measure.addHaar_preimage_linearMap volume (hT ▸ one_ne_zero),
    hT, inv_one, abs_one, ENNReal.ofReal_one, one_mul]

/-- Invariance under a determinant-one linear map on the ambient space. -/
theorem preserve_left (g : E →ₗ[ℝ] E) (hg : LinearMap.det g = 1) :
    MeasurePreserving (left n g) (surface e) (surface e) := by
  apply preserve_surface e
  · rw [det_left, hg, one_pow]
  · intro f
    rw [D_left, hg, one_mul]

/-- Invariance under a determinant-one real change of columns. -/
theorem preserve_right (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det = 1) :
    MeasurePreserving (right A) (surface e) (surface e) := by
  apply preserve_surface e
  · rw [det_right e, hA, one_pow]
  · intro f
    rw [D_right, hA, mul_one]

/-- Oriented integral basis changes preserve both the lattice (same_span)
and the determinant-one frame measure. -/
theorem preserve_integer (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det = 1) :
    MeasurePreserving (fun f : Fin n → E => fun j => ∑ i, A i j • f i)
      (surface e) (surface e) := by
  have h : (A.map (Int.cast : ℤ → ℝ)).det = 1 := by
    rw [← Int.cast_det, hA, Int.cast_one]
  have he : (fun f : Fin n → E => fun j => ∑ i, A i j • f i) =
      ⇑(right (A.map (Int.cast : ℤ → ℝ))) :=
    funext fun f => funext fun j => (right_int A f j).symm
  rw [he]
  exact preserve_right e _ h

end

end GrossCrossings.Directional.HaarInvariant
