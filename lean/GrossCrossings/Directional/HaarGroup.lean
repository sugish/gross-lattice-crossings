import GrossCrossings.Directional.WindowBasis
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Oriented frames as the real special linear group

We use columns in the standard orthonormal basis. Restricting to the
closed determinant-one locus gives a homeomorphism and hence a measurable
equivalence. The induced measure on the group recovers the entire ambient
measure whenever the latter is concentrated on this locus.
-/

namespace GrossCrossings.Directional.HaarGroup

open MeasureTheory Set WindowBasis

noncomputable section

abbrev G (n : ℕ) := Matrix.SpecialLinearGroup (Fin n) ℝ
abbrev axes (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ
abbrev Frame (n : ℕ) := Fin n → E n

variable {n : ℕ}

def matrix (u : Frame n) : Matrix (Fin n) (Fin n) ℝ :=
  (axes n).toBasis.toMatrix u

def columns (g : G n) (j : Fin n) : E n := WithLp.toLp 2 (fun i => g i j)

theorem matrix_apply (u : Frame n) (i j : Fin n) : matrix u i j = u j i := by
  rw [matrix, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  rfl

theorem matrix_injective : Function.Injective (matrix (n := n)) := by
  intro u v h
  ext j i
  rw [← matrix_apply, ← matrix_apply, h]

theorem matrix_columns (g : G n) : matrix (columns g) = g.val := by
  ext i j
  rw [matrix_apply]
  rfl

theorem continuous_matrix : Continuous (matrix (n := n)) := by
  apply _root_.continuous_matrix
  intro i j
  simp only [matrix_apply]
  exact (PiLp.continuous_apply _ _ i).comp (continuous_apply j)

theorem continuous_columns : Continuous (columns (n := n)) := by
  refine continuous_pi fun j => (PiLp.continuous_toLp _ _).comp ?_
  exact continuous_pi fun i => (continuous_apply j).comp
    (Matrix.SpecialLinearGroup.continuous_apply id continuous_id i)

def locus (n : ℕ) : Set (Frame n) := {u | (matrix u).det = 1}

theorem closed_locus (n : ℕ) : IsClosed (locus n) :=
  isClosed_eq continuous_matrix.matrix_det continuous_const

theorem range_columns (n : ℕ) : range (columns (n := n)) = locus n := by
  ext u
  constructor
  · rintro ⟨g,rfl⟩
    change (matrix (columns g)).det = 1
    rw [matrix_columns]
    exact g.prop
  · intro hu
    refine ⟨⟨matrix u,hu⟩, matrix_injective ?_⟩
    exact matrix_columns ⟨matrix u,hu⟩

def homeo (n : ℕ) : locus n ≃ₜ G n where
  toFun u := ⟨matrix u.val, u.prop⟩
  invFun g := ⟨columns g, range_columns n ▸ Set.mem_range_self g⟩
  left_inv _ := Subtype.ext (matrix_injective (matrix_columns _))
  right_inv g := Subtype.ext (matrix_columns g)
  continuous_toFun := continuous_induced_rng.mpr (continuous_matrix.comp continuous_subtype_val)
  continuous_invFun := continuous_columns.subtype_mk _

variable [MeasurableSpace (G n)] [BorelSpace (G n)]

/-- The group carries the Borel structure for its usual matrix topology. -/
def toSL : locus n ≃ᵐ G n := (homeo n).toMeasurableEquiv

theorem embedding_columns : MeasurableEmbedding (columns (n := n)) :=
  (MeasurableEmbedding.subtype_coe (closed_locus n).measurableSet).comp
    (toSL.symm.measurableEmbedding)

def mapSL (μ : Measure (Frame n)) : Measure (G n) := μ.comap columns

variable {μ : Measure (Frame n)}

theorem map_columns (hμ : ∀ᵐ w ∂μ, (matrix w).det = 1) :
    (mapSL μ).map columns = μ := by
  rw [mapSL, embedding_columns.map_comap, range_columns]
  exact Measure.restrict_eq_self_of_ae_mem hμ

theorem preserve_columns (hμ : ∀ᵐ w ∂μ, (matrix w).det = 1) :
    MeasurePreserving columns (mapSL μ) μ :=
  ⟨embedding_columns.measurable, map_columns hμ⟩

theorem measure_preimage (hμ : ∀ᵐ w ∂μ, (matrix w).det = 1) (s : Set (Frame n)) :
    mapSL μ (columns ⁻¹' s) = μ s := by
  rw [← embedding_columns.map_apply, map_columns hμ]

/-- Any measurable action on the group intertwined by the column map with
a measure-preserving action on frames preserves the induced group measure. -/
theorem preserve_of_columns (hμ : ∀ᵐ w ∂μ, (matrix w).det = 1)
    {T : Frame n → Frame n} (hT : MeasurePreserving T μ μ)
    {s : G n → G n} (hs : Measurable s)
    (h : ∀ g, columns (s g) = T (columns g)) :
    MeasurePreserving s (mapSL μ) (mapSL μ) := by
  refine ⟨hs, embedding_columns.map_injective ?_⟩
  rw [Measure.map_map embedding_columns.measurable hs,
    show columns ∘ s = T ∘ columns from funext h,
    ← Measure.map_map hT.measurable embedding_columns.measurable, map_columns hμ, hT.map_eq]

theorem preserve_mul_left (hμ : ∀ᵐ w ∂μ, (matrix w).det = 1) (g : G n)
    {T : Frame n → Frame n} (hT : MeasurePreserving T μ μ)
    (h : ∀ f, matrix (T f) = g.val * matrix f) :
    MeasurePreserving (g * ·) (mapSL μ) (mapSL μ) := by
  apply preserve_of_columns hμ hT (continuous_const.mul continuous_id).measurable
  intro k
  apply matrix_injective
  rw [h, matrix_columns, matrix_columns]
  rfl

theorem preserve_mul_right (hμ : ∀ᵐ w ∂μ, (matrix w).det = 1) (g : G n)
    {T : Frame n → Frame n} (hT : MeasurePreserving T μ μ)
    (h : ∀ f, matrix (T f) = matrix f * g.val) :
    MeasurePreserving (· * g) (mapSL μ) (mapSL μ) := by
  apply preserve_of_columns hμ hT (continuous_id.mul continuous_const).measurable
  intro k
  apply matrix_injective
  rw [h, matrix_columns, matrix_columns]
  rfl

end
end GrossCrossings.Directional.HaarGroup
