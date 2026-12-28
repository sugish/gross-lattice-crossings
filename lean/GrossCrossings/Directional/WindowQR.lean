import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Order.Interval.Finset.Fin

/-!
# Squared volume as a product of orthogonal residuals

The identity holds for every real square matrix, including a singular one.
The factor indexed by a column uses only that column and the subspace
spanned by earlier columns. A distributional statement about those factors
requires a separate probability argument.
-/

open Module InnerProductSpace Submodule

namespace GrossCrossings.Directional.WindowQR

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Earlier columns span the space removed at step `i`. -/
noncomputable def prior (f : Fin n → E) (i : Fin n) : Submodule ℝ E :=
  span ℝ (f '' Set.Iio i)

theorem residual_mem (f : Fin n → E) (i : Fin n) :
    gramSchmidt ℝ f i ∈ (prior f i)ᗮ := by
  have hp : prior f i ≤ (ℝ ∙ gramSchmidt ℝ f i)ᗮ := by
    apply span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact mem_orthogonal_singleton_iff_inner_right.mpr (gramSchmidt_inv_triangular ℝ f hj)
  exact (mem_orthogonal' _ _).mpr fun u hu =>
    mem_orthogonal_singleton_iff_inner_right.mp (hp hu)

theorem removed_mem (f : Fin n → E) (i : Fin n) :
    f i - gramSchmidt ℝ f i ∈ prior f i := by
  rw [gramSchmidt_def'' ℝ f i, add_sub_cancel_left, prior, ← span_gramSchmidt_Iio]
  apply Submodule.sum_mem
  intro j hj
  exact smul_mem _ _ (subset_span (Set.mem_image_of_mem _ (Finset.mem_Iio.mp hj)))

variable [FiniteDimensional ℝ E]

/-- The factor in the determinant is the projection onto the orthogonal
complement of the previous span, even if that span has deficient dimension. -/
theorem residual_projection (f : Fin n → E) (i : Fin n) :
    gramSchmidt ℝ f i = (prior f i)ᗮ.starProjection (f i) := by
  symm
  exact eq_starProjection_of_mem_orthogonal (residual_mem f i)
    ((prior f i).le_orthogonal_orthogonal (removed_mem f i))

/-- Only the earlier columns need to be independent for the dimension
of the projection at the current step. Indices start at zero. -/
theorem residual_dimension (f : Fin n → E) (i : Fin n) (hdim : finrank ℝ E = n)
    (hi : LinearIndependent ℝ (fun j : Set.Iio i => f j)) :
    finrank ℝ (prior f i)ᗮ = n - i.val := by
  have hc : finrank ℝ (prior f i) = i.val := by
    rw [prior, Set.image_eq_range, finrank_span_eq_card hi]
    exact (Fintype.card_of_finset' (p := Set.Iio i) (Finset.Iio i)
      (fun _ => Finset.mem_Iio)).trans (Fin.card_Iio i)
  have h := (prior f i).finrank_add_finrank_orthogonal
  rw [hdim, hc] at h
  omega

/-- The diagonal in orthonormal coordinates is nonnegative, with a zero
for a column already in the span of its predecessors. -/
theorem diagonal (h : finrank ℝ E = Fintype.card (Fin n)) (f : Fin n → E) (i : Fin n) :
    inner ℝ (gramSchmidtOrthonormalBasis h f i) (f i) = ‖gramSchmidt ℝ f i‖ := by
  have hinner := inner_left_of_mem_orthogonal (removed_mem f i) (residual_mem f i)
  rw [inner_sub_right, sub_eq_zero, real_inner_self_eq_norm_sq] at hinner
  by_cases hz : gramSchmidt ℝ f i = 0
  · have hnorm : gramSchmidtNormed ℝ f i = 0 := by simp [gramSchmidtNormed, hz]
    rw [inner_gramSchmidtOrthonormalBasis_eq_zero h hnorm, hz, norm_zero]
  have hnorm : gramSchmidtNormed ℝ f i ≠ 0 := by simp [gramSchmidtNormed, hz]
  rw [gramSchmidtOrthonormalBasis_apply h hnorm, gramSchmidtNormed,
    real_inner_smul_left, hinner]
  simpa [sq] using inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hz) ‖gramSchmidt ℝ f i‖

theorem abs_det (e : OrthonormalBasis (Fin n) ℝ E) (f : Fin n → E) :
    |e.toBasis.det f| = ∏ i, ‖gramSchmidt ℝ f i‖ := by
  have h := finrank_eq_card_basis e.toBasis
  let q := gramSchmidtOrthonormalBasis h f
  have hq : |e.toBasis.det q.toBasis| = 1 := by
    rw [← Real.norm_eq_abs]
    exact e.det_to_matrix_orthonormalBasis q
  have hqr : q.toBasis.det f = ∏ i, ‖gramSchmidt ℝ f i‖ := by
    rw [gramSchmidtOrthonormalBasis_det h f]
    exact Finset.prod_congr rfl (fun i _ => diagonal h f i)
  rw [e.toBasis.det.eq_smul_basis_det q.toBasis]
  change |e.toBasis.det q.toBasis * q.toBasis.det f| = _
  rw [abs_mul, hq, hqr, one_mul, abs_of_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _))]

/-- Columns with the Euclidean norm. -/
noncomputable def cols (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => A i j)

/-- No nonsingularity or independence hypothesis is needed. -/
theorem det_sq (A : Matrix (Fin n) (Fin n) ℝ) :
    A.det ^ 2 = ∏ i, ‖gramSchmidt ℝ (cols A) i‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hm : e.toBasis.toMatrix (cols A) = A := by
    ext i j
    rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    rfl
  have h := abs_det e (cols A)
  rw [Basis.det_apply, hm] at h
  rw [Finset.prod_pow, ← h, sq_abs]

theorem det_sq_projection (A : Matrix (Fin n) (Fin n) ℝ) :
    A.det ^ 2 = ∏ i, ‖(prior (cols A) i)ᗮ.starProjection (cols A i)‖ ^ 2 := by
  simp_rw [det_sq, residual_projection]

end GrossCrossings.Directional.WindowQR
