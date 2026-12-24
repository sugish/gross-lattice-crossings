import GrossCrossings.Directional.WindowActualTriple
import Mathlib.Tactic.FieldSimp

/-!
# From Voronoi data to the angular domain

The reduced pair is oriented to have nonnegative inner product. Its three
Voronoi tests are exactly the three bounds on the length ratios. The
determinant of the normalized Gram matrix determines the absolute scale
for an actual lattice of covolume one.
-/

namespace GrossCrossings.Directional.WindowVoronoi

open scoped RealInnerProductSpace
open Module MeasureTheory

noncomputable section

variable {L : Submodule ℤ Space} {u v a z w : Space}

def cosine (x y : Space) : ℝ := ⟪x,y⟫ / (‖x‖ * ‖y‖)

def gram (c α β : ℝ) : ℝ := 1 - c^2 - α^2 - β^2 + 2*c*α*β

def faceBounds (R S c α β : ℝ) : Prop :=
  2 * |α| ≤ R*S ∧ 2 * |β| ≤ S ∧ 2 * |β - R*α| ≤ S * (1 + R^2 - 2*R*c)

def angularDomain (R S c α β : ℝ) : Prop :=
  0 < R ∧ R ≤ 1 ∧ 0 < S ∧ S ≤ 1 ∧ 0 ≤ c ∧ 2*c ≤ R ∧
    0 < gram c α β ∧ faceBounds R S c α β

/-- The normalized Gram quadratic form is positive definite throughout
the integration region. This also applies to an abstract point of the
domain before choosing any vectors with the given cosines. -/
theorem positive_definite {R S c α β : ℝ} (h : angularDomain R S c α β)
    (x y z : ℝ) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < x^2 + y^2 + z^2 + 2*c*x*y + 2*α*x*z + 2*β*y*z := by
  obtain ⟨_,hr,_,_,hc,hcr,hg,_⟩ := h
  have hd : 0 < 1-c^2 := by
    have hle : c ≤ 1/2 := by linarith only [hr,hcr]
    linarith only [mul_le_mul hle hle hc (by norm_num)]
  have he : (1-c^2) * (x^2 + y^2 + z^2 + 2*c*x*y + 2*α*x*z + 2*β*y*z) =
      (1-c^2) * (x+c*y+α*z)^2 + ((1-c^2)*y+(β-c*α)*z)^2 + gram c α β * z^2 := by
    unfold gram
    ring
  apply pos_of_mul_pos_right _ hd.le
  rw [he]
  by_cases hz : z = 0
  · subst z
    simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
    by_cases hy : y = 0
    · subst y
      have hx : x ≠ 0 := by simpa using hne
      simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
      exact mul_pos hd (sq_pos_of_ne_zero hx)
    exact add_pos_of_nonneg_of_pos (mul_nonneg hd.le (sq_nonneg _))
      (sq_pos_of_ne_zero (mul_ne_zero hd.ne' hy))
  exact add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg hd.le (sq_nonneg _)) (sq_nonneg _))
    (mul_pos hg (sq_pos_of_ne_zero hz))

private theorem face_scale {d p r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    2 * |d / (r*t)| ≤ p / (r*t) ↔ 2 * |d| ≤ p := by
  rw [abs_div, abs_of_pos (mul_pos hr ht), ← mul_div_assoc,
    div_le_div_iff_of_pos_right (mul_pos hr ht)]

/-- No inequality is lost in passing to the angular coordinates. -/
theorem cell_iff_bounds (hr : 0 < ‖u‖) (hs : 0 < ‖v‖) (ht : 0 < ‖a‖)
    (hd : 0 ≤ ⟪u,v⟫) (hdu : ⟪u,v⟫ ≤ ‖u‖^2) (hdv : ⟪u,v⟫ ≤ ‖v‖^2)
    (hz : z ∈ Submodule.span ℝ ({u,v} : Set Space))
    (he : a = z+w) (hw₁ : ⟪w,u⟫ = 0) (hw₂ : ⟪w,v⟫ = 0) :
    InCell u v z ↔ faceBounds (‖u‖ / ‖v‖) (‖v‖ / ‖a‖)
        (cosine u v) (cosine u a) (cosine v a) := by
  have hx : ⟪u,a⟫ = ⟪z,u⟫ := by
    rw [real_inner_comm a u, he, inner_add_left, hw₁, add_zero]
  have hy : ⟪v,a⟫ = ⟪z,v⟫ := by
    rw [real_inner_comm a v, he, inner_add_left, hw₂, add_zero]
  have h₁ : ‖u‖ / ‖v‖ * (‖v‖ / ‖a‖) = ‖u‖^2 / (‖u‖ * ‖a‖) := by
    field_simp
  have h₂ : ‖v‖ / ‖a‖ = ‖v‖^2 / (‖v‖ * ‖a‖) := by field_simp
  have h₃ : cosine v a - ‖u‖ / ‖v‖ * cosine u a = ⟪z,v-u⟫ / (‖v‖ * ‖a‖) := by
    rw [cosine, cosine, hx, hy, inner_sub_right]
    field_simp
  have h₄ : ‖v‖ / ‖a‖ * (1 + (‖u‖ / ‖v‖)^2 - 2*(‖u‖ / ‖v‖)*cosine u v) =
      ‖v-u‖^2 / (‖v‖ * ‖a‖) := by
    rw [cosine, norm_sub_sq_real, real_inner_comm u v]
    field_simp
    ring
  rw [inCell_iff hz hd hdu hdv, faceBounds, h₁, h₃, h₄, h₂,
    cosine, cosine, hx, hy, face_scale hr ht, face_scale hs ht, face_scale hs ht]
  rfl

/-- The Gram matrix in physical units. Its rows are in the order a,u,v. -/
def volumeSq (u v a : Space) : ℝ :=
  ‖u‖^2 * ‖v‖^2 * ‖a‖^2 - ⟪u,v⟫^2 * ‖a‖^2 - ⟪u,a⟫^2 * ‖v‖^2 -
    ⟪v,a⟫^2 * ‖u‖^2 + 2 * ⟪u,v⟫ * ⟪u,a⟫ * ⟪v,a⟫

theorem normalize_volume (hr : 0 < ‖u‖) (hs : 0 < ‖v‖) (ht : 0 < ‖a‖) :
    (‖u‖ * ‖v‖ * ‖a‖)^2 * gram (cosine u v) (cosine u a) (cosine v a) =
      volumeSq u v a := by
  unfold gram cosine volumeSq
  field_simp

/-- The determinant splits as squared area times squared perpendicular step. -/
theorem Completion.area_height (H : Completion L u v z w) :
    volumeSq u v (z+w) = (‖u‖^2 * ‖v‖^2 - ⟪u,v⟫^2) * ‖w‖^2 := by
  have hx : ⟪u,z+w⟫ = ⟪u,z⟫ := by
    rw [inner_add_right, real_inner_comm w u, H.perpLeft, add_zero]
  have hy : ⟪v,z+w⟫ = ⟪v,z⟫ := by
    rw [inner_add_right, real_inner_comm w v, H.perpRight, add_zero]
  obtain ⟨b,c,hbc⟩ := Submodule.mem_span_pair.mp H.cell.1
  rw [volumeSq, H.top_sq, hx, hy, ← hbc, norm_add_sq_real,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs]
  simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm u v]
  ring

variable [DiscreteTopology L] [IsZLattice ℝ L]

private theorem basis_volume (B : Basis (Fin 3) ℤ L)
    (ha : (B 0 : Space) = a) (hu : (B 1 : Space) = u) (hv : (B 2 : Space) = v) :
    volumeSq u v a = ZLattice.covolume L ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let f : Fin 3 → Space := Subtype.val ∘ ⇑B
  let M := e.toBasis.toMatrix f
  have hd : |M.det| = ZLattice.covolume L := by
    rw [ZLattice.covolume_eq_det_mul_measureReal L MeasureTheory.volume B e.toBasis,
      measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis MeasureTheory.volume)]
    change _ = |M.det| * (MeasureTheory.volume (parallelepiped e)).toReal
    rw [e.volume_parallelepiped, ENNReal.toReal_one, mul_one]
  have hg (i j : Fin 3) : (M.transpose * M) i j = ⟪f i,f j⟫ := by
    rw [Matrix.mul_apply, PiLp.inner_apply]
    simp [Matrix.transpose_apply, M, Basis.toMatrix_apply, e, RCLike.inner_apply, mul_comm]
  have hm : (M.transpose * M).det = ZLattice.covolume L ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, ← hd, sq_abs]
  rw [← hm, Matrix.det_fin_three]
  simp only [hg, f, Function.comp_apply, ha, hu, hv, real_inner_self_eq_norm_sq,
    real_inner_comm u v, real_inner_comm u a, real_inner_comm v a]
  unfold volumeSq
  ring

/-- The normalization follows from the actual integral basis. -/
theorem Shortest.volume (H : Shortest L u v a) :
    volumeSq u v a = ZLattice.covolume L ^ 2 := by
  obtain ⟨B,ha,hu,hv⟩ := H.integer_basis
  exact basis_volume B ha hu hv

/-- The integral completion has the same volume even before checking
whether the plane realizes the ambient shortest pair. -/
theorem Completion.volume (H : Completion L u v z w) :
    volumeSq u v (z+w) = ZLattice.covolume L ^ 2 := by
  let f : Fin 3 → Space := Fin.cons (z+w) ![u,v]
  have hi : LinearIndependent ℝ f := by
    apply H.pair.indep.finCons
    rw [Matrix.range_cons_cons_empty]
    exact H.top_out
  have hs : Submodule.span ℤ (Set.range f) = L := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact H.top
      · exact H.pair.left.1
      · exact H.pair.right.1
    · intro x hx
      obtain ⟨k,m,n,rfl⟩ := H.generates x hx
      let S := Submodule.span ℤ (Set.range f)
      have hm (i : Fin 3) : f i ∈ S := Submodule.subset_span (Set.mem_range_self i)
      exact S.add_mem (S.smul_mem k (hm 0))
        (S.add_mem (S.smul_mem m (hm 1)) (S.smul_mem n (hm 2)))
  let B := (Basis.span (hi.restrict_scalars' (R := ℤ))).map (LinearEquiv.ofEq _ _ hs)
  have he (i : Fin 3) : (B i : Space) = f i := by
    unfold B
    rw [Basis.map_apply, Basis.span_apply]
    rfl
  exact basis_volume B (he 0) (he 1) (he 2)

/-- In covolume one, height squared is the reciprocal of area squared. -/
theorem Completion.height_sq (H : Completion L u v z w) (hL : ZLattice.covolume L = 1) :
    ‖w‖^2 = (‖u‖^2 * ‖v‖^2 - ⟪u,v⟫^2)⁻¹ := by
  have he := H.volume
  rw [H.area_height, hL, one_pow] at he
  exact (inv_eq_of_mul_eq_one_right he).symm

/-- The disk exclusion in the Voronoi cell, with equality admitted. -/
theorem Completion.disk_test (H : Completion L u v z w) (hL : ZLattice.covolume L = 1) :
    ThreeSaturation.Frame L u v ↔
      max 0 (‖v‖^2 - (‖u‖^2 * ‖v‖^2 - ⟪u,v⟫^2)⁻¹) ≤ ‖z‖^2 := by
  rw [H.ambient_iff, ← sq_le_sq₀ (norm_nonneg v) (norm_nonneg (z+w)),
    H.top_sq, H.height_sq hL, max_le_iff, and_iff_right (sq_nonneg _), sub_le_iff_le_add]

/-- For covolume one the angles determine the scale at fixed ratios. -/
theorem Shortest.scale (H : Shortest L u v a) (hL : ZLattice.covolume L = 1) :
    ((‖u‖ / ‖v‖) * (‖v‖ / ‖a‖)^2 * ‖a‖^3)^2 *
      gram (cosine u v) (cosine u a) (cosine v a) = 1 := by
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr (H.pair.indep.ne_zero 0)
  have hs := hr.trans_le H.pair.ordered
  have ht := hs.trans_le H.ordered
  have he : ‖u‖ / ‖v‖ * (‖v‖ / ‖a‖)^2 * ‖a‖^3 = ‖u‖ * ‖v‖ * ‖a‖ := by
    field_simp
  rw [he, normalize_volume hr hs ht, H.volume, hL, one_pow]

/-- Every acute choice of the three ordered shortest lines lies in
the integration region, with no exclusion of ties or boundary faces. -/
theorem Shortest.domain (H : Shortest L u v a) (hd : 0 ≤ ⟪u,v⟫) :
    angularDomain (‖u‖ / ‖v‖) (‖v‖ / ‖a‖)
      (cosine u v) (cosine u a) (cosine v a) := by
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr (H.pair.indep.ne_zero 0)
  have hs := hr.trans_le H.pair.ordered
  have ht := hs.trans_le H.ordered
  have hred := H.pair.reduced
  rw [abs_of_nonneg hd] at hred
  refine ⟨div_pos hr hs, (div_le_one hs).mpr H.pair.ordered, div_pos hs ht,
    (div_le_one ht).mpr H.ordered, div_nonneg hd (mul_pos hr hs).le, ?_, ?_, ?_⟩
  · unfold cosine
    field_simp
    nlinarith only [hred]
  · have he := normalize_volume hr hs ht
    rw [H.volume] at he
    have hc := pow_pos (ZLattice.covolume_pos L MeasureTheory.volume) 2
    rw [← he] at hc
    exact pos_of_mul_pos_right hc (sq_nonneg _)
  obtain ⟨z,w,he,hc⟩ := H.completion
  have hdu : ⟪u,v⟫ ≤ ‖u‖^2 := by linarith only [hd,hred]
  have hdv := hdu.trans ((sq_le_sq₀ hr.le hs.le).mpr H.pair.ordered)
  exact (cell_iff_bounds hr hs ht hd hdu hdv hc.cell.1 he hc.perpLeft hc.perpRight).mp hc.cell

end

end GrossCrossings.Directional.WindowVoronoi
