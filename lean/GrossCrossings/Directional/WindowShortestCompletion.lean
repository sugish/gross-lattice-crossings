import GrossCrossings.Directional.WindowVoronoiFaces
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# From a shortest triple to an integral completion

In Euclidean dimension three, choose two shortest independent vectors
and a shortest lattice vector outside their plane. The triple generates
the lattice. Its third vector splits into a perpendicular step and a
point in the planar Voronoi cell. Neither a prior basis hypothesis nor
uniqueness of any minimizing line is needed.
-/

namespace GrossCrossings.Directional.WindowVoronoi

open scoped RealInnerProductSpace
open Module ThreeSaturation

noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {L : Submodule ℤ Space} {u v a : Space}

/-- Greedy choices of the three minima, including ties. -/
structure Shortest (L : Submodule ℤ Space) (u v a : Space) : Prop where
  pair : Frame L u v
  top : a ∈ L
  out : a ∉ Submodule.span ℝ ({u,v} : Set Space)
  least : ∀ x ∈ L, x ∉ Submodule.span ℝ ({u,v} : Set Space) → ‖a‖ ≤ ‖x‖

private theorem round_one (x y : Space) (b : ℝ) (hy : y ≠ 0) :
    ∃ m : ℤ, 4 * ‖x + (b - (m:ℝ)) • y‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  let c := ⟪x,y⟫ / ‖y‖ ^ 2
  let m := round (b+c)
  have hc : ⟪x,y⟫ = c * ‖y‖ ^ 2 :=
    (div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))).symm
  have h : |b+c-(m:ℝ)| ≤ 1/2 := abs_sub_round _
  have hs := mul_le_mul h h (abs_nonneg _) (by norm_num)
  rw [← sq, sq_abs] at hs
  refine ⟨m, ?_⟩
  rw [norm_add_sq_real, real_inner_smul_right, hc, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg ‖y‖),
    mul_nonneg (sq_nonneg c) (sq_nonneg ‖y‖)]

namespace Shortest

variable (H : Shortest L u v a)
include H

theorem ordered : ‖v‖ ≤ ‖a‖ := by
  apply H.pair.second _ H.top
  rw [LinearIndependent.pair_iff' (show u ≠ 0 from H.pair.indep.ne_zero 0)]
  intro c he
  apply H.out
  exact Submodule.mem_span_pair.mpr ⟨c,0,by rw [zero_smul,add_zero,he]⟩

theorem independent : LinearIndependent ℝ (Fin.cons a ![u,v] : Fin 3 → Space) := by
  apply H.pair.indep.finCons
  rw [Matrix.range_cons_cons_empty]
  exact H.out

/-- For every point there is an integral combination with squared error
at most one quarter of the sum of the three squared basis lengths. -/
theorem rounded (x : Space) :
    ∃ k m n : ℤ, 4 * ‖x - (k • a + (m • u + n • v))‖ ^ 2 ≤
      ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2 := by
  let B := basisOfLinearIndependentOfCardEqFinrank H.independent finrank_euclideanSpace.symm
  have hb : ⇑B = (Fin.cons a ![u,v] : Fin 3 → Space) :=
    coe_basisOfLinearIndependentOfCardEqFinrank H.independent _
  let f := B.repr x
  have hx : f 0 • a + (f 1 • u + f 2 • v) = x := by
    have h := B.sum_repr x
    rw [hb, Fin.sum_univ_three] at h
    exact (add_assoc _ _ _).symm.trans h
  obtain ⟨m,hm⟩ := round_one 0 u (f 1) (H.pair.indep.ne_zero 0)
  rw [zero_add, norm_zero] at hm
  obtain ⟨n,hn⟩ := round_one ((f 1 - (m:ℝ)) • u) v (f 2) (H.pair.indep.ne_zero 1)
  obtain ⟨k,hk⟩ := round_one ((f 1 - (m:ℝ)) • u + (f 2 - (n:ℝ)) • v) a (f 0)
    (H.independent.ne_zero 0)
  refine ⟨k,m,n,?_⟩
  have he : x - (k • a + (m • u + n • v)) =
      (f 1 - (m:ℝ)) • u + (f 2 - (n:ℝ)) • v + (f 0 - (k:ℝ)) • a := by
    rw [← hx, ← Int.cast_smul_eq_zsmul ℝ k a, ← Int.cast_smul_eq_zsmul ℝ m u,
      ← Int.cast_smul_eq_zsmul ℝ n v]
    module
  rw [he]
  linarith only [hm, hn, hk]

/-- Saturation in the plane converts the short residual into an exact
integer representation of every lattice vector. -/
theorem generates (x : Space) (hx : x ∈ L) :
    ∃ k m n : ℤ, x = k • a + (m • u + n • v) := by
  obtain ⟨k,m,n,he⟩ := H.rounded x
  let y := x - (k • a + (m • u + n • v))
  have hy : y ∈ L := L.sub_mem hx (L.add_mem (L.smul_mem k H.top)
    (L.add_mem (L.smul_mem m H.pair.left) (L.smul_mem n H.pair.right)))
  have ho : y ∈ Submodule.span ℝ ({u,v} : Set Space) := by
    by_contra ho
    have h₁ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr H.pair.ordered
    have h₂ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr H.ordered
    have h₃ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (H.least y hy ho)
    have ha : a ≠ 0 := H.independent.ne_zero 0
    change 4 * ‖y‖ ^ 2 ≤ _ at he
    linarith only [he, h₁, h₂, h₃, pow_pos (norm_pos_iff.mpr ha) 2]
  obtain ⟨p,q,hpq⟩ := (H.pair.mem_plane_iff y).mp ⟨hy,ho⟩
  refine ⟨k,m+p,n+q,?_⟩
  change x - (k • a + (m • u + n • v)) = _ at hpq
  rw [sub_eq_iff_eq_add.mp hpq]
  module

theorem planar : Frame (plane L u v) u v := by
  refine ⟨⟨H.pair.left,Submodule.subset_span (by simp)⟩,
    ⟨H.pair.right,Submodule.subset_span (by simp)⟩,H.pair.indep,?_,?_⟩
  · exact fun x hx => H.pair.first x hx.1
  · exact fun x hx => H.pair.second x hx.1

/-- No basis or Voronoi input is required for this implication. -/
theorem completion :
    ∃ z w : Space, a = z+w ∧ Completion L u v z w := by
  let P := Submodule.span ℝ ({u,v} : Set Space)
  let z := P.starProjection a
  let w := a-z
  have hz : z ∈ P := P.starProjection_apply_mem a
  have hw : ∀ y ∈ P, ⟪w,y⟫ = 0 := by
    intro y hy
    rw [real_inner_comm y w]
    exact (Submodule.mem_orthogonal P w).mp (P.sub_starProjection_mem_orthogonal a) y hy
  have he : a = z+w := by unfold w; abel
  refine ⟨z,w,he,H.planar,⟨hz,?_⟩, hw u (Submodule.subset_span (by simp)),
    hw v (Submodule.subset_span (by simp)),?_,he ▸ H.top,?_⟩
  · intro m n
    let d := m • u + n • v
    have hd : d ∈ P := Submodule.mem_span_pair.mpr ⟨(m:ℝ),(n:ℝ),by
      rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]⟩
    have hm : a-d ∈ L := L.sub_mem H.top (L.add_mem (L.smul_mem _ H.pair.left)
      (L.smul_mem _ H.pair.right))
    have hn : a-d ∉ P := by
      intro h
      apply H.out
      simpa only [sub_add_cancel] using P.add_mem h hd
    have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (H.least (a-d) hm hn)
    have hf : a-d = z-d+w := by rw [he]; abel
    rw [hf, he, norm_add_sq_real, norm_add_sq_real, real_inner_comm w z,
      real_inner_comm w (z-d), hw z hz, hw (z-d) (P.sub_mem hz hd)] at h
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖z‖ ^ 2 ≤ ‖z-d‖ ^ 2
    linarith only [h]
  · intro hw0
    apply H.out
    rwa [he, hw0, add_zero]
  · intro x hx
    rw [← he]
    exact H.generates x hx

end Shortest

end

end GrossCrossings.Directional.WindowVoronoi
