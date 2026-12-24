import GrossCrossings.Directional.ThreeSaturation

/-!
# A Voronoi test for completing a two-frame

Fix a shortest pair in the plane it generates. In an integral completion
write the third vector as a point of the closed planar Voronoi cell plus
a perpendicular step. A single comparison tests if the pair remains a
shortest pair in the ambient lattice. If it does, every layer of index at
least two in absolute value is strictly farther away than the third vector.
All statements allow ties on the Voronoi faces.
-/

namespace GrossCrossings.Directional.WindowVoronoi

open scoped RealInnerProductSpace
open ThreeSaturation

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : Submodule ℤ E} {u v z w : E}

/-- The closed Voronoi cell, with a separate membership condition for the plane. -/
def InCell (u v z : E) : Prop :=
  z ∈ Submodule.span ℝ ({u,v} : Set E) ∧
    ∀ m n : ℤ, ‖z‖ ≤ ‖z - (m • u + n • v)‖

private theorem scale_bound (x : E) (a : ℝ) :
    4 * ‖(a - (round a : ℝ)) • x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow]
  have h := abs_sub_round a
  have k := mul_le_mul h h (abs_nonneg _) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg ‖x‖)]

/-- Rounding in an orthogonal chart gives a bound with no angle loss. -/
theorem cell_radius (hu : u ≠ 0) (hz : InCell u v z) :
    4 * ‖z‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp hz.1
  let c := ⟪u,v⟫ / ‖u‖ ^ 2
  let d := v - c • u
  have horth : ⟪u,d⟫ = 0 := by
    dsimp [d, c]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)), sub_self]
  have hd : ‖d‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have he : c • u + d = v := by unfold d; module
    have eq := norm_add_sq_real (c • u) d
    rw [he, real_inner_smul_left, horth] at eq
    linarith only [eq, sq_nonneg ‖c • u‖]
  let t := a + (b - (round b : ℝ)) * c
  have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hz.2 (round t) (round b))
  have he : z - (round t • u + round b • v) =
      (t - (round t : ℝ)) • u + (b - (round b : ℝ)) • d := by
    rw [← hab, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
    dsimp [t, d]
    module
  rw [he, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, horth] at h
  linarith only [h, hd, scale_bound u t, scale_bound d b]

/-- A completion by a perpendicular step w and a reduced planar shift z. -/
structure Completion (L : Submodule ℤ E) (u v z w : E) : Prop where
  pair : Frame (plane L u v) u v
  cell : InCell u v z
  perpLeft : ⟪w,u⟫ = 0
  perpRight : ⟪w,v⟫ = 0
  step : w ≠ 0
  top : z + w ∈ L
  generates : ∀ x ∈ L, ∃ k m n : ℤ, x = k • (z + w) + (m • u + n • v)

namespace Completion

variable (H : Completion L u v z w)
include H

theorem perp {x : E} (hx : x ∈ Submodule.span ℝ ({u,v} : Set E)) :
    ⟪w,x⟫ = 0 := by
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hx
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    H.perpLeft, H.perpRight, mul_zero, mul_zero, add_zero]

theorem top_perp : ⟪w,z+w⟫ = ‖w‖ ^ 2 := by
  rw [inner_add_right, H.perp H.cell.1, real_inner_self_eq_norm_sq, zero_add]

theorem top_out : z+w ∉ Submodule.span ℝ ({u,v} : Set E) := by
  intro h
  exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr H.step)) (H.top_perp.symm.trans (H.perp h))

theorem top_sq : ‖z+w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_comm w z, H.perp H.cell.1, mul_zero, add_zero]

theorem layer_sq (k m n : ℤ) :
    ‖k • (z+w) + (m • u + n • v)‖ ^ 2 =
      ‖k • z + (m • u + n • v)‖ ^ 2 + (k : ℝ) ^ 2 * ‖w‖ ^ 2 := by
  rw [smul_add, add_right_comm, norm_add_sq_real, norm_zsmul ℝ, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_comm (k • w) _, ← Int.cast_smul_eq_zsmul ℝ k w,
    real_inner_smul_left, inner_add_right, inner_add_right,
    ← Int.cast_smul_eq_zsmul ℝ k z, ← Int.cast_smul_eq_zsmul ℝ m u,
    ← Int.cast_smul_eq_zsmul ℝ n v, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, H.perp H.cell.1, H.perpLeft, H.perpRight]
  ring

theorem height (ht : ‖v‖ ≤ ‖z+w‖) : ‖v‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 := by
  have hu : u ≠ 0 := H.pair.indep.ne_zero 0
  have hv := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr H.pair.ordered
  have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ht
  linarith only [cell_radius hu H.cell, hv, h, H.top_sq]

/-- The nearest point in layer one strictly beats every point of higher layers. -/
theorem higher (ht : ‖v‖ ≤ ‖z+w‖) {k : ℤ} (hk : 2 ≤ |k|) (m n : ℤ) :
    ‖z+w‖ < ‖k • (z+w) + (m • u + n • v)‖ := by
  have hu : u ≠ 0 := H.pair.indep.ne_zero 0
  have hv := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr H.pair.ordered
  have hk' : (2:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast hk
  have hk2 := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _)).mpr hk'
  rw [sq_abs] at hk2
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [H.layer_sq, H.top_sq]
  linarith only [cell_radius hu H.cell, hv, H.height ht,
    pow_pos (norm_pos_iff.mpr H.step) 2, sq_nonneg ‖k • z + (m • u + n • v)‖,
    mul_le_mul_of_nonneg_right hk2 (sq_nonneg ‖w‖)]

/-- The first layer is closest among all layers off the plane. -/
theorem off_plane_le (ht : ‖v‖ ≤ ‖z+w‖) (x : E) (hx : x ∈ L)
    (ho : x ∉ Submodule.span ℝ ({u,v} : Set E)) :
    ‖z+w‖ ≤ ‖x‖ := by
  obtain ⟨k,m,n,rfl⟩ := H.generates x hx
  by_cases h : 2 ≤ |k|
  · exact (H.higher ht h m n).le
  have hcases : k = 0 ∨ k = 1 ∨ k = -1 := by
    have hk := abs_lt.mp (lt_of_not_ge h)
    omega
  rcases hcases with rfl | rfl | rfl
  · exfalso
    apply ho
    rw [zero_smul, zero_add]
    exact Submodule.mem_span_pair.mpr ⟨(m:ℝ),(n:ℝ),by
      rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [H.layer_sq, H.top_sq, one_smul, Int.cast_one, one_pow, one_mul]
    have h₁ := H.cell.2 (-m) (-n)
    rw [neg_smul, neg_smul, ← neg_add, sub_neg_eq_add] at h₁
    exact add_le_add_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h₁) _
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [H.layer_sq, H.top_sq, neg_one_smul, Int.cast_neg, Int.cast_one, neg_sq,
      one_pow, one_mul, neg_add_eq_sub, norm_sub_rev]
    exact add_le_add_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (H.cell.2 m n)) _

theorem third (ht : ‖v‖ ≤ ‖z+w‖) :
    IsLeast {r : ℝ | ∃ x ∈ L, x ∉ Submodule.span ℝ ({u,v} : Set E) ∧ ‖x‖ = r}
      ‖z+w‖ := by
  refine ⟨⟨z+w, H.top, H.top_out, rfl⟩, ?_⟩
  rintro r ⟨x,hx,ho,rfl⟩
  exact H.off_plane_le ht x hx ho

/-- An ambient shortest pair is detected by just the closest point of layer one. -/
theorem ambient_iff : Frame L u v ↔ ‖v‖ ≤ ‖z+w‖ := by
  constructor
  · intro hp
    apply hp.second _ H.top
    apply LinearIndependent.pair_iff.mpr
    intro a b hab
    have hw := congrArg (fun x : E => ⟪w,x⟫) hab
    simp only [inner_add_right, real_inner_smul_right, H.perpLeft,
      H.top_perp, mul_zero, zero_add, inner_zero_right] at hw
    have hb := (mul_eq_zero.mp hw).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr H.step))
    rw [hb, zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.mp hab).resolve_right (H.pair.indep.ne_zero 0), hb⟩
  · intro ht
    refine ⟨H.pair.left.1, H.pair.right.1, H.pair.indep, ?_, ?_⟩
    · intro x hx hx0
      by_cases hm : x ∈ Submodule.span ℝ ({u,v} : Set E)
      · exact H.pair.first x ⟨hx,hm⟩ hx0
      exact H.pair.ordered.trans (ht.trans (H.off_plane_le ht x hx hm))
    · intro x hx hi
      by_cases hm : x ∈ Submodule.span ℝ ({u,v} : Set E)
      · exact H.pair.second x ⟨hx,hm⟩ hi
      exact ht.trans (H.off_plane_le ht x hx hm)

end Completion

end

end GrossCrossings.Directional.WindowVoronoi
