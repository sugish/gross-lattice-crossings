import GrossCrossings.Directional.HaarMarkedLaw
import GrossCrossings.Directional.WindowVoronoi

/-! # Passing from an intrinsic mark to the Voronoi completion test

All positive completions are recovered by taking integer translates
of the mark. Minimizing the planar displacement selects a representative
in the closed Voronoi cell, with ties allowed.
-/
namespace GrossCrossings.Directional.HaarMarked
open MeasureTheory Set WindowBasis HaarUnfold HaarTwoOrbit ThreeSaturation WindowVoronoi
open scoped RealInnerProductSpace
noncomputable section

/-- Planar coordinate in the prescribed coset of the pair lattice. -/
def disp (p : Pair) (m : Mark) (i j : ℤ) : E 3 :=
  (m.1 + (i : ℝ)) • p.1 + (m.2 + (j : ℝ)) • p.2

theorem disp_sub (p : Pair) (m : Mark) (i j k l : ℤ) :
    disp p m i j - (k • p.1 + l • p.2) = disp p m (i-k) (j-l) := by
  simp only [disp, Int.cast_sub, ← Int.cast_smul_eq_zsmul ℝ]
  module

theorem cell_iff (p : Pair) (m : Mark) (i j : ℤ) :
    InCell p.1 p.2 (disp p m i j) ↔ ∀ k l : ℤ, ‖disp p m i j‖ ≤ ‖disp p m k l‖ := by
  constructor
  · intro h k l
    simpa only [disp_sub, sub_sub_cancel] using h.2 (i-k) (j-l)
  intro h
  refine ⟨Submodule.mem_span_pair.mpr ⟨_,_,rfl⟩, fun k l => ?_⟩
  rw [disp_sub]
  exact h _ _

variable {g : G 3} (p : Pr g)

theorem cross_primitive : cross p.val ≠ 0 :=
  cross_ne_zero (z := completion g p) (completion_spec g p).2.1

theorem completion_coords {z : E 3} (hz : z ∈ lattice g)
    (hd : height p.val.1 p.val.2 z = 1) :
    ∃ i j : ℤ, z = disp p.val (mark g p) i j + foot p.val := by
  obtain ⟨a,b,he,h⟩ := projection (p := p.val) p.property.2.2.1 hd
  refine ⟨⌊a⌋,⌊b⌋,?_⟩
  rw [← mark_unique p hz hd,h,disp]
  simp only [Int.fract, sub_add_cancel]
  rw [he]
  abel

theorem translated_top (i j : ℤ) :
    disp p.val (mark g p) i j + foot p.val ∈ lattice g ∧
      height p.val.1 p.val.2 (disp p.val (mark g p) i j + foot p.val) = 1 := by
  obtain ⟨hz,hd,_⟩ := completion_spec g p
  obtain ⟨k,l,he⟩ := completion_coords p hz hd
  constructor
  · have hh := (lattice g).sub_mem hz ((lattice g).add_mem
      ((lattice g).smul_mem (k-i) p.property.1) ((lattice g).smul_mem (l-j) p.property.2.1))
    rw [he, add_sub_right_comm, disp_sub, sub_sub_cancel,sub_sub_cancel] at hh
    exact hh
  rw [disp, add_comm _ (foot _), ← add_assoc, height_shift, foot_height (cross_primitive p)]

theorem completion_iff (z : E 3) :
    z ∈ lattice g ∧ height p.val.1 p.val.2 z = 1 ↔
      ∃ i j : ℤ, z = disp p.val (mark g p) i j + foot p.val := by
  constructor
  · exact fun h => completion_coords p h.1 h.2
  rintro ⟨i,j,rfl⟩
  exact translated_top p i j

private theorem generated {z : E 3} (hz : z ∈ lattice g)
    (hd : height p.val.1 p.val.2 z = 1) (x : E 3) (hx : x ∈ lattice g) :
    ∃ k m n : ℤ, x = k • z + (m • p.val.1 + n • p.val.2) := by
  obtain ⟨k,hk⟩ := height_int p.property.1 p.property.2.1 hx
  have he : height p.val.1 p.val.2 (x - k • z) = 0 := by
    rw [← Int.cast_smul_eq_zsmul ℝ, sub_eq_add_neg,← neg_smul,height_add,height_smul,hk,hd]
    ring
  have hm : x - k • z ∈ plane (lattice g) p.val.1 p.val.2 :=
    ⟨(lattice g).sub_mem hx ((lattice g).smul_mem k hz),in_plane p.property.2.2.1 he⟩
  rw [p.property.2.2.2] at hm
  obtain ⟨m,n,hmn⟩ := Submodule.mem_span_pair.mp hm
  exact ⟨k,m,n,by rw [hmn]; abel⟩

/-- Existence in the actual orbit follows from discreteness of the full lattice. -/
theorem exists_cell :
    ∃ i j : ℤ, InCell p.val.1 p.val.2 (disp p.val (mark g p) i j) := by
  let f := disp p.val (mark g p)
  let w := foot p.val
  let S := {z : E 3 | (∃ i j : ℤ, z = f i j + w) ∧ ‖z-w‖ ≤ ‖f 0 0‖}
  have hfin : (Metric.closedBall w ‖f 0 0‖ ∩ (lattice g : Set (E 3))).Finite := by
    change (_ ∩ ((lattice g).toAddSubgroup : Set (E 3))).Finite
    have : DiscreteTopology (lattice g).toAddSubgroup := (inferInstance : DiscreteTopology (lattice g))
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  have hs : S.Finite := hfin.subset fun z hz =>
    ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hz.2),((completion_iff p z).mpr hz.1).1⟩
  have hne : S.Nonempty := ⟨f 0 0 + w,⟨0,0,rfl⟩,by rw [add_sub_cancel_right]⟩
  obtain ⟨_,⟨⟨i,j,rfl⟩,hle⟩,hmin⟩ := Set.exists_min_image S (fun z => ‖z-w‖) hs hne
  rw [add_sub_cancel_right] at hle
  refine ⟨i,j,(cell_iff _ _ _ _).mpr fun k l => ?_⟩
  rcases le_total ‖f k l‖ ‖f 0 0‖ with h | h
  · have hm : f k l + w ∈ S := ⟨⟨k,l,rfl⟩,by rw [add_sub_cancel_right]; exact h⟩
    simpa only [add_sub_cancel_right] using hmin _ hm
  exact hle.trans h

/-- The pair-lattice hypothesis concerns only the planar lattice. -/
def planar (q : Pair) : Prop := Frame (Submodule.span ℤ {q.1,q.2}) q.1 q.2

theorem voronoi (h : planar p.val) {i j : ℤ}
    (hc : InCell p.val.1 p.val.2 (disp p.val (mark g p) i j)) :
    Completion (lattice g) p.val.1 p.val.2 (disp p.val (mark g p) i j) (foot p.val) := by
  obtain ⟨hz,hd⟩ := translated_top p i j
  have hw : foot p.val ≠ 0 := norm_ne_zero_iff.mp
    ((foot_norm (cross_primitive p)).trans_ne (inv_ne_zero (norm_ne_zero_iff.mpr (cross_primitive p))))
  refine ⟨?_,hc,(foot_perp _).1,(foot_perp _).2,hw,hz,generated p hz hd⟩
  rw [p.property.2.2.2]
  exact h

/-- The test uses the nearest displacement in the torus coset and includes equality. -/
theorem ambient_iff (h : planar p.val) {i j : ℤ}
    (hc : InCell p.val.1 p.val.2 (disp p.val (mark g p) i j)) :
    Frame (lattice g) p.val.1 p.val.2 ↔
      ‖p.val.2‖^2 ≤ ‖disp p.val (mark g p) i j‖^2 + (‖cross p.val‖⁻¹)^2 := by
  have H := voronoi p h hc
  rw [H.ambient_iff, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), H.top_sq,
    foot_norm (cross_primitive p)]

/-- No measurable choice of a representative of the closed cell is needed. -/
theorem all_shifts (h : planar p.val) :
    Frame (lattice g) p.val.1 p.val.2 ↔
      ∀ i j : ℤ, ‖p.val.2‖^2 ≤ ‖disp p.val (mark g p) i j‖^2 + (‖cross p.val‖⁻¹)^2 := by
  obtain ⟨i,j,hc⟩ := exists_cell p
  rw [ambient_iff p h hc]
  refine ⟨fun he k l => he.trans ?_, fun he => he i j⟩
  exact add_le_add_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    ((cell_iff _ _ _ _).mp hc k l)) _

end
end GrossCrossings.Directional.HaarMarked
