import GrossCrossings.Directional.ThreeBoxLattice

/-!
# Invariance of both lengths and the observed angular mark under isometries

The two minimizing frames are chosen independently. Isometry transports the
entire set of minimizing frames, including all ties. Thus on the ambiguous
locus both observed marks are zero, and otherwise the two signs do not
affect the unsigned inner product.
-/

namespace GrossCrossings.Directional.ThreeAngleIsometry

open ThreeSaturation ThreeMarkPerturb ThreeBoxLattice

variable {L M : Submodule ℤ Space} {u v x y : Space}

private theorem map_pair (e : Space ≃ₗᵢ[ℝ] Space)
    (hi : LinearIndependent ℝ ![u, v]) : LinearIndependent ℝ ![e u, e v] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b hab
  apply LinearIndependent.pair_iff.mp hi a b
  apply e.injective
  rw [map_add, map_smul, map_smul, map_zero]
  exact hab

private theorem inverse_mem (e : Space ≃ₗᵢ[ℝ] Space) (he : ∀ w, w ∈ L ↔ e w ∈ M) :
    ∀ w, w ∈ M ↔ e.symm w ∈ L := by
  intro w
  rw [he, e.apply_symm_apply]

/-- Every minimizing frame is carried to a minimizing frame. -/
theorem map_frame (e : Space ≃ₗᵢ[ℝ] Space) (he : ∀ w, w ∈ L ↔ e w ∈ M)
    (h : Frame L u v) : Frame M (e u) (e v) := by
  refine ⟨(he u).mp h.left, (he v).mp h.right, map_pair e h.indep, ?_, ?_⟩
  · intro w hw hw0
    have hn : e.symm w ≠ 0 := by
      intro hz
      apply hw0
      apply e.symm.injective
      rw [hz, map_zero]
    simpa only [e.norm_map, e.symm.norm_map] using
      h.first _ ((inverse_mem e he w).mp hw) hn
  · intro w hw hi
    have hi' : LinearIndependent ℝ ![u, e.symm w] := by
      simpa only [e.symm_apply_apply] using map_pair e.symm hi
    simpa only [e.norm_map, e.symm.norm_map] using
      h.second _ ((inverse_mem e he w).mp hw) hi'

private theorem same_line (e' : Space ≃ₗᵢ[ℝ] Space) {a b z : Space} (ha : e' a = z ∨ e' a = -z)
    (hb : e' b = z ∨ e' b = -z) : a = b ∨ a = -b := by
  have hi : e' a = e' b ∨ e' a = -e' b := by
    rcases hb with hb | hb <;> simpa only [hb, neg_neg, or_comm] using ha
  exact hi.imp (fun h => e'.injective h) (fun h => e'.injective (by rw [map_neg, h]))

private theorem map_unique (e : Space ≃ₗᵢ[ℝ] Space) (he : ∀ w, w ∈ L ↔ e w ∈ M)
    (h' : Frame M x y) (hu : uniqueLines L u v) : uniqueLines M x y := by
  intro a b hab
  have h₁ := hu _ _ (map_frame e.symm (inverse_mem e he) hab)
  have h₂ := hu _ _ (map_frame e.symm (inverse_mem e he) h')
  exact ⟨same_line e.symm h₁.1 h₂.1, same_line e.symm h₁.2 h₂.2⟩

/-- Uniqueness up to signs, or failure thereof, is intrinsic. -/
theorem uniqueLines_iff (e : Space ≃ₗᵢ[ℝ] Space) (he : ∀ w, w ∈ L ↔ e w ∈ M)
    (h : Frame L u v) (h' : Frame M x y) : uniqueLines L u v ↔ uniqueLines M x y :=
  ⟨map_unique e he h', map_unique e.symm (inverse_mem e he) h⟩

/-- The observed mark does not depend on either auxiliary scale. -/
theorem observed_eq (e : Space ≃ₗᵢ[ℝ] Space) (he : ∀ w, w ∈ L ↔ e w ∈ M)
    (h : Frame L u v) (h' : Frame M x y) (B C : ℝ) :
    (observed B L u v).2.2 = (observed C M x y).2.2 := by
  have hi := uniqueLines_iff e he h h'
  unfold observed
  by_cases hu : uniqueLines L u v
  · have hx := hi.mp hu
    rw [if_pos hu, if_pos hx]
    change mark u v = mark x y
    have hm : mark (e u) (e v) = mark u v := by
      simp only [mark, e.inner_map_map, e.norm_map]
    rw [← hm]
    obtain ⟨hx', hy'⟩ := hx _ _ (map_frame e he h)
    rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy' <;>
      simp [hx', hy', mark, inner_neg_left, inner_neg_right]
  · rw [if_neg hu, if_neg (mt hi.mpr hu)]

/-- Isometric lattices have the same two successive lengths and observed
mark for arbitrary choices of minimizing frames. -/
theorem invariant (e : Space ≃ₗᵢ[ℝ] Space) (he : ∀ w, w ∈ L ↔ e w ∈ M)
    (h : Frame L u v) (h' : Frame M x y) :
    ‖u‖ = ‖x‖ ∧ ‖v‖ = ‖y‖ ∧ (observed 1 L u v).2.2 = (observed 1 M x y).2.2 := by
  obtain ⟨hx, hy⟩ := ThreeBoxSigns.lengths h' (map_frame e he h)
  rw [e.norm_map] at hx hy
  exact ⟨hx, hy, observed_eq e he h h' 1 1⟩

end GrossCrossings.Directional.ThreeAngleIsometry
