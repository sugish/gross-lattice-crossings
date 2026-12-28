import GrossCrossings.Directional.ThreeChartAngle

/-!
# Primitive pairs on a moving lattice

A continuously varying family of real linear equivalences carries the
fixed primitive pairs to continuous labels of all moving primitive pairs.
Only continuity at each fixed vector is needed. Neither orthogonality nor
an extra choice of basis for a plane is required.
-/

namespace GrossCrossings.Directional.ThreeMovingLabels

open ThreeIncidence ThreeFrameRealization

noncomputable section

variable {L T : Lattice} {x y z : Space}

private theorem real_span (e : Space ≃ₗ[ℝ] Space) :
    e z ∈ Submodule.span ℝ ({e x, e y} : Set Space) ↔
    z ∈ Submodule.span ℝ ({x, y} : Set Space) := by
  simp only [Submodule.mem_span_pair, ← map_smul, ← map_add, e.injective.eq_iff]

private theorem integer_span (e : Space ≃ₗ[ℝ] Space) :
    e z ∈ Submodule.span ℤ ({e x, e y} : Set Space) ↔
    z ∈ Submodule.span ℤ ({x, y} : Set Space) := by
  simp only [Submodule.mem_span_pair, ← map_zsmul, ← map_add, e.injective.eq_iff]

/-- A primitive pair spans the full integral section of its real plane.
The equivalence respects both the section and the integral span. -/
theorem primitive_map (e : Space ≃ₗ[ℝ] Space)
    (hL : ∀ v, v ∈ T ↔ e.symm v ∈ L) (hp : (x, y) ∈ primitive L) :
    (e x, e y) ∈ primitive T := by
  have he (v : Space) : e v ∈ T ↔ v ∈ L := by rw [hL, e.symm_apply_apply]
  refine ⟨(he x).mpr hp.1, (he y).mpr hp.2.1, ?_, ?_⟩
  · have hx : x ≠ 0 := hp.2.2.1.ne_zero 0
    have hx' : e x ≠ 0 := by simpa using hx
    apply (LinearIndependent.pair_iff' hx').mpr
    intro a ha
    apply (LinearIndependent.pair_iff' hx).mp hp.2.2.1 a
    exact e.injective (by rw [map_smul, ha])
  · ext u
    obtain ⟨v, rfl⟩ := e.surjective u
    change (e v ∈ T ∧ e v ∈ Submodule.span ℝ ({e x, e y} : Set Space)) ↔
      e v ∈ Submodule.span ℤ ({e x, e y} : Set Space)
    rw [he, real_span, integer_span]
    exact SetLike.ext_iff.mp hp.2.2.2 v

/-- Pulling back by the inverse equivalence proves that no pair is missed. -/
theorem primitive_iff (e : Space ≃ₗ[ℝ] Space)
    (hL : ∀ v, v ∈ T ↔ e.symm v ∈ L) :
    (x, y) ∈ primitive T ↔ (e.symm x, e.symm y) ∈ primitive L := by
  constructor
  · exact primitive_map e.symm (fun v => by rw [e.symm_symm, hL, e.symm_apply_apply])
  · intro h
    simpa only [e.apply_symm_apply] using primitive_map e hL h

variable {Ω : Type*}

/-- First and second labels are indexed by the same fixed primitive pair. -/
def left (L : Lattice) (e : Ω → (Space ≃ₗ[ℝ] Space)) (i : ↥(primitive L)) (ω : Ω) : Space :=
  e ω i.val.1

def right (L : Lattice) (e : Ω → (Space ≃ₗ[ℝ] Space)) (i : ↥(primitive L)) (ω : Ω) : Space :=
  e ω i.val.2

theorem labelling [TopologicalSpace Ω] (L : Lattice) (Λ : Ω → Lattice)
    (e : Ω → (Space ≃ₗ[ℝ] Space)) (hc : ∀ v, Continuous (fun ω => e ω v))
    (hL : ∀ ω v, v ∈ Λ ω ↔ (e ω).symm v ∈ L) :
    ThreeChartAngle.Labelling Λ (left L e) (right L e) where
  left i := hc i.val.1
  right i := hc i.val.2
  all ω := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨i, h⟩
      rw [← h]
      exact primitive_map (e ω) (hL ω) i.property
    · intro hp
      refine ⟨⟨((e ω).symm x, (e ω).symm y), (primitive_iff (e ω) (hL ω)).mp hp⟩, ?_⟩
      simp only [left, right, LinearEquiv.apply_symm_apply]

end

end GrossCrossings.Directional.ThreeMovingLabels
