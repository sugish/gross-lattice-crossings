import GrossCrossings.Directional.LensMotionLabel30
import GrossCrossings.Directional.LensSphere31
import GrossCrossings.Directional.LensTC30

/-! # Continuous root labels from an arbitrary finite cover by motion planners

A lifted path starts at x and ends at a lift of the orbit of y. Its label
takes that endpoint to y. Thus it transforms by the difference character
under the two independent scalar actions. The sign is fixed here before
weights are assigned or two planning domains are paired.
-/

noncomputable section

namespace GrossCrossings.Directional.LensPlannerRoot52

open LensSphere31

variable {p n k : ℕ}

theorem continuous_root {V : Type*} [TopologicalSpace V] {l : V → C p}
    (hl : IsLocallyConstant l) : Continuous fun z => ((l z).val : ℂ) :=
  (hl.comp (fun c : C p => (c.val : ℂ))).continuous

variable [NeZero p]

private abbrev orbit (p n : ℕ) [NeZero p] : S n → L p n :=
  Quotient.mk (MulAction.orbitRel (C p) (S n))

/-- Pull every planner back to the product of spheres. The domains
are invariant open sets covering the product. Membership proofs at
the input and at its translate are independent. -/
theorem labels (hc : LensTC30.Cover (L p n) k) :
    ∃ U : Fin k → Set (S n × S n), ∃ l : ∀ i, U i → C p,
      (∀ i, IsOpen (U i)) ∧ (∀ z, ∃ i, z ∈ U i) ∧
      (∀ i (a b : C p) (x y : S n), (x,y) ∈ U i → (a • x,b • y) ∈ U i) ∧
      (∀ i, IsLocallyConstant (l i)) ∧
      ∀ i (a b : C p) (x y : S n) (h : (x,y) ∈ U i) (h' : (a • x,b • y) ∈ U i),
        l i ⟨(a • x,b • y),h'⟩ = (a⁻¹*b) * l i ⟨(x,y),h⟩ := by
  obtain ⟨W,ho,hP,hW⟩ := hc
  let π (z : S n × S n) := (orbit p n z.1,orbit p n z.2)
  have hπ : Continuous π :=
    ((covering p n).continuous.comp continuous_fst).prodMk
      ((covering p n).continuous.comp continuous_snd)
  let U (i : Fin k) := π ⁻¹' W i
  have hU (i) (a b : C p) (x y : S n) (h : (x,y) ∈ U i) : (a • x,b • y) ∈ U i := by
    have he : π (a • x,b • y) = π (x,y) :=
      Prod.ext ((covering p n).map_smul a) ((covering p n).map_smul b)
    change π (a • x,b • y) ∈ W i
    rw [he]
    exact h
  have lift (i) : ∃ l : U i → C p, IsLocallyConstant l ∧
      ∀ (a b : C p) (x y : S n) (h : (x,y) ∈ U i) (h' : (a • x,b • y) ∈ U i),
        l ⟨(a • x,b • y),h'⟩ = (a⁻¹*b) * l ⟨(x,y),h⟩ := by
    obtain ⟨P,hc,h₀,h₁⟩ := hP i
    exact LensMotionLabel30.exists_motion_label (covering p n) P hc h₀ h₁
  choose l hl he using lift
  exact ⟨U,l,fun i => (ho i).preimage hπ,fun z => hW (π z),hU,hl,he⟩

#print axioms continuous_root
#print axioms labels

end GrossCrossings.Directional.LensPlannerRoot52
