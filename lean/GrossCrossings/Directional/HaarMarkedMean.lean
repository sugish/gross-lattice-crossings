import GrossCrossings.Directional.HaarMarkedSurface
import GrossCrossings.Directional.HaarPairMean

/-! # Marked pair sums on actual lattices

The summation is over all ordered saturated pairs. The positive
completion in the half-open square is unique, even over exceptional
pairs for the first chart. We can therefore unfold pointwise.
-/
namespace GrossCrossings.Directional.HaarMarked
open MeasureTheory Set WindowBasis HaarFiber HaarUnfold ThreeZetaIntensity
open HaarGroup (Frame surfaceSL)
open ThreeFrameRealization (primitive)
open scoped ENNReal
noncomputable section

abbrev Pr (g : G 3) := ↥(primitive (lattice g))

def completion (g : G 3) (p : Pr g) : E 3 :=
  (HaarTwoOrbit.box_completion (g := g) (x := p.val.1) (y := p.val.2) p.property).choose

def basisFrame (g : G 3) (p : Pr g) : Frame 3 := ![p.val.1,p.val.2,completion g p]

theorem completion_spec (g : G 3) (p : Pr g) :
    completion g p ∈ lattice g ∧ HaarCone.D (axes 3) (basisFrame g p) = 1 ∧
      basisFrame g p ∈ box :=
  (HaarTwoOrbit.box_completion (g := g) (x := p.val.1) (y := p.val.2) p.property).choose_spec.1

private def S (g : G 3) := {γ : (Γ 3).op | γ • g ∈ columns ⁻¹' slice univ}

private def toPairs (g : G 3) : S g ≃ Pr g :=
  (HaarTwoOrbit.pairEquiv g univ).trans
    ⟨fun p => ⟨p.val,p.property.1⟩, fun p => ⟨p.val,p.property,mem_univ _⟩,
      fun _ => rfl, fun _ => rfl⟩

private theorem toPairs_frame (g : G 3) (γ : S g) :
    basisFrame g (toPairs g γ) = columns (γ.val • g) := by
  let A := columns (γ.val • g)
  have hv : ![A 0,A 1,A 2] = A := by
    funext i
    fin_cases i <;> rfl
  have hA : A 2 ∈ lattice g ∧ HaarTwoOrbit.height (A 0) (A 1) (A 2) = 1 ∧
      ![A 0,A 1,A 2] ∈ box := by
    refine ⟨(orbit_iff g γ.val.val.unop).mpr γ.val.property 2, ?_⟩
    rw [HaarTwoOrbit.height, hv]
    exact ⟨det_columns _,γ.property.1⟩
  have hz : completion g (toPairs g γ) = A 2 :=
    (HaarTwoOrbit.box_completion (g := g) (x := A 0) (y := A 1)
      (toPairs g γ).property).unique (completion_spec g (toPairs g γ)) hA
  change ![A 0,A 1,completion g (toPairs g γ)] = A
  rw [hz,hv]

theorem orbit (g : G 3) (f : Frame 3 → ℝ≥0∞) :
    (∑' p : Pr g, f (basisFrame g p)) =
      ∑' γ : (Γ 3).op, box.indicator f (columns (γ • g)) := by
  let F (γ : (Γ 3).op) := f (columns (γ • g))
  calc
    _ = ∑' γ : S g, f (basisFrame g (toPairs g γ)) :=
      ((toPairs g).tsum_eq (fun p => f (basisFrame g p))).symm
    _ = ∑' γ : S g, F γ.val := tsum_congr fun γ => congrArg f (toPairs_frame g γ)
    _ = ∑' γ : (Γ 3).op, (S g).indicator F γ := tsum_subtype (S g) F
    _ = _ := by
      apply tsum_congr
      intro γ
      have he : γ ∈ S g ↔ columns (γ • g) ∈ box :=
        ⟨fun h => h.1, fun h => ⟨h,mem_univ _⟩⟩
      by_cases h : γ ∈ S g
      · rw [indicator_of_mem h,indicator_of_mem (he.mp h)]
      rw [indicator_of_notMem h,indicator_of_notMem (mt he.mpr h)]

variable [MeasurableSpace (G 3)] [BorelSpace (G 3)] {D : Set (G 3)}

/-- Weighted unfolding over the unique pivot completion of each primitive pair. -/
theorem weighted (hD : IsFundamentalDomain (Γ 3).op D (surfaceSL 3))
    {f : Frame 3 → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun g : G 3 => ∑' p : Pr g, f (basisFrame g p)) ∧
      (∫⁻ g, ∑' p : Pr g, f (basisFrame g p) ∂HaarLaw.probability D) =
        primitiveIntensity * ∫⁻ A, box.indicator f A ∂HaarCone.surface (axes 3) := by
  have : Countable (Γ 3) := countable_group 3
  have := HaarGroup.surfaceSL_right (by decide : 0 < 3)
  have hb := hf.indicator measurable_box
  have hc : Measurable (columns (n := 3)) := HaarGroup.continuous_columns.measurable
  have ht : Measurable (fun g : G 3 => box.indicator f (columns g)) := hb.comp hc
  simp_rw [orbit]
  refine ⟨Measurable.tsum (fun γ => ht.comp (measurable_const_smul γ)), ?_⟩
  rw [HaarLaw.probability, HaarEdge.normalized, lintegral_smul_measure, smul_eq_mul,
    HaarPair.inverse_mass hD, right_average hD ht]
  have hp : MeasurePreserving columns (surfaceSL 3) (HaarCone.surface (axes 3)) :=
    ⟨hc,HaarGroup.surfaceSL_map (by decide : 0 < 3)⟩
  rw [hp.lintegral_comp hb]

/-- The primitive pair formula with the Cramer mark in the unit square. -/
theorem pivot_mean (hD : IsFundamentalDomain (Γ 3).op D (surfaceSL 3))
    {f : Pair × Mark → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun g : G 3 => ∑' p : Pr g, f (p.val,pivot (basisFrame g p))) ∧
      (∫⁻ g, ∑' p : Pr g, f (p.val,pivot (basisFrame g p)) ∂HaarLaw.probability D) =
        primitiveIntensity * ∫⁻ p, avg f p := by
  have hm : Measurable (fun A => f (pair A,pivot A)) :=
    hf.comp (measurable_pair.prodMk measurable_pivot)
  rw [← surface_integral hf]
  exact weighted hD hm

end
end GrossCrossings.Directional.HaarMarked
