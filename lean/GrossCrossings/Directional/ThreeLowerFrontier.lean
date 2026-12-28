import GrossCrossings.Directional.ThreeConditionalLower

/-!
# Null frontiers of marked events from lower boxes

A change of the coordinate convention on an exceptional set is allowed
when both conventions coincide on an open set of full conditional mass.
This local agreement protects the boundary, which need not be preserved
under arbitrary almost-everywhere modifications.
-/

namespace GrossCrossings.Directional.ThreeLowerFrontier

open MeasureTheory Set Filter Topology ThreeConditionalLower ThreeConditionalPortmanteau

noncomputable section

variable {Ω J : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [Fintype J]
    {μ : ProbabilityMeasure Ω} {E G : Set Ω} {f v : J → Ω → ℝ}
    (hE : (μ : Measure Ω) (frontier E) = 0)
    (hmE : MeasurableSet E) (hmeas : ∀ j, Measurable (f j))
    (hlaw : LowerLaw μ E f)
    (hf : ∀ j, ∀ᵐ x ∂(μ : Measure Ω), x ∈ interior E → ContinuousAt (f j) x)

include hE hmE hmeas hlaw hf

/-- Lower boxes of the original coordinates are continuity sets after
intersection with E, even at a threshold equal to zero or one. -/
theorem lower (b : J → ℝ) (hb : ∀ j, b j ∈ Icc 0 1) :
    (μ : Measure Ω) (frontier (E ∩ box f (fun _ => 0) b)) = 0 := by
  apply null_inter hE
  have hzero (j : J) := no_atom hmE hmeas hlaw j (c := 0) ⟨le_rfl, zero_le_one⟩
  have htop (j : J) := no_atom hmE hmeas hlaw j (hb j)
  filter_upwards [ae_all_iff.mpr hf, ae_all_iff.mpr hzero, ae_all_iff.mpr htop]
    with x hx hz ht hi
  exact off_faces (fun j => hx j hi)
    (fun j => ⟨hz j (interior_subset hi), ht j (interior_subset hi)⟩)

/-- No measurability assumption on v. At almost every point of the
interior of E the old and new coordinates agree on a neighborhood. -/
theorem lower_congr (hG : IsOpen G)
    (hfull : ∀ᵐ x ∂(μ : Measure Ω), x ∈ E → x ∈ G)
    (heq : ∀ j, EqOn (v j) (f j) G) (b : J → ℝ) (hb : ∀ j, b j ∈ Icc 0 1) :
    (μ : Measure Ω) (frontier (E ∩ box v (fun _ => 0) b)) = 0 := by
  apply null_inter hE
  have hzero (j : J) := no_atom hmE hmeas hlaw j (c := 0) ⟨le_rfl, zero_le_one⟩
  have htop (j : J) := no_atom hmE hmeas hlaw j (hb j)
  filter_upwards [ae_all_iff.mpr hf, ae_all_iff.mpr hzero, ae_all_iff.mpr htop,
    hfull] with x hx hz ht hg hi
  have he : x ∈ E := interior_subset hi
  have hxg := hg he
  apply off_faces
  · intro j
    change Tendsto (v j) (𝓝 x) (𝓝 (v j x))
    rw [heq j hxg]
    apply (hx j hi).tendsto.congr'
    filter_upwards [hG.mem_nhds hxg] with y hy
    exact (heq j hy).symm
  · intro j
    rw [heq j hxg]
    exact ⟨hz j he, ht j he⟩

omit hE hmE hmeas hf [TopologicalSpace Ω] in
/-- Equality of the laws alone needs only almost-everywhere agreement.
The set of agreement need not be open for this statement. -/
theorem lowerLaw_congr (hfull : ∀ᵐ x ∂(μ : Measure Ω), x ∈ E → x ∈ G)
    (heq : ∀ j, EqOn (v j) (f j) G) : LowerLaw μ E v := by
  intro b hb
  refine Eq.trans ?_ (hlaw b hb)
  apply measureReal_congr
  filter_upwards [hfull] with x hx
  apply propext
  constructor
  · rintro ⟨he, hv⟩
    refine ⟨he, fun j => ?_⟩
    change f j x ∈ Icc 0 (b j)
    rw [← heq j (hx he)]
    exact hv j
  · rintro ⟨he, hv⟩
    refine ⟨he, fun j => ?_⟩
    change v j x ∈ Icc 0 (b j)
    rw [heq j (hx he)]
    exact hv j

end

end GrossCrossings.Directional.ThreeLowerFrontier
