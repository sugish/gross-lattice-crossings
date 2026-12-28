import GrossCrossings.Directional.ThreePrimitiveLaw

/-!
# Almost sure uniqueness of every lattice length up to sign

A pair of independent vectors, possibly of index greater than one,
has integer coordinates in a primitive frame of its plane. For each
nonsingular integer change of coordinates the equal-length locus pulls
back to a null set. We apply the primitive-frame mean to all of these
sets before choosing a frame in a given lattice.
-/

namespace GrossCrossings.Directional.WindowTies

open MeasureTheory ThreeIncidence ThreeNull ThreeFrameRealization
open scoped ENNReal

noncomputable section

private def mix (a b c d : ℝ) : E × E →ₗ[ℝ] E × E :=
  (a • LinearMap.fst ℝ E E + b • LinearMap.snd ℝ E E).prod
    (c • LinearMap.fst ℝ E E + d • LinearMap.snd ℝ E E)

private theorem adj_left (a b c d : ℝ) (p : E × E) :
    d • (mix a b c d p).1 + (-b) • (mix a b c d p).2 =
      (a * d - b * c) • p.1 := by
  change d • (a • p.1 + b • p.2) + (-b) • (c • p.1 + d • p.2) = _
  module

private theorem adj_right (a b c d : ℝ) (p : E × E) :
    (-c) • (mix a b c d p).1 + a • (mix a b c d p).2 =
      (a * d - b * c) • p.2 := by
  change (-c) • (a • p.1 + b • p.2) + a • (c • p.1 + d • p.2) = _
  module

private theorem injective_mix {a b c d : ℝ} (h : a * d - b * c ≠ 0) :
    Function.Injective (mix a b c d) := by
  intro p q hpq
  apply Prod.ext
  · apply smul_right_injective E h
    change (a * d - b * c) • p.1 = (a * d - b * c) • q.1
    rw [← adj_left, ← adj_left, hpq]
  · apply smul_right_injective E h
    change (a * d - b * c) • p.2 = (a * d - b * c) • q.2
    rw [← adj_right, ← adj_right, hpq]

private theorem det_ne {a b c d : ℝ} {p : E × E}
    (hi : LinearIndependent ℝ ![(mix a b c d p).1, (mix a b c d p).2]) :
    a * d - b * c ≠ 0 := by
  intro he
  have h1 := adj_left a b c d p
  have h2 := adj_right a b c d p
  rw [he, zero_smul] at h1 h2
  obtain ⟨_,hb⟩ := LinearIndependent.pair_iff.mp hi _ _ h1
  obtain ⟨_,ha⟩ := LinearIndependent.pair_iff.mp hi _ _ h2
  apply hi.ne_zero 0
  change a • p.1 + b • p.2 = 0
  rw [ha, neg_eq_zero.mp hb, zero_smul, zero_smul, add_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {intensity : ℝ≥0∞}

/-- For a fixed change of coordinates the nullity is a linear change of
variables in six dimensions. We only need the equal-length part of vertical. -/
private theorem avoid_mix (Λ : Ω → Lattice)
    (hm : FrameMean μ (primitive ∘ Λ) intensity) (a b c d : ℤ) :
    ∀ᵐ ω ∂μ, ∀ p ∈ primitive (Λ ω),
      LinearIndependent ℝ ![(mix a b c d p).1, (mix a b c d p).2] →
      ‖(mix a b c d p).1‖ ≠ ‖(mix a b c d p).2‖ := by
  by_cases h : (a:ℝ) * d - b * c ≠ 0
  · let f := mix a b c d
    have hmeas : MeasurableSet (f ⁻¹' vertical 0) :=
      (vertical_closed 0).measurableSet.preimage f.continuous_of_finiteDimensional.measurable
    have hnull : volume (f ⁻¹' vertical 0) = 0 := by
      let e := LinearEquiv.ofInjectiveEndo f (injective_mix h)
      have : Measure.IsAddHaarMeasure (volume : Measure (E × E)) := by
        rw [Measure.volume_eq_prod]
        infer_instance
      change volume (e ⁻¹' vertical 0) = 0
      rw [Measure.addHaar_preimage_linearEquiv, vertical_null, mul_zero]
    filter_upwards [hm.ae_avoid hmeas hnull] with ω hω p hp _ he
    exact hω p hp (Or.inl (Or.inl (Or.inl he)))
  exact Filter.Eventually.of_forall fun _ _ _ hi => (h (det_ne hi)).elim

private theorem independent_of_tie {x y : E} (he : ‖x‖ = ‖y‖)
    (h : ¬ (x = y ∨ x = -y)) : LinearIndependent ℝ ![x,y] := by
  have hx : x ≠ 0 := by
    intro hx
    have hy : y = 0 := norm_eq_zero.mp (by rw [← he, hx, norm_zero])
    exact h (Or.inl (hx.trans hy.symm))
  rw [LinearIndependent.pair_iff' hx]
  intro a ha
  have habs : |a| = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hx)
    rw [one_mul, ← Real.norm_eq_abs, ← norm_smul, ha, he]
  apply h
  rcases le_total 0 a with ha' | ha'
  · rw [abs_of_nonneg ha'] at habs
    exact Or.inl (by rw [← ha, habs, one_smul])
  · rw [abs_of_nonpos ha'] at habs
    exact Or.inr (by rw [← ha, ← neg_smul, habs, one_smul])

/-- No equal length at distinct unoriented vectors in a discrete sample
satisfying the primitive-frame mean. Multiples and zero are included. -/
theorem ae_unique (Λ : Ω → Lattice) [∀ ω, DiscreteTopology (Λ ω)]
    (hm : FrameMean μ (primitive ∘ Λ) intensity) :
    ∀ᵐ ω ∂μ, ∀ x ∈ Λ ω, ∀ y ∈ Λ ω, ‖x‖ = ‖y‖ → x = y ∨ x = -y := by
  have hu := ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun b =>
    ae_all_iff.mpr (fun c => ae_all_iff.mpr (fun d => avoid_mix Λ hm a b c d))))
  filter_upwards [hu] with ω hω x hx y hy he
  by_contra h
  have hi := independent_of_tie he h
  have hw : ThreePlaneUnique.plane x y ∈ ThreePlaneUnique.planes (Λ ω) ‖x‖ ‖x‖ :=
    ⟨x,hx,y,hy,hi,le_rfl,he.ge,rfl⟩
  obtain ⟨p,hp,hplane⟩ := ThreeIncidence.exists_frame le_rfl hw
  have hprim := ThreePrimitiveLaw.primitive_of_frame hp
  have hspan (z : E) (hz : z ∈ Λ ω) (hz' : z ∈ ThreePlaneUnique.plane x y) :
      ∃ a b : ℤ, a • p.1 + b • p.2 = z := by
    rw [← hplane] at hz'
    unfold spanPair ThreePlaneUnique.plane at hz'
    rw [Matrix.range_cons_cons_empty] at hz'
    have hz'' : z ∈ ThreeSaturation.plane (Λ ω) p.1 p.2 := ⟨hz, hz'⟩
    rw [hprim.2.2.2, Submodule.mem_span_pair] at hz''
    exact hz''
  obtain ⟨a,b,ha⟩ := hspan x hx (by
    rw [ThreePlaneUnique.plane, Matrix.range_cons_cons_empty]
    exact Submodule.subset_span (by simp))
  obtain ⟨c,d,hc⟩ := hspan y hy (by
    rw [ThreePlaneUnique.plane, Matrix.range_cons_cons_empty]
    exact Submodule.subset_span (by simp))
  have hmx : (mix a b c d p).1 = x := by
    change (a:ℝ) • p.1 + (b:ℝ) • p.2 = x
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ha]
  have hmy : (mix a b c d p).2 = y := by
    change (c:ℝ) • p.1 + (d:ℝ) • p.2 = y
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, hc]
  have hne := hω a b c d p hprim
  rw [hmx,hmy] at hne
  exact hne hi he

end
end GrossCrossings.Directional.WindowTies
