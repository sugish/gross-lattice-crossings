import GrossCrossings.Directional.ThreeTwoLaws
import GrossCrossings.Directional.ThreeMarkedCdf
import GrossCrossings.Directional.ThreeAngleIsometry
import GrossCrossings.Directional.ThreeShapeRatio
import GrossCrossings.Directional.ThreeLowerFrontier
import GrossCrossings.Directional.ThreeCoords

/-! # Two conditional limits from equidistribution of shapes

The primitive mean lives on actual lattices, but only the projected
measures must converge. Representatives may vary arbitrarily with the
index. Both the conditioning events and the tested observations are
constant on the fibers, including at ties.
-/

namespace GrossCrossings.Directional.ThreeShapeLaws

noncomputable section

open MeasureTheory Set Filter Topology ThreeIncidence ThreeFrameRealization
open ThreeZetaIntensity ThreeMarkedTransfer ThreeMarkContinuity ThreeTwoLaws

variable {Ω X R ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {ν : ι → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω} {l : Filter ι}
    {q : Ω → X}

omit [OpensMeasurableSpace Ω] in
private theorem descend {D G : Set Ω} {p : ℝ} {u v : Fin 3 → Ω → ℝ}
    (hq : IsOpenQuotientMap q) (hmq : Measurable q)
    (h : Tendsto (fun i => (ν i).map hmq.aemeasurable) l (𝓝 (μ.map hmq.aemeasurable)))
    (hD : MeasurableSet D) (hn : (μ : Measure Ω) (frontier D) = 0)
    (hp : 0 < p) (hmass : (μ : Measure Ω).real D = p)
    (hG : IsOpen G) (hfull : ∀ᵐ x ∂(μ : Measure Ω), x ∈ D → x ∈ G)
    (hu : ∀ j, Measurable (u j))
    (hc : ∀ j, ∀ᵐ x ∂(μ : Measure Ω), x ∈ interior D → ContinuousAt (u j) x)
    (hlaw : ThreeConditionalLower.LowerLaw μ D u)
    (heq : ∀ j, EqOn (v j) (u j) G)
    (hsat : ∀ a b, q a = q b → (a ∈ D ↔ b ∈ D))
    (hinv : ∀ a b, q a = q b → ∀ j, v j a = v j b) :
    BoxLimit ν l D p v := by
  refine ThreeShapeRatio.transfer hq hmq h hsat hn (hmass.symm ▸ hp) ?_
    (ThreeLowerFrontier.lower_congr hn hD hu hlaw hc hG hfull heq) hmass
    (ThreeLowerFrontier.lowerLaw_congr hlaw hfull heq)
  intro z _ a b hab
  simp only [mem_inter_iff, ThreeConditionalPortmanteau.box, mem_ofPred_eq,
    hsat a b hab, hinv a b hab]

/-- Theorem 1.2 in lower-box form. Here π projects moving bases to
lattices, whereas q forgets their orientation in ambient space. The
source measures need only converge after projection by q. -/
theorem limits [TopologicalSpace R]
    (Λ : Ω → Lattice) [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]
    (π : R → Ω) (hπ : IsOpenQuotientMap π)
    (L : Lattice) (e : R → (Space ≃L[ℝ] Space))
    (he : Continuous (fun r => (e r).toContinuousLinearMap))
    (hΛ : ∀ r v, v ∈ Λ (π r) ↔ (e r).symm v ∈ L)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hm : ThreeNull.FrameMean (μ : Measure Ω) (primitive ∘ Λ) primitiveIntensity)
    (hq : IsOpenQuotientMap q) (hmq : Measurable q)
    (hi : ∀ a b, q a = q b → ∃ T : Space ≃ₗᵢ[ℝ] Space, ∀ v, v ∈ Λ a ↔ T v ∈ Λ b)
    (h : Tendsto (fun i => (ν i).map hmq.aemeasurable) l (𝓝 (μ.map hmq.aemeasurable)))
    {f g : Ω → Space} (hf : ∀ ω, ThreeSaturation.Frame (Λ ω) (f ω) (g ω)) :
    let s := fun ω => ‖f ω‖
    let t := fun ω => ‖g ω‖
    let V := fun ω => angle (Λ ω) (f ω) (g ω)
    BoxLimit ν l {ω | s ω * t ω ^ 2 ≤ 1} (1 / zetaThree) (productCoords s t V) ∧
    ∀ B ∈ Ioc (0 : ℝ) 1, BoxLimit ν l {ω | t ω ≤ B}
      (B^6 / (2 * zetaThree)) (secondCoords s t V B) := by
  intro s t V
  obtain ⟨hs, ht, U, hU, hu, G, hG, hfull, hagree⟩ :=
    ThreeObservation.facts Λ π hπ L e he hΛ hc hm hf
  have hinv (a b : Ω) (hab : q a = q b) : s a = s b ∧ t a = t b ∧ V a = V b := by
    obtain ⟨T, hT⟩ := hi a b hab
    exact ThreeAngleIsometry.invariant T hT (hf a) (hf b)
  have ht0 : ∀ ω, 0 < t ω := fun ω => norm_pos_iff.mpr ((hf ω).indep.ne_zero 1)
  have hst : ∀ ω, s ω ≤ t ω := fun ω => (hf ω).ordered
  have hcont := hu.mono fun _ hw hw' => (hw hw').2
  have hmark := hu.mono fun _ hw hw' => (hw hw').1
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · refine descend hq hmq h (product_closed hs ht).measurableSet
      (measure_mono_null (product_frontier hs ht) (ThreeMarkedBoundary.product_null Λ hm hf))
      (div_pos one_pos zetaThree_pos) (ThreeCompletedLaw.product Λ hm hc hf h1 h1 h1).1
      hG hfull (ThreeCoords.product_measurable hs ht hU) (ThreeCoords.product_ae hs ht ht0 hcont)
      (ThreeMarkedCdf.product Λ hm hc hf hmark) (ThreeCoords.product_eqOn s t hagree) ?_ ?_
    · intro a b hab
      obtain ⟨h₁,h₂,_⟩ := hinv a b hab
      change s a * t a ^ 2 ≤ 1 ↔ s b * t b ^ 2 ≤ 1
      rw [h₁,h₂]
    · intro a b hab j
      obtain ⟨h₁,h₂,h₃⟩ := hinv a b hab
      fin_cases j <;> simp [productCoords, h₁, h₂, h₃]
  intro B hB
  have hsub (ω : Ω) (hw : t ω ≤ B) : s ω * t ω ^ 2 ≤ 1 :=
    mul_le_one₀ ((hst ω).trans (hw.trans hB.2)) (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hw.trans hB.2))
  refine descend hq hmq h (second_closed ht B).measurableSet
    (measure_mono_null (second_frontier ht B) (ThreeMarkedBoundary.length_null Λ hm hf B))
    (div_pos (pow_pos hB.1 _) (mul_pos zero_lt_two zetaThree_pos))
    (ThreeCompletedLaw.second Λ hm hc hf hB.1 hB.2 h1 h1 h1).1
    hG (hfull.mono fun ω hw hx => hw (hsub ω hx))
    (ThreeCoords.second_measurable hs ht hU B)
    (ThreeCoords.second_ae hs ht ht0 hst hB hcont)
    (ThreeMarkedCdf.second Λ hm hc hf hmark hB) (ThreeCoords.second_eqOn s t B hagree) ?_ ?_
  · intro a b hab
    change t a ≤ B ↔ t b ≤ B
    rw [(hinv a b hab).2.1]
  · intro a b hab j
    obtain ⟨h₁,h₂,h₃⟩ := hinv a b hab
    fin_cases j <;> simp [secondCoords, h₁, h₂, h₃]

end

end GrossCrossings.Directional.ThreeShapeLaws
