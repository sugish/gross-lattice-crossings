import GrossCrossings.Directional.ThreeCompletedLaw
import GrossCrossings.Directional.ThreeConditionalTransfer
import GrossCrossings.Directional.ThreeMarkedBoundary
import GrossCrossings.Directional.ThreeTransferReplace

/-! # Fixed conditional boxes under weak convergence

The reference angle U is measurable and regular on the relevant open
locus. A different rule V can be used on every sample. Agreement with U
on an open set of full conditional mass suffices, even at moving atoms.
-/

namespace GrossCrossings.Directional.ThreeMarkedTransfer

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology ThreeIncidence
open ThreeMarkPerturb ThreeFrameRealization ThreeZetaIntensity
open ThreeMarkContinuity ThreeConditionalPortmanteau

variable {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]

/-- The limiting mass, eventual positivity, and all fixed lower boxes. -/
def BoxLimit (ν : ι → ProbabilityMeasure Ω) (l : Filter ι)
    (D : Set Ω) (p : ℝ) (F : Fin 3 → Ω → ℝ) : Prop :=
  Tendsto (fun i => (ν i : Measure Ω).real D) l (𝓝 p) ∧
  (∀ᶠ i in l, 0 < (ν i : Measure Ω).real D) ∧
  ∀ b : Fin 3 → ℝ, (∀ j, b j ∈ Icc 0 1) →
    Tendsto (fun i => conditional (ν i) D (box F (fun _ => 0) b)) l (𝓝 (∏ j, b j))

variable {ν : ι → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω} {l : Filter ι}
    (Λ : Ω → Lattice) [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]
    {f g : Ω → Space} {U V : Ω → ℝ} {G : Set Ω}
    (h : Tendsto ν l (𝓝 μ))
    (hm : ThreeNull.FrameMean (μ : Measure Ω) (primitive ∘ Λ) primitiveIntensity)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hf : ∀ ω, ThreeSaturation.Frame (Λ ω) (f ω) (g ω))
    (hs : Continuous (fun ω => ‖f ω‖)) (ht : Continuous (fun ω => ‖g ω‖))
    (hU : Measurable U)
    (hu : ∀ᵐ ω ∂(μ : Measure Ω), ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1 →
      U ω = mark (f ω) (g ω) ∧ ContinuousAt U ω)
    (hG : IsOpen G)
    (hfull : ∀ᵐ ω ∂(μ : Measure Ω), ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1 → ω ∈ G)
    (he : ∀ ω ∈ G, U ω = V ω)

include h hm hc hf hs ht hU hu hG hfull he

theorem product :
    BoxLimit ν l {ω | ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1} (1 / zetaThree)
      (productCoords (fun ω => ‖f ω‖) (fun ω => ‖g ω‖) V) := by
  have hD := product_closed hs ht
  have h0 := ThreeMarkedBoundary.product_null Λ hm hf
  have hfr := measure_mono_null (product_frontier hs ht) h0
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hmass := (ThreeCompletedLaw.product Λ hm hc hf h1 h1 h1).1
  have hp := event h hfr
  rw [hmass] at hp
  have hpos := div_pos one_pos zetaThree_pos
  refine ⟨hp, hp.eventually (lt_mem_nhds hpos), ?_⟩
  intro b hb
  have hp' := hpos
  rw [← hmass] at hp'
  have ht0 : ∀ ω, 0 < ‖g ω‖ := fun ω => norm_pos_iff.mpr ((hf ω).indep.ne_zero 1)
  refine ThreeTransferReplace.transfer h hD hfr hp' hG hfull he
    (fun ω => (‖f ω‖ / ‖g ω‖)^2) (fun ω => (‖f ω‖ * ‖g ω‖^2)^2) b ?_
  refine (ThreeConditionalTransfer.product h hs ht ht0 hU
    (hu.mono fun _ hw hw' => (hw hw').2) h0 ?_ b hb).2
  intro X hX Y hY c hC
  exact (ThreeMarkReplacement.closedBox_congr hD.measurableSet
    (hu.mono fun _ hw hw' => (hw hw').1) _ _ X Y c).trans
    (ThreeCompletedLaw.product Λ hm hc hf hX hY hC).2

theorem second {B : ℝ} (hB : B ∈ Ioc 0 1) :
    BoxLimit ν l {ω | ‖g ω‖ ≤ B} (B^6 / (2 * zetaThree))
      (secondCoords (fun ω => ‖f ω‖) (fun ω => ‖g ω‖) V B) := by
  have hD := second_closed ht B
  have h0 := ThreeMarkedBoundary.length_null Λ hm hf B
  have hfr := measure_mono_null (second_frontier ht B) h0
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hmass := (ThreeCompletedLaw.second Λ hm hc hf hB.1 hB.2 h1 h1 h1).1
  have hp := event h hfr
  rw [hmass] at hp
  have hpos : 0 < B^6 / (2 * zetaThree) :=
    div_pos (pow_pos hB.1 _) (mul_pos zero_lt_two zetaThree_pos)
  refine ⟨hp, hp.eventually (lt_mem_nhds hpos), ?_⟩
  intro b hb
  have hp' := hpos
  rw [← hmass] at hp'
  have ht0 : ∀ ω, 0 < ‖g ω‖ := fun ω => norm_pos_iff.mpr ((hf ω).indep.ne_zero 1)
  have hsub (ω : Ω) (hw : ‖g ω‖ ≤ B) : ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1 :=
    mul_le_one₀ ((hf ω).ordered.trans (hw.trans hB.2)) (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hw.trans hB.2))
  refine ThreeTransferReplace.transfer h hD hfr hp' hG
    (hfull.mono fun ω hw hx => hw (hsub ω hx)) he
    (fun ω => (‖f ω‖ / ‖g ω‖)^4) (fun ω => (‖g ω‖ / B)^6) b ?_
  refine (ThreeConditionalTransfer.second h hs ht ht0 hU
    (hu.mono fun _ hw hw' => (hw hw').2) hB (fun ω => (hf ω).ordered) h0 ?_ b hb).2
  intro X hX Y hY c hC
  exact (ThreeMarkReplacement.closedBox_congr hD.measurableSet
    (hu.mono fun ω hw hw' => (hw (hsub ω hw')).1) _ _ X Y c).trans
    (ThreeCompletedLaw.second Λ hm hc hf hB.1 hB.2 hX hY hC).2

end

end GrossCrossings.Directional.ThreeMarkedTransfer
