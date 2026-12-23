import GrossCrossings.Directional.ThreePlaneMeasurable
import GrossCrossings.Directional.ThreeSectionVolume
import GrossCrossings.Directional.ThreeRadialVolume
import GrossCrossings.Directional.ThreeZetaIntensity

/-! # Joint lower tail with the Euclidean volume and constants evaluated

The limiting ensemble is on actual lattices with a complete probability
measure. Convergence is needed only for the laws of the two lengths.
The primitive-frame mean and the arithmetic convergence are inputs.
-/

namespace GrossCrossings.Directional.ThreeEvaluatedLaw

noncomputable section

open Filter MeasureTheory Topology ThreeIncidence ThreeZetaIntensity
open ThreeFrameRealization ThreeJointLaw

theorem sector : ThreePrimitiveLaw.SectorVolume primitiveIntensity zetaThree :=
  sectorVolume fun _ _ ha hab =>
    ThreeRadialVolume.sector_real ha.le hab fun _ hx hb =>
      ThreeSectionVolume.volume_slice hx hb

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (Λ : Ω → Lattice) [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]
    (μ : ProbabilityMeasure Ω) [(μ : Measure Ω).IsOpenPosMeasure]
    [(μ : Measure Ω).IsComplete]
    {ι : Type*} {l : Filter ι}
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, Countable (X i)]
    [∀ i, MeasurableSingletonClass (X i)]
    (Γ : ∀ i, X i → Lattice) [∀ i x, DiscreteTopology (Γ i x)]
    [∀ i x, IsZLattice ℝ (Γ i x)] (ν : ∀ i, ProbabilityMeasure (X i))

variable (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hm : ThreeNull.FrameMean (μ : Measure Ω) (primitive ∘ Λ) primitiveIntensity)
    (π : ThreeOpenFrames.Bases → Ω)
    (ho : IsOpenMap π) (hp : ∀ p : ThreeOpenFrames.Bases, ∀ i, p.val i ∈ Λ (π p))
    (hweak : Tendsto (fun i => law (Γ i) (ν i) (planeMeasurable_of_countable (Γ i))) l
      (𝓝 (law Λ μ (ThreePlaneMeasurable.planeMeasurable Λ hm))))

include hc hm ho hp hweak

/-- All countable samples may have ties. The boundary belongs to the equality region. -/
theorem samples {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun i => (ν i : Measure (X i)).real {x | jointEvent (Γ i x) a b}) l
      (𝓝 ((μ : Measure Ω).real {ω | jointEvent (Λ ω) a b})) ∧
    (μ : Measure Ω).real {ω | jointEvent (Λ ω) a b} ≤ J a b zetaThree ∧
    ((μ : Measure Ω).real {ω | jointEvent (Λ ω) a b} = J a b zetaThree ↔ a*b^2 ≤ 1) ∧
    ((μ : Measure Ω).real {ω | jointEvent (Λ ω) a b} < J a b zetaThree ↔ 1 < a*b^2) :=
  ThreePrimitiveLaw.samples Λ μ Γ ν (fun i => planeMeasurable_of_countable (Γ i))
    zetaThree_pos hc (ThreePlaneMeasurable.planeMeasurable Λ hm) hm sector π ho hp hweak ha hab

/-- The two probabilities on page one, including the conditional probability
as a ratio. The denominators are eventually positive. -/
theorem unit_ball :
    let F := fun a i => (ν i : Measure (X i)).real {x | jointEvent (Γ i x) a 1}
    Tendsto (F 1) l (𝓝 (1 / (2 * zetaThree))) ∧
    (∀ᶠ i in l, 0 < F 1 i) ∧
    Tendsto (fun i => F (1/2) i / F 1 i) l (𝓝 (5 / 32)) := by
  let F := fun a i => (ν i : Measure (X i)).real {x | jointEvent (Γ i x) a 1}
  have h (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
      Tendsto (F a) l (𝓝 (J a 1 zetaThree)) := by
    obtain ⟨ht, _, he, _⟩ := samples Λ μ Γ ν hc hm π ho hp hweak ha ha1
    rw [he.mpr (by simpa using ha1)] at ht
    exact ht
  have hu := h 1 one_pos le_rfl
  have hj : J 1 1 zetaThree = 1 / (2 * zetaThree) := by unfold J; ring
  rw [hj] at hu
  have hZ := zetaThree_pos
  have hpos : 0 < 1 / (2 * zetaThree) := by positivity
  refine ⟨hu, hu.eventually (lt_mem_nhds hpos), ?_⟩
  have hr := (h (1 / 2) (by norm_num) (by norm_num)).div hu hpos.ne'
  have he : J (1/2) 1 zetaThree / (1 / (2 * zetaThree)) = 5 / 32 := by
    unfold J
    field_simp
    ring
  rw [he] at hr
  exact hr

end

end GrossCrossings.Directional.ThreeEvaluatedLaw
