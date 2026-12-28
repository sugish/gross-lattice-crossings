import GrossCrossings.Directional.WindowRigidity
import GrossCrossings.Directional.WindowStrict
import GrossCrossings.Directional.WindowRectTransfer

/-!
# Exact first correction window and the limit for finite ensembles

The first formula applies on the closed window and requires neither a
full-support hypothesis nor an open projection. The converse uses both.
The sample statements start from weak convergence of the three lengths.
The samples themselves need no genericity, mean identity or open support.
-/

namespace GrossCrossings.Directional.WindowFinalThree

noncomputable section

open MeasureTheory Filter Topology ThreeIncidence ThreeZetaIntensity
open ThreeOpenFrames (Bases)
open WindowRectTransfer (law)

variable {Ω : Type*} [MeasurableSpace Ω] (Λ : Ω → Lattice)
    [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]
    {a b : ℝ}

section Reference

variable {μ : Measure Ω} [IsFiniteMeasure μ] [μ.IsComplete]
    (hu : ∀ᵐ ω ∂μ, ZLattice.covolume (Λ ω) = 1)
    (hm : ThreeNull.FrameMean μ (ThreeFrameRealization.primitive ∘ Λ) primitiveIntensity)

include hu hm

/-- A joint first-and-second-minimum rectangle and its corrections by
the first-and-third and second-and-third rectangles. -/
theorem rectangle (ha : 0 < a) (hab : a ≤ b) (hmax : b ^ 3 ≤ 2 / Real.sqrt 3) :
    μ.real {ω | jointEvent (Λ ω) a b} +
      μ.real {ω | jointEvent (Λ ω) a b ∧ triple (Λ ω) b b} +
      μ.real {ω | jointEvent (Λ ω) a a ∧ triple (Λ ω) b b} =
      ThreeJointLaw.J a b zetaThree := by
  apply WindowRect.correction_closed Λ ha hab hm
  filter_upwards [hu] with ω hω
  intro t ht htb
  exact WindowRigidity.lines hω ((pow_lt_pow_left₀ htb ht.le (by decide : 3 ≠ 0)).trans_le hmax)

variable [TopologicalSpace Ω] [μ.IsOpenPosMeasure]
    (π : Bases → Ω) (ho : IsOpenMap π) (hp : ∀ p : Bases, ∀ i, p.val i ∈ Λ (π p))

include ho hp

/-- A sharp endpoint including the equality case. -/
theorem diagonal_iff (hb : 0 < b) :
    μ.real {ω | jointEvent (Λ ω) b b} =
        b ^ 6 / (2 * zetaThree) - 2 * μ.real {ω | triple (Λ ω) b b} ↔
      b ^ 3 ≤ 2 / Real.sqrt 3 := by
  constructor
  · intro he
    exact le_of_not_gt fun h => (WindowStrict.strict_above Λ π ho hp hb h hm).ne he
  exact WindowRigidity.correction Λ hu hm hb

/-- The endpoint is sharp for *simultaneous* validity in all first
cutoffs. No converse for a single off-diagonal rectangle is asserted. -/
theorem rectangles_iff (hb : 0 < b) :
    (∀ a : ℝ, 0 < a → a ≤ b →
      μ.real {ω | jointEvent (Λ ω) a b} +
        μ.real {ω | jointEvent (Λ ω) a b ∧ triple (Λ ω) b b} +
        μ.real {ω | jointEvent (Λ ω) a a ∧ triple (Λ ω) b b} =
        ThreeJointLaw.J a b zetaThree) ↔ b ^ 3 ≤ 2 / Real.sqrt 3 := by
  refine ⟨fun hall => ?_, fun h _ ha hab => rectangle Λ hu hm ha hab h⟩
  have he := hall b hb le_rfl
  have hevent : {ω | jointEvent (Λ ω) b b ∧ triple (Λ ω) b b} =
      {ω | triple (Λ ω) b b} := by
    ext ω
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have h₂ := WindowThree.triple_iff.mp (show triple (Λ ω) b b from h)
    exact (joint_iff le_rfl).mpr
      ((Set.ncard_pos (finite_planes _ le_rfl)).mp (Nat.lt_of_succ_lt h₂))
  have hJ : ThreeJointLaw.J b b zetaThree = b^6 / (2*zetaThree) := by
    unfold ThreeJointLaw.J
    ring
  rw [hevent, hJ] at he
  apply (diagonal_iff Λ hu hm π ho hp hb).mp
  linarith only [he]

end Reference

section Samples

variable (μ : ProbabilityMeasure Ω) [(μ : Measure Ω).IsComplete]
    {ι : Type*} {l : Filter ι} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, Countable (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (Γ : ∀ i, X i → Lattice) [∀ i x, DiscreteTopology (Γ i x)] [∀ i x, IsZLattice ℝ (Γ i x)]
    (ν : ∀ i, ProbabilityMeasure (X i))
    (hu : ∀ᵐ ω ∂(μ : Measure Ω), ZLattice.covolume (Λ ω) = 1)
    (hm : ThreeNull.FrameMean (μ : Measure Ω) (ThreeFrameRealization.primitive ∘ Λ)
      primitiveIntensity)
    (hweak : Tendsto (fun i => law (Γ i) (ν i)
        (ThreeJointLaw.planeMeasurable_of_countable (Γ i))) l
      (𝓝 (law Λ μ (ThreePlaneMeasurable.planeMeasurable Λ hm))))

include hu hweak

/-- Full transfer of the rectangular correction under the indicated
primitive mean and weak convergence of all three lengths. -/
theorem samples (ha : 0 < a) (hab : a ≤ b) (hmax : b ^ 3 ≤ 2 / Real.sqrt 3) :
    Tendsto (fun i => (ν i : Measure (X i)).real {x | jointEvent (Γ i x) a b} +
      (ν i : Measure (X i)).real {x | jointEvent (Γ i x) a b ∧ triple (Γ i x) b b} +
      (ν i : Measure (X i)).real {x | jointEvent (Γ i x) a a ∧ triple (Γ i x) b b}) l
      (𝓝 (ThreeJointLaw.J a b zetaThree)) := by
  refine WindowRectTransfer.samples Λ μ Γ ν hm ?_ hweak ha hab
  filter_upwards [hu] with ω hω
  intro t ht htb
  exact WindowRigidity.lines hω ((pow_lt_pow_left₀ htb ht.le (by decide : 3 ≠ 0)).trans_le hmax)

/-- A nontrivial indexing filter makes the limiting identity equivalent
to the same sharp inequality as for the reference law. -/
theorem sample_diagonal_iff [l.NeBot] [TopologicalSpace Ω]
    [(μ : Measure Ω).IsOpenPosMeasure]
    (π : Bases → Ω) (ho : IsOpenMap π) (hp : ∀ p : Bases, ∀ i, p.val i ∈ Λ (π p))
    (hb : 0 < b) :
    Tendsto (fun i => (ν i : Measure (X i)).real {x | jointEvent (Γ i x) b b} +
      2 * (ν i : Measure (X i)).real {x | triple (Γ i x) b b}) l
      (𝓝 (b ^ 6 / (2 * zetaThree))) ↔ b ^ 3 ≤ 2 / Real.sqrt 3 := by
  have h := ThreePrimitiveLaw.reduced_mean Λ hm ThreeEvaluatedLaw.sector
  have h₂ := WindowRectTransfer.tendsto_two Λ μ _ Γ ν _ hweak h hb le_rfl
  have h₃ := WindowRectTransfer.tendsto_last Λ μ _ Γ ν _ hweak h hb
  have hl := h₂.add (h₃.const_mul 2)
  rw [← diagonal_iff Λ hu hm π ho hp hb, eq_sub_iff_add_eq]
  exact ⟨fun ht => tendsto_nhds_unique hl ht, fun he => he ▸ hl⟩

end Samples

end

end GrossCrossings.Directional.WindowFinalThree
