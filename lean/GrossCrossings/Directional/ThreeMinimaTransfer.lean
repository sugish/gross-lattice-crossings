import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Joint distribution and conditional probabilities for two observables

The index is an arbitrary filter. Weak convergence is an input, while the
continuity-set argument is proved here. Only the two limiting coordinate
laws are required to give zero mass at the thresholds. No joint density
or independence assumption is needed.
-/

namespace GrossCrossings.Directional.ThreeMinimaTransfer

open MeasureTheory Filter Topology Set
noncomputable section

/-- The first coordinate is at most a. -/
def first (a : ℝ) : Set (ℝ × ℝ) := {p | p.1 ≤ a}

/-- The second coordinate is at most b. -/
def second (b : ℝ) : Set (ℝ × ℝ) := {p | p.2 ≤ b}

/-- Lower-left rectangle, including both threshold lines. -/
def both (a b : ℝ) : Set (ℝ × ℝ) := first a ∩ second b

/-- Real-valued probability. -/
def mass (μ : ProbabilityMeasure (ℝ × ℝ)) (S : Set (ℝ × ℝ)) : ℝ :=
  (μ : Measure (ℝ × ℝ)).real S

/-- Joint distribution function. -/
def cdf (μ : ProbabilityMeasure (ℝ × ℝ)) (a b : ℝ) : ℝ := mass μ (both a b)

/-- Condition on the first threshold. We prove eventual positivity of
the denominator when the limiting event has positive probability. -/
def givenFirst (μ : ProbabilityMeasure (ℝ × ℝ)) (a b : ℝ) : ℝ :=
  cdf μ a b / mass μ (first a)

/-- Condition on the second threshold. -/
def givenSecond (μ : ProbabilityMeasure (ℝ × ℝ)) (a b : ℝ) : ℝ :=
  cdf μ a b / mass μ (second b)

variable {ι : Type*} {L : Filter ι} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {μs : ι → ProbabilityMeasure (ℝ × ℝ)} {a b : ℝ}

/-- Real-valued Portmanteau, for a fixed event with null boundary. -/
theorem tendsto_mass (h : Tendsto μs L (𝓝 μ)) {S : Set (ℝ × ℝ)}
    (hS : (μ : Measure (ℝ × ℝ)) (frontier S) = 0) :
    Tendsto (fun i => mass (μs i) S) L (𝓝 (mass μ S)) :=
  (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure (ℝ × ℝ)) S)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hS)

/-- A boundary mass at the first threshold is controlled by a single
atom of the first marginal, even if the joint law is singular. -/
theorem null_first (ha : (μ : Measure (ℝ × ℝ)).fst {a} = 0) :
    (μ : Measure (ℝ × ℝ)) (frontier (first a)) = 0 := by
  rw [Measure.fst_apply (measurableSet_singleton _)] at ha
  change (μ : Measure (ℝ × ℝ)) (frontier (Prod.fst ⁻¹' Iic a)) = 0
  exact measure_mono_null ((continuous_fst.frontier_preimage_subset _).trans
    (preimage_mono (frontier_Iic_subset _))) ha

/-- The corresponding boundary statement for the second marginal. -/
theorem null_second (hb : (μ : Measure (ℝ × ℝ)).snd {b} = 0) :
    (μ : Measure (ℝ × ℝ)) (frontier (second b)) = 0 := by
  rw [Measure.snd_apply (measurableSet_singleton _)] at hb
  change (μ : Measure (ℝ × ℝ)) (frontier (Prod.snd ⁻¹' Iic b)) = 0
  exact measure_mono_null ((continuous_snd.frontier_preimage_subset _).trans
    (preimage_mono (frontier_Iic_subset _))) hb

/-- Only two marginal atoms need to be tested at a given rectangle. -/
theorem null_both (ha : (μ : Measure (ℝ × ℝ)).fst {a} = 0)
    (hb : (μ : Measure (ℝ × ℝ)).snd {b} = 0) :
    (μ : Measure (ℝ × ℝ)) (frontier (both a b)) = 0 :=
  measure_mono_null (frontier_inter_subset _ _)
    (measure_union_null (measure_mono_null inter_subset_left (null_first ha))
      (measure_mono_null inter_subset_right (null_second hb)))

theorem tendsto_cdf_of_null_frontier (h : Tendsto μs L (𝓝 μ))
    (hrect : (μ : Measure (ℝ × ℝ)) (frontier (both a b)) = 0) :
    Tendsto (fun i => cdf (μs i) a b) L (𝓝 (cdf μ a b)) :=
  tendsto_mass h hrect

/-- Joint CDF convergence at the chosen pair of marginal continuity points. -/
theorem tendsto_cdf (h : Tendsto μs L (𝓝 μ))
    (ha : (μ : Measure (ℝ × ℝ)).fst {a} = 0)
    (hb : (μ : Measure (ℝ × ℝ)).snd {b} = 0) :
    Tendsto (fun i => cdf (μs i) a b) L (𝓝 (cdf μ a b)) :=
  tendsto_cdf_of_null_frontier h (null_both ha hb)

/-- The denominator of the ratio is eventually positive. The finite laws
may have atoms exactly on the boundary. -/
theorem ratio_of_null_frontier (h : Tendsto μs L (𝓝 μ))
    {S T : Set (ℝ × ℝ)} (hS : (μ : Measure (ℝ × ℝ)) (frontier S) = 0)
    (hT : (μ : Measure (ℝ × ℝ)) (frontier T) = 0) (hp : 0 < mass μ T) :
    (∀ᶠ i in L, 0 < mass (μs i) T) ∧
      Tendsto (fun i => mass (μs i) S / mass (μs i) T) L (𝓝 (mass μ S / mass μ T)) := by
  have ht := tendsto_mass h hT
  exact ⟨ht.eventually (lt_mem_nhds hp), (tendsto_mass h hS).div ht hp.ne'⟩

/-- Limit of the probability of the second threshold given the first. -/
theorem tendsto_givenFirst (h : Tendsto μs L (𝓝 μ))
    (ha : (μ : Measure (ℝ × ℝ)).fst {a} = 0)
    (hb : (μ : Measure (ℝ × ℝ)).snd {b} = 0) (hp : 0 < mass μ (first a)) :
    (∀ᶠ i in L, 0 < mass (μs i) (first a)) ∧
      Tendsto (fun i => givenFirst (μs i) a b) L (𝓝 (givenFirst μ a b)) :=
  ratio_of_null_frontier h (null_both ha hb) (null_first ha) hp

/-- Limit of the probability of the first threshold given the second. -/
theorem tendsto_givenSecond (h : Tendsto μs L (𝓝 μ))
    (ha : (μ : Measure (ℝ × ℝ)).fst {a} = 0)
    (hb : (μ : Measure (ℝ × ℝ)).snd {b} = 0) (hp : 0 < mass μ (second b)) :
    (∀ᶠ i in L, 0 < mass (μs i) (second b)) ∧
      Tendsto (fun i => givenSecond (μs i) a b) L (𝓝 (givenSecond μ a b)) :=
  ratio_of_null_frontier h (null_both ha hb) (null_second hb) hp

/-- Diffuse marginals give the joint law and both conditionals at every
fixed threshold pair with the corresponding positive denominator. -/
theorem of_atomless_marginals (h : Tendsto μs L (𝓝 μ))
    [NullSingletonClass (μ : Measure (ℝ × ℝ)).fst]
    [NullSingletonClass (μ : Measure (ℝ × ℝ)).snd] (a b : ℝ) :
    Tendsto (fun i => cdf (μs i) a b) L (𝓝 (cdf μ a b)) ∧
      (0 < mass μ (first a) → (∀ᶠ i in L, 0 < mass (μs i) (first a)) ∧
        Tendsto (fun i => givenFirst (μs i) a b) L (𝓝 (givenFirst μ a b))) ∧
      (0 < mass μ (second b) → (∀ᶠ i in L, 0 < mass (μs i) (second b)) ∧
        Tendsto (fun i => givenSecond (μs i) a b) L (𝓝 (givenSecond μ a b))) := by
  have ha : (μ : Measure (ℝ × ℝ)).fst {a} = 0 := measure_singleton _
  have hb : (μ : Measure (ℝ × ℝ)).snd {b} = 0 := measure_singleton _
  exact ⟨tendsto_cdf h ha hb, tendsto_givenFirst h ha hb, tendsto_givenSecond h ha hb⟩

end

end GrossCrossings.Directional.ThreeMinimaTransfer
