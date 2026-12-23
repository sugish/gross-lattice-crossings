import GrossCrossings.Directional.ThreeConditionalPortmanteau

/-!
# Empirical conditional probabilities with multiplicity

The sample is indexed by a finite nonempty type. Equal observations at
different indices are counted separately. Measurable singletons suffice
for evaluating its Dirac sum on arbitrary sets, so neither the mark nor
its inverse images need a measurability assumption for this calculation.
-/

namespace GrossCrossings.Directional.ThreeEmpiricalBox

open MeasureTheory Filter Topology ThreeConditionalPortmanteau
open scoped Classical ENNReal

noncomputable section

variable {Ω I : Type*} [Fintype I]

/-- Count indices, not distinct points of the image. -/
def hits (x : I → Ω) (A : Set Ω) : ℕ := (Finset.univ.filter (fun j => x j ∈ A)).card

theorem hits_pos_iff (x : I → Ω) (A : Set Ω) :
    0 < hits x A ↔ ∃ j, x j ∈ A := by
  simp [hits, Finset.card_pos, Finset.Nonempty]

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- This also applies definitionally to the normalized Dirac sum in
SignFiberSignPairs. Countability removes its measurable-event restriction. -/
theorem real_dirac (x : I → Ω) (A : Set Ω) :
    ((Fintype.card I : ℝ≥0∞)⁻¹ • Measure.sum (fun j => Measure.dirac (x j))).real A =
      (hits x A : ℝ) / Fintype.card I := by
  have hs : (∑ j, Measure.dirac (x j) A) = (hits x A : ℝ≥0∞) := by
    calc
      _ = ∑ j, if x j ∈ A then (1 : ℝ≥0∞) else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : x j ∈ A <;> simp [Measure.dirac_apply, hj]
      _ = _ := Finset.sum_boole (fun j => x j ∈ A) Finset.univ
  rw [Measure.real_def, Measure.smul_apply, smul_eq_mul, Measure.sum_apply_of_countable,
    tsum_fintype, hs, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_mul_inv, mul_comm]

variable [Nonempty I]

/-- Probability law of a uniform index followed by the observation map. -/
def law (x : I → Ω) : ProbabilityMeasure Ω :=
  ⟨(Fintype.card I : ℝ≥0∞)⁻¹ • Measure.sum (fun j => Measure.dirac (x j)), by
    rw [isProbabilityMeasure_iff_real, real_dirac]
    simp [hits]⟩

theorem real_law (x : I → Ω) (A : Set Ω) :
    (law x : Measure Ω).real A = (hits x A : ℝ) / Fintype.card I :=
  real_dirac x A

/-- Both sides use the same zero-denominator convention. -/
theorem conditional_eq (x : I → Ω) (D A : Set Ω) :
    conditional (law x) D A = (hits x (D ∩ A) : ℝ) / hits x D := by
  rw [conditional, real_law, real_law,
    div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem positive_iff (x : I → Ω) (D : Set Ω) :
    0 < (law x : Measure Ω).real D ↔ ∃ j, x j ∈ D := by
  rw [real_law, div_pos_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos),
    Nat.cast_pos, hits_pos_iff]

section Varying

variable {ι : Type*} {L : Filter ι} {J : ι → Type*} [∀ i, Fintype (J i)]
    [∀ i, Nonempty (J i)] {x : ∀ i, J i → Ω} {D A : Set Ω} {c : ℝ}

theorem eventually_exists (hp : ∀ᶠ i in L, 0 < (law (x i) : Measure Ω).real D) :
    ∀ᶠ i in L, ∃ j, x i j ∈ D :=
  hp.mono fun i hi => (positive_iff (x i) D).mp hi

/-- Turn an abstract conditional limit into a limit of literal count
ratios with a nonempty conditioning sample at every sufficiently late index. -/
theorem transfer (hp : ∀ᶠ i in L, 0 < (law (x i) : Measure Ω).real D)
    (ht : Tendsto (fun i => conditional (law (x i)) D A) L (𝓝 c)) :
    (∀ᶠ i in L, ∃ j, x i j ∈ D) ∧
      Tendsto (fun i => (hits (x i) (D ∩ A) : ℝ) / hits (x i) D) L (𝓝 c) :=
  ⟨eventually_exists hp, by simpa only [conditional_eq] using ht⟩

end Varying

end

end GrossCrossings.Directional.ThreeEmpiricalBox
