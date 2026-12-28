import GrossCrossings.Directional.HaarUnfold

/-!
# Stationarity on a right fundamental domain

A right-invariant observable has the same lower integral on every
fundamental domain. Left translation commutes with the entire right
action. No normality, finiteness, normalization or choice of a measurable
section of the quotient is needed. The formulas also apply to ordinary
nonnegative measurable functions.
-/

noncomputable section

namespace GrossCrossings.Directional.HaarStationary

open MeasureTheory HaarUnfold
open scoped Pointwise ENNReal

section Subgroup

variable {A : Type*} [Group A] [MeasurableSpace A] {K : Subgroup A}
    [Countable K] [MeasurableConstSMul K.op A]
    {μ : Measure A} [SMulInvariantMeasure K.op A μ]
    {D D' : Set A} {f : A → ℝ≥0∞}

/-- Only invariance under the right subgroup is used here. -/
theorem subgroup_independent
    (hD : IsFundamentalDomain K.op D μ) (hD' : IsFundamentalDomain K.op D' μ)
    (hi : ∀ (g : A) (γ : K), f (g * γ.val) = f g) :
    (∫⁻ g in D, f g ∂μ) = ∫⁻ g in D', f g ∂μ :=
  hD.setLIntegral_eq hD' f (fun γ g => hi g (K.equivOp.symm γ))

/-- A left translate of D is another right fundamental domain. -/
theorem subgroup_left [MeasurableConstSMul A A] [μ.IsMulLeftInvariant]
    (hD : IsFundamentalDomain K.op D μ)
    (hi : ∀ (g : A) (γ : K), f (g * γ.val) = f g) (a : A) :
    (∫⁻ g in D, f (a * g) ∂μ) = ∫⁻ g in D, f g ∂μ := by
  calc
    _ = ∫⁻ g in a • D, f g ∂μ :=
      (measurePreserving_smul a μ).setLIntegral_comp_emb (measurableEmbedding_const_smul a) f D
    _ = _ := subgroup_independent (hD.smul_of_comm a) hD hi

end Subgroup

section SpecialLinear

variable {n : ℕ} [MeasurableSpace (G n)] [MeasurableMul (G n)]
    {μ : Measure (G n)} [μ.IsMulRightInvariant] {D D' : Set (G n)}
    {f : G n → ℝ≥0∞}

theorem independent
    (hD : IsFundamentalDomain (Γ n).op D μ) (hD' : IsFundamentalDomain (Γ n).op D' μ)
    (hi : ∀ (g : G n) (γ : Γ n), f (g * γ.val) = f g) :
    (∫⁻ g in D, f g ∂μ) = ∫⁻ g in D', f g ∂μ := by
  have : Countable (Γ n) := countable_group n
  exact subgroup_independent hD hD' hi

theorem left [μ.IsMulLeftInvariant]
    (hD : IsFundamentalDomain (Γ n).op D μ)
    (hi : ∀ (g : G n) (γ : Γ n), f (g * γ.val) = f g) (a : G n) :
    (∫⁻ g in D, f (a * g) ∂μ) = ∫⁻ g in D, f g ∂μ := by
  have : Countable (Γ n) := countable_group n
  exact subgroup_left hD hi a

end SpecialLinear
end GrossCrossings.Directional.HaarStationary
