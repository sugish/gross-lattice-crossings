import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Perturb a single map independently along two parametrized sets. -/

noncomputable section

namespace GrossCrossings.Directional.LensOrbitAvoid40

variable {U V E : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The bad translations are contained in the image of the negative pair. -/
theorem dense (hd : Module.finrank ℝ U < 2 * Module.finrank ℝ V)
    (f g : U → V) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Dense {A : V × V | ∀ u : U, f u + A.1 ≠ 0 ∨ g u + A.2 ≠ 0} := by
  have hdim : Module.finrank ℝ U < Module.finrank ℝ (V × V) := by
    rw [Module.finrank_prod, ← two_mul]
    exact hd
  apply ((hf.neg.prodMk hg.neg).dense_compl_range_of_finrank_lt_finrank hdim).mono
  rintro ⟨a, b⟩ hab u
  by_cases ha : f u + a = 0
  · exact Or.inr fun hb => hab ⟨u, Prod.ext (neg_eq_of_add_eq_zero_right ha)
      (neg_eq_of_add_eq_zero_right hb)⟩
  · exact Or.inl ha

/-- The two real tags multiply the two translation vectors separately. -/
def tilt (h : E → V) (β₀ β₁ : E → ℝ) (A : V × V) (x : E) : V :=
  h x + β₀ x • A.1 + β₁ x • A.2

omit [FiniteDimensional ℝ V] in
@[simp] theorem tilt_zero (h : E → V) (β₀ β₁ : E → ℝ) : tilt h β₀ β₁ 0 = h := by
  funext x
  simp [tilt]

omit [FiniteDimensional ℝ V] in
theorem tilt_off (h : E → V) (β₀ β₁ : E → ℝ) (A : V × V) (x : E)
    (h₀ : β₀ x = 0) (h₁ : β₁ x = 0) : tilt h β₀ β₁ A x = h x := by
  simp [tilt, h₀, h₁]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [FiniteDimensional ℝ V] in
theorem smooth {h : E → V} {β₀ β₁ : E → ℝ}
    (hh : ContDiff ℝ 1 h) (hb₀ : ContDiff ℝ 1 β₀) (hb₁ : ContDiff ℝ 1 β₁) (A : V × V) :
    ContDiff ℝ 1 (tilt h β₀ β₁ A) :=
  (hh.add (hb₀.smul contDiff_const)).add (hb₁.smul contDiff_const)

omit [FiniteDimensional ℝ V] [NormedSpace ℝ E] in
theorem joint {h : E → V} {β₀ β₁ : E → ℝ}
    (hh : Continuous h) (hb₀ : Continuous β₀) (hb₁ : Continuous β₁) :
    Continuous (Function.uncurry (tilt h β₀ β₁)) := by
  unfold Function.uncurry tilt
  fun_prop

/-- The tag identities are required only on the given parameter subset K.
Choose the two translation vectors in any prescribed open set containing zero. -/
theorem perturb (hd : Module.finrank ℝ U < 2 * Module.finrank ℝ V)
    (h : E → V) (g₀ g₁ : U → E) (β₀ β₁ : E → ℝ)
    (hh : ContDiff ℝ 1 h) (hg₀ : ContDiff ℝ 1 g₀) (hg₁ : ContDiff ℝ 1 g₁)
    (hb₀ : ContDiff ℝ 1 β₀) (hb₁ : ContDiff ℝ 1 β₁)
    (K : Set U) (h0 : ∀ x ∈ K, β₀ (g₀ x) = 1 ∧ β₁ (g₀ x) = 0)
    (h1 : ∀ x ∈ K, β₀ (g₁ x) = 0 ∧ β₁ (g₁ x) = 1)
    (W : Set (V × V)) (hW : IsOpen W) (hw : 0 ∈ W) :
    ∃ A ∈ W, ContDiff ℝ 1 (tilt h β₀ β₁ A) ∧
      ∀ x ∈ K, tilt h β₀ β₁ A (g₀ x) ≠ 0 ∨ tilt h β₀ β₁ A (g₁ x) ≠ 0 := by
  obtain ⟨A, hA, ha⟩ :=
    (dense hd (h ∘ g₀) (h ∘ g₁) (hh.comp hg₀) (hh.comp hg₁)).inter_open_nonempty W hW ⟨0, hw⟩
  refine ⟨A, hA, smooth hh hb₀ hb₁ A, ?_⟩
  intro x hx
  obtain ⟨h₀₀, h₁₀⟩ := h0 x hx
  obtain ⟨h₀₁, h₁₁⟩ := h1 x hx
  simpa only [tilt, h₀₀, h₁₀, h₀₁, h₁₁, zero_smul, one_smul, add_zero,
    Function.comp_apply] using ha x

#print axioms dense
#print axioms joint
#print axioms perturb

end GrossCrossings.Directional.LensOrbitAvoid40
