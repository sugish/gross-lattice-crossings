import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp

/-!
# The strict boundary in the joint density of the two lengths

For the measure with density s³t on 0 ≤ s ≤ t, the level s t² = 1
has zero mass. This permits the strict cutoff in both cumulative
distributions, including the endpoint at one. The results concern the
density measure itself, independently of the formula identifying it.
-/

namespace GrossCrossings.Directional.ThreeDensityBoundary

open MeasureTheory Set

noncomputable section

/-- Support constraint in the two lengths. -/
def wedge : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2}

local notation "μ₃" => Measure.withDensity (Measure.restrict volume wedge)
  (fun p : ℝ × ℝ => ENNReal.ofReal (Prod.fst p ^ 3 * Prod.snd p))

def boundary : Set (ℝ × ℝ) := {p | p.1 * p.2 ^ 2 = 1}
def strict : Set (ℝ × ℝ) := {p | p.1 * p.2 ^ 2 < 1}
def productRegion (x y : ℝ) : Set (ℝ × ℝ) := {p | p.1 / p.2 ≤ x ∧ p.1 * p.2 ^ 2 ≤ y}
def lengthRegion (x T : ℝ) : Set (ℝ × ℝ) := {p | p.1 / p.2 ≤ x ∧ p.2 ≤ T}

theorem measurable_wedge : MeasurableSet wedge :=
  (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_snd)

theorem measurable_weight :
    Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 ^ 3 * p.2)) := by fun_prop

theorem measurable_boundary : MeasurableSet boundary :=
  measurableSet_eq_fun (by fun_prop) measurable_const

theorem measurable_strict : MeasurableSet strict :=
  measurableSet_lt (by fun_prop) measurable_const

theorem measurable_productRegion (x y : ℝ) : MeasurableSet (productRegion x y) :=
  (measurableSet_le (f := fun p : ℝ × ℝ => p.1 / p.2) (by fun_prop)
    (measurable_const (a := x))).inter
    (measurableSet_le (f := fun p : ℝ × ℝ => p.1 * p.2 ^ 2) (by fun_prop)
      (measurable_const (a := y)))

theorem measurable_lengthRegion (x T : ℝ) : MeasurableSet (lengthRegion x T) :=
  (measurableSet_le (f := fun p : ℝ × ℝ => p.1 / p.2) (by fun_prop)
    (measurable_const (a := x))).inter
    (measurableSet_le measurable_snd (measurable_const (a := T)))

theorem measurable_product_strict (x y : ℝ) : MeasurableSet (productRegion x y ∩ strict) :=
  (measurable_productRegion x y).inter measurable_strict

theorem measurable_length_strict (x T : ℝ) : MeasurableSet (lengthRegion x T ∩ strict) :=
  (measurable_lengthRegion x T).inter measurable_strict

/-- At fixed t the section is empty or a singleton, even at t = 0. -/
theorem volume_boundary : volume boundary = 0 := by
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply_symm measurable_boundary]
  have fiber (t : ℝ) : volume ((fun s : ℝ => (s,t)) ⁻¹' boundary) = 0 := by
    apply measure_mono_null _ (measure_singleton (1 / t ^ 2))
    intro s hs
    change s * t ^ 2 = 1 at hs
    change s = 1 / t ^ 2
    have ht : t ^ 2 ≠ 0 := by
      intro h
      simp [h] at hs
    exact (eq_div_iff ht).mpr hs
  simp only [fiber, lintegral_zero]

theorem density_boundary : μ₃ boundary = 0 := by
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply measurable_boundary]
  exact measure_mono_null inter_subset_left volume_boundary

/-- Any region below the closed cutoff on the wedge can be intersected
with the open cutoff without changing mass. -/
theorem strict_mass {S : Set (ℝ × ℝ)}
    (hS : ∀ p ∈ S, p ∈ wedge → p.1 * p.2 ^ 2 ≤ 1) :
    μ₃ (S ∩ strict) = μ₃ S := by
  have hw : ∀ᵐ p ∂μ₃, p ∈ wedge :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurable_wedge)
  have hb : ∀ᵐ p ∂μ₃, p ∉ boundary := by
    rw [ae_iff]
    simpa using density_boundary
  apply measure_congr
  filter_upwards [hw, hb] with p hp he
  exact propext ⟨fun h => h.1, fun h => ⟨h, lt_of_le_of_ne (hS p h hp) he⟩⟩

theorem product_mass (x : ℝ) {y : ℝ} (hy : y ≤ 1) :
    μ₃ (productRegion x y ∩ strict) = μ₃ (productRegion x y) :=
  strict_mass fun _ h _ => h.2.trans hy

theorem length_mass (x : ℝ) {T : ℝ} (hT : T ≤ 1) :
    μ₃ (lengthRegion x T ∩ strict) = μ₃ (lengthRegion x T) := by
  apply strict_mass
  intro p hp hw
  have hs : p.1 ≤ 1 := hw.2.trans (hp.2.trans hT)
  have ht : 0 ≤ p.2 := hw.1.trans hw.2
  exact mul_le_one₀ hs (sq_nonneg _) (pow_le_one₀ ht (hp.2.trans hT))

end

end GrossCrossings.Directional.ThreeDensityBoundary
