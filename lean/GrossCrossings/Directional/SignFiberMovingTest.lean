import GrossCrossings.Directional.SignFiberPrice
import GrossCrossings.Directional.SignFiberComponent

/-!
# From a conditioned derivative estimate to each input smooth test

Use M = 2^(m - 1). The extra power in `charge` pays for the density
of the selected component. The starting index is independent of the
test, the cutoff and the underlying measured spaces.
-/

namespace GrossCrossings.Directional.SignFiberMovingTest

open Real Filter MeasureTheory SignFiberTransfer SignFiberStationary SignFiberExperiment

variable {m r : ℕ → ℕ} {p k : ℕ → ℝ} {A η δ C : ℝ}

theorem smooth_tests (hm : Tendsto m atTop atTop) (hr : ∀ᶠ i in atTop, 1 ≤ r i)
    (hC : 0 < C) (hη : 0 < η) (hA : 0 ≤ A) (hδ : (A + 1) * η < δ)
    (hw : ∀ᶠ i in atTop, (2 : ℝ) ^ (r i - 1) ≤ C * m i * log (m i))
    (hk : ∀ᶠ i in atTop, ((m i).factorial : ℝ) ≤ k i)
    (hp : ∀ᶠ i in atTop, 0 < p i ∧ k i ≤ (p i) ^ η)
    (j : ℕ) (b : ℝ) :
    ∀ᶠ i in atTop, ∀ (Ω G : Type*) [MeasurableSpace Ω] [MeasurableSpace G]
      (μ ν : Measure Ω) (θ : Measure G) [IsProbabilityMeasure μ]
      [IsProbabilityMeasure ν] [IsProbabilityMeasure θ] (F : Family ν θ)
      (E : Sample Ω (m i - 1)) (R : Set Ω) (S : Set ℝ) (_ : MeasurableSet R)
      (_ : MeasurableSet S) (c P V : ℝ),
      let M := (2 : ℝ)^(m i - 1)
      0 ≤ c → c ≤ 4 * M → 0 ≤ P → P ≤ C * (p i)^(-δ) * (k i)^A →
      0 ≤ V → V ≤ C * M^j →
      Close F μ (R.indicator (value E (r i) S)) (c * (P * V * M^(r i))) →
      Test μ ν (kernel F) (R.indicator (value E (r i) S)) (exp (-b * m i)) := by
  have hb := SignFiberPrice.charge hm hr hC hη hA hδ hw hk hp (j+1) (b+1)
  have hconst : Tendsto (fun i => exp (m i : ℝ)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  filter_upwards [hb, hk, hp, hconst.eventually (eventually_ge_atTop (4*C^2))]
    with i hi hk' hp' hc
  intro Ω G _ _ μ ν θ _ _ _ F E R S hR hS c P V M hc₀ hc' hP₀ hP hV₀ hV h
  have hp₀ := hp'.1
  have hk₀ : 0 < k i := lt_of_lt_of_le (by positivity) hk'
  have hm₀ : 0 < M := by unfold M; positivity
  apply value_test F hR hS
  unfold Close at *
  refine h.trans ?_
  calc
    _ ≤ (4 * M) * ((C * (p i)^(-δ) * (k i)^A) * (C * M^j) * M^(r i)) := by
      gcongr
    _ = (4 * C^2) * ((p i)^(-δ) * (k i)^A * M^(r i + (j+1))) := by
      rw [pow_add, pow_succ]
      ring
    _ ≤ exp (m i : ℝ) * exp (-(b+1) * m i) := mul_le_mul hc hi (by positivity) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

end GrossCrossings.Directional.SignFiberMovingTest
