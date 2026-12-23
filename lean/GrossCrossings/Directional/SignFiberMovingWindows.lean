import GrossCrossings.Directional.SignFiberMovingLaw
import GrossCrossings.Directional.SignFiberGeneralWindow

/-!
# Exact product centers and observed length laws under one type of comparison

At each window the inputs are smooth comparisons and displaced Haar
estimates. The probabilities at the two centers use different experiments.
-/

namespace GrossCrossings.Directional.SignFiberMovingWindows

open MeasureTheory Filter Topology Real SignFiberExperiment SignFiberGridMoment
  SignFiberWindow SignFiberCenter SignFiberCrossing SignFiberLocation SignFiberRounding
  SignFiberGeneral SignFiberObserved SignFiberWindowLaw SignFiberMovingLaw SignFiberEdgeRatio

noncomputable section

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  {P : ∀ n, Measure (X n)} {k R p m : ℕ → ℕ} {S : ∀ n, Sample (X n) (k n)}
  {b c t : ℝ}

theorem product_nonneg (p : ℕ → ℕ) {r : ℕ} (hr : 2 ≤ r) (i : ℕ) :
    0 ≤ T p (2 ^ (r - 1)) i :=
  mul_nonneg (by norm_num) (score_pos p
    (one_lt_pow₀ (by norm_num) (by omega : r - 1 ≠ 0)) i).le

/-- When the first product crosses one, the phase determines the mass of
the continuous part and the full moment of the unsmoothed experiment. -/
theorem first [∀ n, IsProbabilityMeasure (P n)] (h : Scale p c)
    (hm : AtCenter p m) (hr : Tendsto R atTop atTop)
    (hb : Tendsto (fun n => phase p m (R n)) atTop (𝓝 b)) (j : ℤ)
    (hx : Uniform P S R (fun n => Q p (R n) (shift (m (R n)) j))) :
    Tendsto (H P S R) atTop (𝓝 (1 + excess j b)) ∧
    Tendsto (observed P S R 2) atTop (𝓝 (excess j b / (1 + excess j b))) ∧
    WeakLaw (fun n => law (P n) (Y (S n)) (Z (S n)) (R n))
      (excess j b / (1 + excess j b)) := by
  have hc : Cross p full m := by simpa only [AtCenter, Cross, full_eq] using hm
  have hp : Tendsto (fun n => (m (R n) : ℝ) - μ p full m (R n)) atTop (𝓝 b) := by
    simpa only [phase, μ, full_eq] using hb
  have hd := (h.rounded full_power hc hr hp j).2.2
  simp only [full_eq] at hd
  let f := fun n => T p (2^(R n - 1)) (shift (m (R n)) j)
  have ht : ∀ᶠ n in atTop, 0 ≤ f n :=
    (hr.eventually (eventually_ge_atTop 2)).mono fun _ hn => product_nonneg p hn _
  exact SignFiberSynthesis.limit_of_excess S (Uniform.fixed (T := f) hx hr ht)
    (exp_pos _).le hd

/-- At the exact second center no asymptotic expansion for the
displacement, or assumption about the distribution of the phase, is used. -/
theorem second (h : Scale p c) (hm : Cross p edge m) (hr : Tendsto R atTop atTop)
    (hb : Tendsto (fun n => (m (R n) : ℝ) - μ p edge m (R n)) atTop (𝓝 b))
    (j : ℤ) (ht : 0 ≤ t)
    (hx : Uniform P S R (fun n => Q p (R n) (shift (m (R n)) j))) :
    Tendsto (fun n => H P S R n - B P S R n 2) atTop (𝓝 (1 + excess j b)) ∧
    Tendsto (fun n => (B P S R n (cut (R n) t) - B P S R n 2) /
      (H P S R n - B P S R n 2)) atTop (𝓝 (excess j b * (1 - exp (-t)) /
        (1 + excess j b))) := by
  refine hx.outer hr ?_ ht (exp_pos _).le (h.edge_limit hm hr hb j)
  filter_upwards [hr.eventually (eventually_ge_atTop 2)] with n hn
  exact mul_nonneg SignFiberShape.A_pos.le (product_nonneg p hn _)

end
end GrossCrossings.Directional.SignFiberMovingWindows
