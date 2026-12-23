import GrossCrossings.Directional.SignFiberGeneralCount
import GrossCrossings.Directional.SignFiberMovingWindows
import GrossCrossings.Directional.SignFiberMovingCost

/-!
# Reading both shape laws from a prime-count estimate and smooth tests

k free sign slots means k+1 input points. The finite product is always
evaluated at this actual input count. In both theorems the center is the
same first center. The second displacement includes its constant term.
-/

namespace GrossCrossings.Directional.SignFiberSelected

open MeasureTheory Filter Topology Real SignFiberExperiment SignFiberGridMoment
  SignFiberGeneral SignFiberWindow SignFiberCrossing SignFiberObserved SignFiberWindowLaw
  SignFiberMovingLaw SignFiberMovingCost SignFiberEdgeRatio

noncomputable section

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  {P : ∀ n, Measure (X n)} {k R p N m : ℕ → ℕ} {S : ∀ n, Sample (X n) (k n)}
  {d c t : ℝ}

def comparison (P : ∀ n, Measure (X n)) (S : ∀ n, Sample (X n) (k n))
    (R p : ℕ → ℕ) : Prop :=
  Plans P S (fun n => k n + 1) R (fun n => Q p (R n) (k n + 1))

/-- The first transition for the tuple-biased probability of z ≤ 2
and the weak law on lengths with the point at infinity included. -/
theorem first [∀ n, IsProbabilityMeasure (P n)] (h : CountBound p N c)
    (hm : Cross p full m) (hr : Tendsto R atTop atTop)
    (hk : Tendsto (fun n => k n + 1) atTop atTop)
    (hd : Tendsto (fun n => ((k n + 1 : ℕ) : ℝ) - μ p full m (R n)) atTop (𝓝 d))
    (hx : comparison P S R p) :
    Tendsto (H P S R) atTop (𝓝 (1 + exp (-θ*d))) ∧
    Tendsto (observed P S R 2) atTop (𝓝 (exp (-θ*d) / (1 + exp (-θ*d)))) ∧
    WeakLaw (fun n => law (P n) (Y (S n)) (Z (S n)) (R n))
      (exp (-θ*d) / (1 + exp (-θ*d))) := by
  have hl := h.entries.rate.toScale.offset full_power hm (k := fun n => k n + 1) hr hd
  simp only [full_eq] at hl
  let f := fun n => T p (2^(R n - 1)) (k n + 1)
  have ht : ∀ᶠ n in atTop, 0 ≤ f n :=
    (hr.eventually (eventually_ge_atTop 2)).mono fun _ hn =>
      SignFiberMovingWindows.product_nonneg p hn _
  unfold comparison at hx
  exact SignFiberSynthesis.limit_of_excess S (Uniform.fixed (T := f) (hx.uniform hk) hr ht)
    (exp_pos _).le hl

/-- The second transition using the first center minus the explicit
displacement. The denominator retains every tuple above the diameter. -/
theorem second (h : CountBound p N c) (hm : Cross p full m) (hr : Tendsto R atTop atTop)
    (hk : Tendsto (fun n => k n + 1) atTop atTop)
    (hd : Tendsto (fun n => ((k n + 1 : ℕ) : ℝ) - (μ p full m (R n) -
      reference (R n) / θ)) atTop (𝓝 d)) (ht : 0 ≤ t)
    (hx : comparison P S R p) :
    Tendsto (fun n => H P S R n - B P S R n 2) atTop (𝓝 (1 + exp (-θ*d))) ∧
    Tendsto (fun n => (B P S R n (cut (R n) t) - B P S R n 2) /
      (H P S R n - B P S R n 2)) atTop (𝓝 (exp (-θ*d) * (1 - exp (-t)) /
        (1 + exp (-θ*d)))) := by
  unfold comparison at hx
  have hu := hx.uniform hk
  have hq : ∀ᶠ n in atTop, 0 ≤ Q p (R n) (k n + 1) := by
    filter_upwards [hr.eventually (eventually_ge_atTop 2)] with n hn
    exact mul_nonneg SignFiberShape.A_pos.le
      (SignFiberMovingWindows.product_nonneg p hn _)
  obtain ⟨hH,h₂⟩ := hu.moving hr hq (z := fun _ => 2)
    (Eventually.of_forall fun _ => ⟨by norm_num,by norm_num⟩)
  exact h.entries.rate.second_window (k := fun n => k n + 1) hm hr hd ht
    (Eventually.of_forall fun _ => rfl) hH h₂
    (hu.moving hr hq (SignFiberShear.cut_mem hr t)).2

end
end GrossCrossings.Directional.SignFiberSelected
