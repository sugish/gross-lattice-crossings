import GrossCrossings.Directional.SignFiberDiskEvent
import GrossCrossings.Directional.SignFiberAverageRows

/-!
# Integrating a finite average of signed disk rows

Measurability is proved directly from the countable family of lattice
translates. The bound by one follows from counting internal sign labels.
These two facts do not require a half-period condition on the disk or
a preferred choice of representatives.
-/

namespace GrossCrossings.Directional.SignFiberDiskSum

open MeasureTheory Real Finset SignFiberGrid SignFiberDiskEvent SignFiberAverageRows
  SignFiberIntegrate SignFiberVerticalPattern SignFiberMetric
open scoped Interval Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (N : ι → ℕ) (J : Finset ι) (σ : ↥Jᶜ → Bool) (U : Finset (↥Jᶜ → Bool))
  {β t₁ t₂ : ℝ → ℝ} (hβ : Measurable β) (ht₁ : Measurable t₁) (ht₂ : Measurable t₂)

omit [DecidableEq ι] in
include hβ ht₁ ht₂ in
private theorem hit_measurable (x : ∀ i, Point (N i)) (u : ℝ) (τ : ι → Bool) :
    MeasurableSet {s : ℝ | signedHit N x s (β s) u (t₁ s) (t₂ s) τ} := by
  have ha := ht₁.add_const (signed τ (fun i => SignFiberDiskEvent.a (x i)))
  have hb := ht₂.add_const (signed τ (fun i => SignFiberDiskEvent.b (x i)))
  unfold signedHit Hit
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  have hx := ha.sub (measurable_const (a := (i : ℝ)))
  have hy := hb.sub (measurable_const (a := (j : ℝ)))
  have h1 := (measurable_id.mul (hx.add (hβ.mul hy))).pow_const 2
  have h2 := (hy.div measurable_id).pow_const 2
  exact measurableSet_le (h1.add h2).sqrt measurable_const

include hβ ht₁ ht₂ in
/-- The expected fraction of ordered distinct disk hits is measurable
in the basis length for any measurable shear and common translation. -/
theorem disk_measurable (u : ℝ) (r : ℕ) :
    Measurable (fun s => diskMean N J σ s (β s) u (t₁ s) (t₂ s) r) := by
  unfold diskMean
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro q _
  apply Measurable.div_const
  apply (measurable_of_countable (fun n : ℕ => (n.descFactorial r : ℝ))).comp
  unfold diskHits
  simp only [card_filter]
  apply Finset.measurable_fun_sum
  intro τ _
  exact Measurable.ite (hit_measurable N hβ ht₁ ht₂ _ _ _) measurable_const measurable_const

/-- Count every primitive tuple once. The estimate also holds if the
conditioning event is empty, using the zero convention for division. -/
theorem disk_bound (s β u t₁ t₂ : ℝ) (r : ℕ) :
    |diskMean N J σ s β u t₁ t₂ r| ≤ 1 := by
  unfold diskMean
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (event N J).card)]
  refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans (div_self_le_one _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _q : ↥(event N J), (1 : ℝ) := by
      refine sum_le_sum fun q _ => ?_
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), one_mul]
      have h : (diskHits N J σ q.val s β u t₁ t₂).card ≤ 2 ^ J.card := by
        simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using
          card_le_univ (diskHits N J σ q.val s β u t₁ t₂)
      exact_mod_cast ((diskHits N J σ q.val s β u t₁ t₂).card.descFactorial_le_pow r).trans
        (Nat.pow_le_pow_left h r)
    _ = _ := by simp

include hβ ht₁ ht₂ in
/-- The bound by one supplies an integrable majorant for the weighted row. -/
theorem disk_integrable (u M W a : ℝ) (r : ℕ) :
    IntervalIntegrable (weighted (M*W^J.card)
      (fun s => diskMean N J σ s (β s) u (t₁ s) (t₂ s) r)) volume 0 (u*a) := by
  have hm := disk_measurable N J σ hβ ht₁ ht₂ u r
  have hw : Continuous (fun s : ℝ => 6*s/π*(M*W^J.card)) := by fun_prop
  have hi := hw.intervalIntegrable 0 (u*a) (μ := volume)
  rw [intervalIntegrable_iff] at hi ⊢
  unfold IntegrableOn at hi ⊢
  refine hi.norm.mono' (hw.measurable.mul hm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  dsimp only [weighted]
  rw [norm_mul, Real.norm_eq_abs (diskMean _ _ _ _ _ _ _ _ _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (disk_bound _ _ _ _ _ _ _ _ _)

include hβ ht₁ ht₂ in
/-- Exchange the average over any finite set of external orientations
with the weighted integral. No cardinality factor is lost. -/
theorem avg_integral (u M W a : ℝ) (r : ℕ) :
    (∫ s in (0 : ℝ)..u*a, 6*s/π*(M*W^J.card) *
      avg U (fun τ => diskMean N J τ s (β s) u (t₁ s) (t₂ s) r)) =
    avg U (fun τ => ∫ s in (0 : ℝ)..u*a, 6*s/π*(M*W^J.card) *
      diskMean N J τ s (β s) u (t₁ s) (t₂ s) r) := by
  let f (τ : ↥Jᶜ → Bool) :=
    weighted (M*W^J.card) (fun s => diskMean N J τ s (β s) u (t₁ s) (t₂ s) r)
  have hi (τ) (_ : τ ∈ U) : IntervalIntegrable (f τ) volume 0 (u*a) :=
    disk_integrable N J τ hβ ht₁ ht₂ u M W a r
  simp_rw [avg, ← mul_div_assoc, mul_sum]
  rw [intervalIntegral.integral_div]
  exact congrArg (fun z : ℝ => z / U.card) (intervalIntegral.integral_finsetSum hi)

end
end GrossCrossings.Directional.SignFiberDiskSum
