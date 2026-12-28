import GrossCrossings.Directional.ReturnDomainIndicator
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Null boundary of (H6)

Each level of each limiting cofactor has a singleton slice in one of
the two diagonal coordinates. No density assumption on the arithmetic
samples is involved in the Lebesgue null-set assertion.
-/

namespace GrossCrossings.Directional.ReturnDomain
open MeasureTheory Filter Topology Set

theorem limitValue_continuous (i : Fin 3) : Continuous (limitValue i) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with hi | hi | hi <;>
    subst i <;> unfold limitValue <;> simp only [Matrix.cons_val] <;> fun_prop

private theorem ae_avoid (x : ℝ) : ∀ᵐ y : ℝ, y ≠ x := by
  rw [ae_iff]
  simpa only [not_not, ofPred_eq_eq_singleton] using (measure_singleton (μ := volume) x)

theorem ae_ne_level (c : ℝ) : ∀ᵐ w : Space, ∀ i, limitValue i w ≠ c := by
  rw [ae_all_iff]
  intro i
  have hm : MeasurableSet {w | limitValue i w ≠ c} :=
    (measurableSet_eq_fun (limitValue_continuous i).measurable measurable_const).compl
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  refine Eventually.of_forall fun w => ?_
  have hm' : MeasurableSet {p : ℝ × ℝ | limitValue i (w,p) ≠ c} :=
    hm.preimage (measurable_const.prodMk measurable_id)
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae hm').mpr
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with hi | hi | hi
  · subst i
    filter_upwards [ae_avoid ((w 0)^2 + (w 1)^2 - c)] with a ha
    refine Eventually.of_forall fun b => ?_
    simp only [limitValue, Matrix.cons_val]
    exact fun he => ha (by linarith only [he])
  · subst i
    refine Eventually.of_forall fun a => ?_
    filter_upwards [ae_avoid ((w 0)^2 + (w 2)^2 - c)] with b hb
    simp only [limitValue, Matrix.cons_val]
    exact fun he => hb (by linarith only [he])
  · subst i
    refine Eventually.of_forall fun a => ?_
    filter_upwards [ae_avoid (c + (w 0)^2 - a)] with b hb
    simp only [limitValue, Matrix.cons_val]
    exact fun he => hb (by linarith only [he])

theorem ae_ne_limit : ∀ᵐ w : Space, ∀ i, limitValue i w ≠ 2/3 := ae_ne_level _

theorem ae_regular : ∀ᵐ w : Space, regular w :=
  ae_ne_limit.mono fun _ h => regular_of_ne h

theorem isClosed_domain : IsClosed domain := by
  rw [show domain = ⋂ i, {w | limitValue i w ≤ 2/3} by
    ext w
    simp only [mem_iInter, mem_ofPred_eq, mem_domain_iff]]
  exact isClosed_iInter fun i => isClosed_le (limitValue_continuous i) continuous_const

theorem interior_of_regular {w : Space} (hw : regular w) (hm : w ∈ domain) :
    w ∈ interior domain := by
  rw [mem_interior_iff_mem_nhds]
  change ∀ᶠ v in 𝓝 w, v ∈ domain
  simp_rw [mem_domain_iff]
  apply eventually_all.mpr
  intro i
  exact ((limitValue_continuous i).tendsto w).eventually
    (ge_mem_nhds (hw hm i))

theorem volume_frontier : volume (frontier domain) = 0 := by
  have hn : ∀ᵐ w : Space, w ∉ frontier domain := by
    filter_upwards [ae_regular] with w hw
    rw [frontier, isClosed_domain.closure_eq]
    exact fun h => h.2 (interior_of_regular hw h.1)
  simpa using (ae_iff.mp hn)

theorem ae_continuousAt_indicator :
    ∀ᵐ w : Space, ContinuousAt (domain.indicator (fun _ => (1:ℝ))) w := by
  filter_upwards [ae_regular] with w hw
  by_cases he : w ∈ domain
  · apply Filter.EventuallyEq.continuousAt (y := (1:ℝ))
    filter_upwards [mem_interior_iff_mem_nhds.mp (interior_of_regular hw he)] with x hx
    exact indicator_of_mem hx _
  · apply Filter.EventuallyEq.continuousAt (y := (0:ℝ))
    filter_upwards [isClosed_domain.isOpen_compl.mem_nhds he] with x hx
    exact indicator_of_notMem hx _

theorem domain_subset_closedBall : domain ⊆ Metric.closedBall (0 : Space) 2 := by
  intro w hw
  obtain ⟨ha, hb, hc⟩ := hw
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Prod.norm_def,
    max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  have hx := sq_nonneg (w.1 0)
  have hy := sq_nonneg (w.1 1)
  have hz := sq_nonneg (w.1 2)
  have hs : ‖w.1‖^2 ≤ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith only [ha,hb,hc]
  refine ⟨by nlinarith only [hs], ?_, ?_⟩
  all_goals rw [abs_le]
  all_goals constructor <;> linarith only [ha,hb,hc,hx,hy,hz]

theorem isCompact_domain : IsCompact domain :=
  (isCompact_closedBall (0 : Space) 2).of_isClosed_subset isClosed_domain domain_subset_closedBall

end GrossCrossings.Directional.ReturnDomain
