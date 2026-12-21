import GrossTail24

/-!
# The observable in the lower-tail fluctuation problem

The strict prime cutoffs and mass come from the preceding bridge. We keep
both the interval-integral convention for li and the stated normalization
of Y. Only the windows starting at log 21 or later are used for moments.
-/

open Set MeasureTheory GrossCrossings.Directional.Tail GrossTail24

noncomputable section

namespace TailObservable

def li (y : ℝ) : ℝ := ∫ t in (2 : ℝ)..y, (Real.log t)⁻¹

def E (x : ℝ) : ℝ :=
  -Real.log (mass x) / Real.log 2 - 9 -
    (li (3*x)/8 + li x/8 + li (5*x)/8 + li (25*x)/8)

def Y (u : ℝ) : ℝ := u * Real.exp (-u/2) * E (Real.exp u)

/-- Joint measurability suffices for measurability of either oriented
part, even outside the range of the logarithmic-integral estimate. -/
theorem measurable_li : Measurable li := by
  let f (t : ℝ) := (Real.log t)⁻¹
  have hf : Measurable (fun p : ℝ × ℝ => f p.2) := by unfold f; fun_prop
  have hs (a b : ℝ × ℝ → ℝ) (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun x : ℝ => ∫ t in Ioc (a (x,0)) (b (x,0)), f t) := by
    let S := {p : ℝ × ℝ | a (p.1, 0) < p.2 ∧ p.2 ≤ b (p.1, 0)}
    have hS : MeasurableSet S :=
      (measurableSet_lt (ha.comp (measurable_fst.prodMk measurable_const)) measurable_snd).inter
        (measurableSet_le measurable_snd (hb.comp (measurable_fst.prodMk measurable_const)))
    have H := ((hf.indicator hS).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ))).measurable
    convert H using 1
    funext x
    rw [← integral_indicator measurableSet_Ioc]
    congr 1
  exact (hs (fun _ => 2) Prod.fst measurable_const measurable_fst).sub
    (hs Prod.fst (fun _ => 2) measurable_fst measurable_const)

/-- Prime counts are monotone for all real endpoints, including jumps. -/
theorem mono_piLT (a : ℕ) : Monotone (piLT a) := by
  intro x y hxy
  unfold piLT
  refine ncard_le_ncard (fun q hq => ⟨hq.1,hq.2.1,hq.2.2.trans_le hxy⟩) ?_
  obtain ⟨n,hn⟩ := exists_nat_gt y
  refine (Set.finite_Iio n).subset (fun q hq => ?_)
  exact_mod_cast (show (q : ℝ) < n from hq.2.2.trans hn)

private def countSum (x : ℝ) : ℝ :=
  (piLT 13 (3*x) : ℝ) + piLT 17 x + piLT 19 (5*x) + piLT 23 (25*x)

private def smooth (x : ℝ) : ℝ :=
  li (3*x)/8 + li x/8 + li (5*x)/8 + li (25*x)/8

private theorem E_eq (x : ℝ) :
    E x = countSum x - adjustment (piLT 17 (25*x/7) - piLT 17 x) - smooth x := by
  rw [E, lawIdentity]
  rfl

theorem measurable_E : Measurable E := by
  have hp (a : ℕ) : Measurable (piLT a) := (mono_piLT a).measurable
  have hL := measurable_li
  have hm : Measurable countSum := by unfold countSum; fun_prop
  have hl : Measurable smooth := by unfold smooth; fun_prop
  have ha := measurable_of_countable (fun p : ℕ × ℕ => adjustment (p.1 - p.2))
  have hb : Measurable (fun x : ℝ => (piLT 17 (25*x/7), piLT 17 x)) := by fun_prop
  rw [funext E_eq]
  exact (hm.sub (ha.comp hb)).sub hl

theorem measurable_Y : Measurable Y := by
  have hm := measurable_E
  unfold Y
  fun_prop

private theorem li_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ li x :=
  intervalIntegral.integral_nonneg hx (fun t ht =>
    inv_nonneg.mpr (Real.log_nonneg (by linarith [ht.1])))

private theorem li_mono {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) : li x ≤ li y := by
  refine intervalIntegral.integral_mono_interval le_rfl hx hxy ?_ ?_
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    exact inv_nonneg.mpr (Real.log_nonneg (by linarith [ht.1]))
  · refine ContinuousOn.intervalIntegrable_of_Icc (hx.trans hxy) ?_
    intro t ht
    have h : 1 < t := by linarith [ht.1]
    exact ((Real.continuousAt_log (by linarith : t ≠ 0)).inv₀
      (Real.log_pos h).ne').continuousWithinAt

/-- A finite bound for the whole window, using the four strict counts at
its right endpoint and the uniform estimate on the correction. -/
private theorem abs_E_le {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    |E x| ≤ countSum y + 1 + smooth y := by
  have hC : countSum x ≤ countSum y := by
    unfold countSum
    gcongr <;> apply mono_piLT <;> gcongr
  have hC' : 0 ≤ countSum x := by unfold countSum; positivity
  have hS : smooth x ≤ smooth y := by
    unfold smooth
    gcongr <;> apply li_mono <;> linarith
  have hS' : 0 ≤ smooth x := by
    unfold smooth
    have h3 := li_nonneg (by linarith : 2 ≤ 3*x)
    have h1 := li_nonneg hx
    have h5 := li_nonneg (by linarith : 2 ≤ 5*x)
    have h25 := li_nonneg (by linarith : 2 ≤ 25*x)
    positivity
  obtain ⟨ha,hb⟩ := adjustmentBounds (piLT 17 (25*x/7) - piLT 17 x)
  rw [E_eq, abs_le]
  constructor <;> linarith

/-- This is stronger than the local conditions needed by SignMean. -/
theorem Y_memLp (U L : ℝ) (hu : Real.log 21 ≤ U) (_hl : 0 < L) :
    MemLp Y 2 (volume.restrict (Icc U (U+L))) := by
  let y := Real.exp (U+L)
  refine MemLp.of_bound measurable_Y.aestronglyMeasurable
    ((U+L) * (countSum y + 1 + smooth y)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u h
  have hu' : 0 ≤ u := (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 21)).trans (hu.trans h.1)
  have hb : (2:ℝ) ≤ Real.exp u :=
    (show (2:ℝ) ≤ 21 by norm_num).trans
      ((Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 21)).mp (hu.trans h.1))
  have he : Real.exp (-u/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hw : |u * Real.exp (-u/2)| ≤ U+L := by
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right hu' he).trans h.2
  rw [Real.norm_eq_abs, Y, abs_mul]
  exact mul_le_mul hw (abs_E_le hb (Real.exp_le_exp.mpr h.2)) (abs_nonneg _)
    (hu'.trans h.2)

theorem Y_integrable (U L : ℝ) (hu : Real.log 21 ≤ U) (hl : 0 < L) :
    IntegrableOn Y (Icc U (U+L)) :=
  (Y_memLp U L hu hl).integrable (by norm_num)

theorem Y_sq_integrable (U L : ℝ) (hu : Real.log 21 ≤ U) (hl : 0 < L) :
    IntegrableOn (fun u => (Y u)^2) (Icc U (U+L)) :=
  (Y_memLp U L hu hl).integrable_sq

#print axioms measurable_Y
#print axioms Y_integrable
#print axioms Y_sq_integrable

end TailObservable

end
