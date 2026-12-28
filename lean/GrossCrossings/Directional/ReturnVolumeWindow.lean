import GrossCrossings.Directional.ReturnDomainIndicator
import GrossCrossings.Directional.ReturnVolumeRadial
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A measurable test for the completed matrix near the cubic return

For a positive scale r, the first two inequalities impose positivity
of the first two leading principal minors. The third one is positive
because the determinant is r^3. The last coordinate is quantified over
real numbers, as appropriate for the local volume problem.
-/

namespace GrossCrossings.Directional.ReturnVolume

open MeasureTheory Set
open scoped Real

noncomputable section

open Filter Topology GrossCrossings.Directional.ReturnDomain

/-- The exact rescaled cofactor test, with a prescribed determinant. -/
def window (s r : ℝ) : Set Space :=
  {w | 0 < 1 + s * w.2.1 ∧ 0 < minor s w ∧
    ∃ l, (frame s r l w).det = r^3 ∧ w ∈ event s r l}

/-- Elimination of the last diagonal makes the real test independent of r. -/
def reduced (s : ℝ) : Set Space :=
  {w | 0 < 1 + s * w.2.1 ∧ 0 < minor s w ∧
    ∀ i, 1 + s * ReturnDomain.coefficient i s w ≤ Real.exp (2*s/3)}

theorem window_eq {s r : ℝ} (hs : 0 ≤ s) (hr : r ≠ 0) :
    window s r = reduced s := by
  ext w
  constructor
  · rintro ⟨ha, hm, l, hd, he⟩
    refine ⟨ha, hm, fun i => ?_⟩
    rw [← diagonal_eq hs hr hm.ne' hd i]
    exact he i
  · rintro ⟨ha, hm, he⟩
    let l := r * (1 + s * correction s w)
    have hd : (frame s r l w).det = r^3 :=
      (completion_iff hs hr hm.ne').mpr (mul_div_cancel_left₀ _ hr)
    refine ⟨ha, hm, l, hd, fun i => ?_⟩
    rw [diagonal_eq hs hr hm.ne' hd]
    exact he i

theorem reduced_measurable (s : ℝ) : MeasurableSet (reduced s) := by
  have ha : Measurable (fun w : Space => 1 + s * w.2.1) := by fun_prop
  have hm : Measurable (minor s) := by unfold minor; fun_prop
  have hc : Measurable (correction s) := by unfold correction numerator; fun_prop
  have hi (i : Fin 3) : Measurable (fun w => 1 + s * coefficient i s w) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with h|h|h <;>
      subst i <;> simp only [ReturnDomain.coefficient, Matrix.cons_val] <;> fun_prop
  have hall : MeasurableSet {w | ∀ i, 1 + s * coefficient i s w ≤ Real.exp (2*s/3)} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (hi i) measurable_const
  exact (measurableSet_lt measurable_const ha).inter
    ((measurableSet_lt measurable_const hm).inter hall)

theorem reduced_eventually {w : Space} (hw : regular w) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), w ∈ reduced s ↔ w ∈ domain := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ha : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < 1 + s * w.2.1 := by
    have h := tendsto_const_nhds (x := (1:ℝ)) |>.add (hs.mul_const w.2.1)
    exact h.eventually (lt_mem_nhds (by simp))
  have hm : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < minor s w := by
    have h := (minor_continuous.tendsto (0,w)).comp (hs.prodMk_nhds tendsto_const_nhds)
    exact h.eventually (lt_mem_nhds (by simp [minor_zero]))
  let l (s : ℝ) := 1 + s * correction s w
  have hd : ∀ᶠ s in 𝓝[>] (0:ℝ), (frame s 1 (l s) w).det = 1^3 := by
    filter_upwards [self_mem_nhdsWithin, hm] with s hp h
    exact (completion_iff (show 0 < s from hp).le one_ne_zero h.ne').mpr (div_one _)
  have he := eventually_event_iff hs (u := fun _ => w) tendsto_const_nhds
    self_mem_nhdsWithin (r := fun _ => 1) (Eventually.of_forall fun _ => one_ne_zero) hd hw
  filter_upwards [self_mem_nhdsWithin, ha, hm, hd, he] with s hp ha' hm' hd' he'
  have hpos : 0 < s := hp
  rw [← he']
  constructor
  · intro h i
    rw [diagonal_eq hpos.le one_ne_zero hm'.ne' hd']
    exact h.2.2 i
  · intro h
    rw [← window_eq hpos.le one_ne_zero]
    exact ⟨ha', hm', l s, hd', h⟩

end

end GrossCrossings.Directional.ReturnVolume
