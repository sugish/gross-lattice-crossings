import GrossCrossings.Directional.SignFiberAssemblyLink
import GrossCrossings.Directional.SignFiberEdgeWeight
import GrossCrossings.Directional.SignFiberOrder
import GrossCrossings.Directional.SignFiberEdgeUniform

/-!
# The interval (2,3] at a fixed integer shift

No convergence of the rounding phase is needed. The analytic hypothesis is
an absolute error for the cumulative moments, uniform on [2,3]. The factor
multiplying the kernel is bounded below by the finite crossing estimate.
-/

namespace GrossCrossings.Directional.SignFiberAtEdge

open Filter Topology Real SignFiberAssemblyLink SignFiberPrime SignFiberWindow
  SignFiberEdgeRatio SignFiberUnified SignFiberEdgeUniform SignFiberShape

variable {a : ℕ} {m R : ℕ → ℕ} {j : ℤ} {B : ℕ → ℝ → ℝ} {c t : ℝ}

/-- Lower endpoint included, upper endpoint eventually respected. -/
theorem in_interval (hr : Tendsto R atTop atTop) (ht : 0 ≤ t) :
    ∀ᶠ n in atTop, cut (R n) t ∈ Set.Icc (2 : ℝ) 3 := by
  have hh : Tendsto (fun n => (R n : ℝ) - 3) atTop atTop := by
    have hn : Tendsto (fun n => (R n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
    refine tendsto_atTop.2 fun u => ?_
    filter_upwards [hn.eventually (eventually_ge_atTop (u + 3))] with n h
    linarith only [h]
  have hx : Tendsto (fun n => cut (R n) t) atTop (𝓝 2) := by
    simpa [cut, Function.comp_def] using
      (((Real.continuous_exp.tendsto _).comp (hh.const_div_atTop t)).const_mul (2 : ℝ))
  filter_upwards [hx.eventually (gt_mem_nhds (by norm_num : (2:ℝ) < 3)),
    hh.eventually (eventually_gt_atTop 0)] with n hu hl
  have hn := Real.one_le_exp (x := t / ((R n : ℝ) - 3)) (div_nonneg ht hl.le)
  exact ⟨by unfold cut; linarith only [hn], hu.le⟩

/-- The ratio uses differences of two restricted moments. Replacing B(3)
by the total moment would retain the ordinary region. -/
theorem conditional (h : SignFiberPNT.PNT) (hc : AtCenter (q a) m)
    (hr : Tendsto R atTop atTop) (hc' : 0 < c)
    (hB : ∀ᶠ n in atTop, Approx (R n) (B n) (A * grid a m R j n)
      (exp (-c * (size m R j n : ℝ)))) (ht : 0 ≤ t) :
    (∀ᶠ n in atTop, 0 < B n 3 - B n 2) ∧
    Tendsto (fun n => (B n 3 - B n (cut (R n) t)) / (B n 3 - B n 2))
      atTop (𝓝 (exp (-t))) := by
  have hs := size_atTop hc hr j
  have hsub := SignFiberOrder.order_sublinear (r := R) hs (shift_scale h hc hr j)
  have hrm : ∀ᶠ n in atTop, R n ≤ size m R j n := by
    filter_upwards [hsub.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
      hs.eventually (eventually_gt_atTop 0)] with n h₁ h₂
    exact_mod_cast ((div_lt_one (by exact_mod_cast h₂ : (0:ℝ) < size m R j n)).mp h₁).le
  refine SignFiberEdgeLimit.edge_limit_of_exp (B := B) ht hr hs hrm hc'
    (SignFiberEdgeWeight.exp_le hc hr j hc') ?_ ?_ ?_
  · exact hB.mono fun _ hn => hn 2 (by norm_num)
  · filter_upwards [hB, in_interval hr ht] with n hn hi
    exact hn _ hi
  · exact hB.mono fun _ hn => hn 3 (by norm_num)

end GrossCrossings.Directional.SignFiberAtEdge
