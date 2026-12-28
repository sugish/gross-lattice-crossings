import GrossCrossings.Directional.ReturnDomainMatrix
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The limiting cofactor inequalities

All limits allow moving rescaled coordinates. Neither a rate for the
determinant nor convergence of the last diagonal entry is assumed.
-/

namespace GrossCrossings.Directional.ReturnDomain

open Filter Topology
noncomputable section

def limitValue (i : Fin 3) (w : Space) : ℝ :=
  ![(w.1 0)^2 + (w.1 1)^2 - w.2.1,
    (w.1 0)^2 + (w.1 2)^2 - w.2.2,
    w.2.1 + w.2.2 - (w.1 0)^2] i

theorem minor_zero (w : Space) : minor 0 w = 1 := by simp [minor]

theorem correction_zero (w : Space) :
    correction 0 w = -w.2.1 - w.2.2 + (w.1 0)^2 + (w.1 1)^2 + (w.1 2)^2 := by
  simp [correction, minor_zero, numerator]
  ring

theorem coefficient_zero (i : Fin 3) (w : Space) :
    coefficient i 0 w = limitValue i w := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with hi | hi | hi <;>
    subst i <;> simp only [coefficient, limitValue, Matrix.cons_val, correction_zero] <;> ring

theorem mem_domain_iff (w : Space) :
    w ∈ domain ↔ ∀ i, limitValue i w ≤ 2/3 := by
  change admissible _ _ _ _ _ ↔ _
  unfold admissible
  constructor
  · rintro ⟨ha, hb, hc⟩ i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with hi | hi | hi <;>
      subst i <;> simp only [limitValue, Matrix.cons_val] <;> linarith
  · intro hh
    have ha := hh 0
    have hb := hh 1
    have hc := hh 2
    simp only [limitValue, Matrix.cons_val] at ha hb hc
    exact ⟨by linarith, by linarith, by linarith⟩

theorem minor_continuous : Continuous (fun q : ℝ × Space => minor q.1 q.2) := by
  unfold minor
  fun_prop

theorem correction_continuousAt (w : Space) :
    ContinuousAt (fun q : ℝ × Space => correction q.1 q.2) (0,w) := by
  apply ContinuousAt.div _ minor_continuous.continuousAt
  · simp [minor_zero]
  · unfold numerator
    fun_prop

theorem coefficient_continuousAt (i : Fin 3) (w : Space) :
    ContinuousAt (fun q : ℝ × Space => coefficient i q.1 q.2) (0,w) := by
  have hc := correction_continuousAt w
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with hi | hi | hi <;>
    subst i <;> simp only [coefficient, Matrix.cons_val] <;> fun_prop

variable {ι : Type*} {f : Filter ι} {s r l : ι → ℝ} {u : ι → Space} {w : Space}

theorem minor_ne (hs : Tendsto s f (𝓝 0)) (hu : Tendsto u f (𝓝 w)) :
    ∀ᶠ j in f, minor (s j) (u j) ≠ 0 := by
  have hm : Tendsto (fun j => minor (s j) (u j)) f (𝓝 (minor 0 w)) :=
    (minor_continuous.tendsto (0,w)).comp (hs.prodMk_nhds hu)
  exact hm.eventually_ne (by simp [minor_zero])

theorem tendsto_last (hs : Tendsto s f (𝓝 0)) (hu : Tendsto u f (𝓝 w))
    (hpos : ∀ᶠ j in f, 0 < s j) (hr : ∀ᶠ j in f, r j ≠ 0)
    (hd : ∀ᶠ j in f, (frame (s j) (r j) (l j) (u j)).det = (r j)^3) :
    Tendsto (fun j => (l j / r j - 1) / s j) f
      (𝓝 (-w.2.1 - w.2.2 + (w.1 0)^2 + (w.1 1)^2 + (w.1 2)^2)) := by
  have hc := (correction_continuousAt w).tendsto.comp (hs.prodMk_nhds hu)
  change Tendsto (fun j => correction (s j) (u j)) f (𝓝 (correction 0 w)) at hc
  rw [correction_zero w] at hc
  refine hc.congr' ?_
  filter_upwards [hpos, hr, hd, minor_ne hs hu] with j hj hjr hjd hjm
  rw [(completion_iff hj.le hjr hjm).mp hjd, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hj.ne']

theorem tendsto_diagonal (i : Fin 3) (hs : Tendsto s f (𝓝 0)) (hu : Tendsto u f (𝓝 w))
    (hpos : ∀ᶠ j in f, 0 < s j) (hr : ∀ᶠ j in f, r j ≠ 0)
    (hd : ∀ᶠ j in f, (frame (s j) (r j) (l j) (u j)).det = (r j)^3) :
    Tendsto (fun j => (diagonal i (s j) (r j) (l j) (u j) - 1) / s j)
      f (𝓝 (limitValue i w)) := by
  rw [← coefficient_zero]
  have hc : Tendsto (fun j => coefficient i (s j) (u j)) f (𝓝 (coefficient i 0 w)) :=
    (coefficient_continuousAt i w).tendsto.comp (hs.prodMk_nhds hu)
  refine hc.congr' ?_
  filter_upwards [hpos, hr, hd, minor_ne hs hu] with j hj hjr hjd hjm
  rw [diagonal_eq hj.le hjr hjm hjd, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hj.ne']

theorem tendsto_threshold (hs : Tendsto s f (𝓝 0)) (hpos : ∀ᶠ j in f, 0 < s j) :
    Tendsto (fun j => (Real.exp (2*s j/3)-1) / s j) f (𝓝 (2/3)) := by
  have hder : HasDerivAt (fun x : ℝ => Real.exp (2*x/3)) (2/3) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul 2).div_const 3).exp
  have hs' : Tendsto s f (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, hpos.mono fun _ h => h.ne'⟩
  simpa only [Function.comp_def, slope_def_field, mul_zero, zero_div, Real.exp_zero,
    sub_zero] using (hasDerivAt_iff_tendsto_slope.mp hder).comp hs'

end
end GrossCrossings.Directional.ReturnDomain
