import GrossCrossings.Directional.SignFiberEdgeRatio

/-!
# Conditioning on the entire region z > 2

Here H is total mass and B a is cumulative mass through cutoff a.
The ordinary component contributes one to the denominator and zero to
the numerator at every fixed transformed cutoff.
-/

namespace GrossCrossings.Directional.SignFiberOuter

open Real Filter Topology SignFiberEdgeRatio SignFiberBeyond SignFiberClipped

variable {r : ℕ → ℕ} {Q H : ℕ → ℝ} {B : ℕ → ℝ → ℝ} {t L : ℝ}

/-- The two residuals have limits even when the common scale oscillates. -/
theorem residuals
    (hr : Tendsto r atTop atTop) (ht : 0 ≤ t)
    (hH : Tendsto (fun n => H n - (1 + Q n * ((r n : ℝ) / (r n - 3 : ℝ))))
      atTop (𝓝 0))
    (h₂ : Tendsto (fun n => B n 2 - Q n * K (r n) 2) atTop (𝓝 0))
    (ha : Tendsto (fun n => B n (cut (r n) t) - Q n * K (r n) (cut (r n) t))
      atTop (𝓝 0)) :
    Tendsto (fun n => H n - B n 2 - scale (r n) (Q n)) atTop (𝓝 1) ∧
    Tendsto (fun n => B n (cut (r n) t) - B n 2 - scale (r n) (Q n) * (1 - exp (-t)))
      atTop (𝓝 0) := by
  constructor
  · have h := (hH.sub h₂).const_add 1
    rw [sub_zero, add_zero] at h
    refine h.congr' (.of_forall fun n => ?_)
    unfold scale
    ring
  · have h := ha.sub h₂
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 3)] with n hj
    unfold cut scale
    linear_combination Q n * K_tail_exp hj ht

/-- Finite scale gives an exponential component of weight L/(1+L).
The rest escapes beyond every fixed transformed cutoff. -/
theorem finite_limit
    (hr : Tendsto r atTop atTop) (ht : 0 ≤ t)
    (hH : Tendsto (fun n => H n - (1 + Q n * ((r n : ℝ) / (r n - 3 : ℝ))))
      atTop (𝓝 0))
    (h₂ : Tendsto (fun n => B n 2 - Q n * K (r n) 2) atTop (𝓝 0))
    (ha : Tendsto (fun n => B n (cut (r n) t) - Q n * K (r n) (cut (r n) t))
      atTop (𝓝 0))
    (hL : 0 ≤ L) (hs : Tendsto (fun n => scale (r n) (Q n)) atTop (𝓝 L)) :
    Tendsto (fun n => H n - B n 2) atTop (𝓝 (1 + L)) ∧
    Tendsto (fun n => (B n (cut (r n) t) - B n 2) / (H n - B n 2)) atTop
      (𝓝 (L * (1 - exp (-t)) / (1 + L))) := by
  obtain ⟨hd, hn⟩ := residuals hr ht hH h₂ ha
  have hd' := hd.add hs
  have hn' := hn.add (hs.mul_const (1 - exp (-t)))
  simp only [sub_add_cancel, zero_add] at hd' hn'
  exact ⟨hd', hn'.div hd' (by positivity)⟩

/-- Divergent scale removes the escaping component. -/
theorem infinite_limit
    (hr : Tendsto r atTop atTop) (ht : 0 ≤ t)
    (hH : Tendsto (fun n => H n - (1 + Q n * ((r n : ℝ) / (r n - 3 : ℝ))))
      atTop (𝓝 0))
    (h₂ : Tendsto (fun n => B n 2 - Q n * K (r n) 2) atTop (𝓝 0))
    (ha : Tendsto (fun n => B n (cut (r n) t) - Q n * K (r n) (cut (r n) t))
      atTop (𝓝 0))
    (hs : Tendsto (fun n => scale (r n) (Q n)) atTop atTop) :
    Tendsto (fun n => H n - B n 2) atTop atTop ∧
    Tendsto (fun n => (B n (cut (r n) t) - B n 2) / (H n - B n 2)) atTop
      (𝓝 (1 - exp (-t))) := by
  obtain ⟨hd, hn⟩ := residuals hr ht hH h₂ ha
  constructor
  · simpa only [add_sub_cancel] using hs.atTop_add hd
  · have hd' := (hd.div_atTop hs).add_const 1
    have hn' := (hn.div_atTop hs).add_const (1 - exp (-t))
    rw [zero_add] at hd' hn'
    have h := hn'.div hd' one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hpos
    rw [Pi.div_apply, sub_div (B n (cut (r n) t) - B n 2),
      mul_div_cancel_left₀ _ hpos.ne', sub_add_cancel,
      sub_div (H n - B n 2), div_self hpos.ne', sub_add_cancel,
      div_div_div_cancel_right₀ hpos.ne']

end GrossCrossings.Directional.SignFiberOuter
