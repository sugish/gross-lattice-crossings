import GrossCrossings.Directional.SignFiberWindow

/-!
# Critical positions for lists with a general leading constant

The entries may, for example, be effective denominators ψ(nᵢ) − 1.
The hypotheses concern the entries themselves. No assertions about the
error of an observed moment are needed for these product statements.
-/

namespace GrossCrossings.Directional.SignFiberGeneral

open Finset Filter Topology Real SignFiberCenter SignFiberCrossing SignFiberLocation
  SignFiberRounding SignFiberWindow
noncomputable section

variable {p m : ℕ → ℕ} {c d : ℝ}

/-- Zero-based indexing, with an arbitrary positive leading constant. -/
structure Scale (p : ℕ → ℕ) (c : ℝ) : Prop where
  mono : StrictMono p
  pos : ∀ i, 0 < p i
  cpos : 0 < c
  asymp : Tendsto (fun i : ℕ => (p i : ℝ) / (((i : ℝ)+1) * log ((i : ℝ)+1))) atTop (𝓝 c)

theorem Scale.mean_abs (h : Scale p c) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i ∈ range n, |log ((p i : ℝ) / ((c * ((i : ℝ)+1)) * log (n : ℝ)))|) atTop (𝓝 0) := by
  have hc := h.cpos
  let g (i : ℕ) := log ((p i : ℝ) / (c * ((i : ℝ)+1)))
  let k (j : ℕ) := log (log (j : ℝ))
  have hg : Tendsto (fun i => g i - k (i+1)) atTop (𝓝 0) := by
    have hu := h.asymp.div_const c
    rw [div_self hc.ne'] at hu
    have ht := hu.log one_ne_zero
    rw [log_one] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    have hpi : (0 : ℝ) < p i := Nat.cast_pos.mpr (h.pos i)
    have hi' : 0 < (i : ℝ) := Nat.cast_pos.mpr hi
    dsimp only [g, k]
    rw [Nat.cast_add, Nat.cast_one, div_right_comm, div_mul_eq_div_div, ← div_mul_eq_div_div
      (p i : ℝ) c ((i:ℝ)+1), log_div (by positivity) (log_pos (by linarith)).ne']
  refine (SignFiberLogAverage.moving_average hg SignFiberLogAverage.log_log_slow).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  refine congrArg ((n : ℝ)⁻¹ * ·) (sum_congr rfl ?_)
  intro i _
  have hpi : (0 : ℝ) < p i := Nat.cast_pos.mpr (h.pos i)
  rw [div_mul_eq_div_div, log_div (by positivity) (log_pos hn').ne']

theorem comparison (h : Scale p c) {n : ℕ} (hn : 2 ≤ n) (hd : 0 < d) :
    |log (P p ((c*d) * ((n:ℝ) * log n)) n) / n -
        (∑ i ∈ range n, log (1 + d * n / ((i : ℝ) + 1))) / n| ≤
      (n : ℝ)⁻¹ * (∑ i ∈ range n, |log ((p i : ℝ) / ((c * ((i : ℝ)+1)) * log n))|) +
        (∑ i ∈ range n, log (1 + 1 / (p i : ℝ))) / n := by
  have hc := h.cpos
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have hl := log_pos hn'
  have hnz : ∀ i ∈ range n, ((p i : ℝ) + c*d * (n * log n)) / ((p i : ℝ) + 1) ≠ 0 :=
    fun i _ => by have := h.pos i; positivity
  rw [P, log_prod hnz, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)),
    ← div_eq_inv_mul, ← add_div, ← sum_sub_distrib, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  refine sum_le_sum fun i _ => ?_
  have hv := SignFiberComparison.local_bound (Nat.cast_pos.mpr (h.pos i) : 0 < (p i : ℝ))
    (show 0 < c * ((i : ℝ) + 1) * log n by positivity)
    (show 0 < c*d * (n * log n) by positivity)
  rwa [show c*d * (n * log n) / (c * ((i : ℝ) + 1) * log n) =
    d * n / ((i : ℝ) + 1) by field_simp] at hv

theorem Scale.product_limit (h : Scale p c) (hd : 0 < d) :
    Tendsto (fun n : ℕ => log (P p ((c * d) * ((n : ℝ) * log n)) n) / (n : ℝ))
      atTop (𝓝 (SignTransition.f d)) := by
  have herr := h.mean_abs.add (SignFiberComparison.correction_tendsto h.mono)
  rw [zero_add] at herr
  let main (n : ℕ) := (∑ i ∈ range n, log (1 + d * (n:ℝ) / ((i:ℝ) + 1))) / (n:ℝ)
  have ht : Tendsto (fun n : ℕ =>
      log (P p ((c*d) * ((n : ℝ) * log n)) n) / (n : ℝ) - main n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Real.norm_eq_abs]
    exact comparison h hn hd
  have he := ht.add (SignFiberEntropy.limit hd)
  rw [zero_add] at he
  exact he.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)

/-- Invert the exact product at the entropy level. The multiplier c shifts
the location but does not change the root of the entropy equation. -/
theorem Scale.locate (h : Scale p c) (hm : Tendsto m atTop atTop) {u : ℕ → ℝ}
    (hu : ∀ᶠ r in atTop, 0 < u r)
    (hlog : Tendsto (fun r => log (P p (u r) (m r)) / (m r : ℝ)) atTop (𝓝 (log 2))) :
    Tendsto (fun r => u r / ((m r : ℝ) * log (m r))) atTop (𝓝 (c*dStar)) := by
  have hc := h.cpos
  have hm' : ∀ᶠ r in atTop, 0 < ((m r : ℝ) * log (m r)) := by
    filter_upwards [hm.eventually_gt_atTop 1] with r hr
    have hr' : 1 < (m r : ℝ) := by exact_mod_cast hr
    exact mul_pos (zero_lt_one.trans hr') (log_pos hr')
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨e, he, he'⟩ := exists_between (max_lt ha (mul_pos hc dStar_pos))
    have hd := div_pos ((le_max_right _ _).trans_lt he) hc
    have hf : SignTransition.f (e / c) < log 2 :=
      (SignTransition.increasing hd dStar_pos ((div_lt_iff₀' hc).mpr he')).trans_eq f_dStar
    have ht := ((h.product_limit hd).comp hm).eventually_lt hlog hf
    filter_upwards [hu, hm', ht] with r hr hs ht'
    refine ((le_max_left _ _).trans_lt he).trans ?_
    rw [lt_div_iff₀ hs]
    rw [Function.comp_apply, mul_div_cancel₀ _ hc.ne'] at ht'
    exact lt_of_not_ge fun e' => ht'.not_ge (normalized_mono hr e' p (m r))
  · have hd := div_pos ((mul_pos hc dStar_pos).trans hb) hc
    have hf : log 2 < SignTransition.f (b / c) :=
      f_dStar.symm.trans_lt (SignTransition.increasing dStar_pos hd ((lt_div_iff₀' hc).mpr hb))
    have ht := hlog.eventually_lt ((h.product_limit hd).comp hm) hf
    filter_upwards [hm', ht] with r hs ht'
    rw [div_lt_iff₀ hs]
    rw [Function.comp_apply, mul_div_cancel₀ _ hc.ne'] at ht'
    exact lt_of_not_ge fun e' => ht'.not_ge
      (normalized_mono (mul_pos ((mul_pos hc dStar_pos).trans hb) hs) e' p (m r))

theorem Scale.first_location (h : Scale p c) (hc : AtCenter p m) :
    Tendsto (fun r : ℕ => (2:ℝ)^(r-1) / ((m r : ℝ) * log (m r))) atTop (𝓝 (c*dStar)) := by
  have crossed : ∀ᶠ r in atTop, Crosses p r (m r) := hc.mono fun _ hi => Or.inr hi
  exact h.locate (u := fun r => (2:ℝ)^(r-1)) (crossing_atTop h.mono crossed)
    (Eventually.of_forall fun _ => by positivity) (log_limit h.mono crossed)

end
end GrossCrossings.Directional.SignFiberGeneral
