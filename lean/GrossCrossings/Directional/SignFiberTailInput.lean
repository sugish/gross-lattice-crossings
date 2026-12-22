import GrossCrossings.Directional.SignFiberComparison
import GrossCrossings.Directional.SignFiberLocation
import GrossCrossings.Directional.SignFiberTails

/-!
# The fixed-product input suffices for the two fiber tails

`ProductLimit` uses the denominator pᵢ + 1 and a fixed positive multiplier.
Changing this denominator to pᵢ adds a single Cesàro correction, independent
of the multiplier. A one-sided comparison at a slightly larger fixed
argument then gives `PrimeUpper` along the original sequence of orders.
-/

namespace GrossCrossings.Directional.SignFiberTailInput

open Finset Filter Topology Real SignFiberCrossing SignFiberLocation SignFiberTails SignTransition

variable {p m : ℕ → ℕ} {W : ℕ → ℝ} {d : ℝ}

/-- Exact finite correction, also valid for an empty product. -/
theorem log_product (hp : ∀ i, 0 < p i) (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    log (∏ i ∈ range k, (1 + u / (p i : ℝ))) =
      log (P p u k) + ∑ i ∈ range k, log (1 + 1 / (p i : ℝ)) := by
  have hp' (i) : 0 < (p i : ℝ) := Nat.cast_pos.mpr (hp i)
  unfold P
  rw [log_prod (fun i _ => by have := hp' i; positivity),
      log_prod (fun i _ => by have := hp' i; positivity), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have := hp' i
  rw [← log_mul (by positivity) (by positivity)]
  congr 1
  field_simp

/-- The same fixed-multiplier limit for the majorizing product. -/
theorem fixed_limit (hp : ∀ i, 0 < p i) (hlim : ProductLimit p)
    (hcor : Tendsto (fun k : ℕ => (∑ i ∈ range k, log (1 + 1 / (p i : ℝ))) / k)
      atTop (𝓝 0)) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun k : ℕ =>
      log (∏ i ∈ range k, (1 + b * ((k : ℝ) * log k) / (p i : ℝ))) / k)
      atTop (𝓝 (f b)) := by
  have h := (hlim b hb).add hcor
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with k hk
  have h1 : (1 : ℝ) < k := by exact_mod_cast hk
  have h2 := log_pos h1
  rw [log_product hp k (by positivity : 0 ≤ b * ((k : ℝ) * log k)), add_div]

/-- Only an upper comparison is needed. The moving argument is eventually
dominated by a fixed b just to the right of qd, where f b is still below B. -/
theorem primeUpper (hp : ∀ i, 0 < p i) (hlim : ProductLimit p)
    (hcor : Tendsto (fun k : ℕ => (∑ i ∈ range k, log (1 + 1 / (p i : ℝ))) / k)
      atTop (𝓝 0)) (hm : Tendsto m atTop atTop) (hd : 0 < d)
    (hw : Tendsto (fun n => W n / ((m n : ℝ) * log (m n))) atTop (𝓝 d)) :
    PrimeUpper (fun n => range (m n)) (fun i => (p i : ℝ)) W d := by
  intro q hq B hB
  have hcont : Continuous f :=
    (continuous_mul_log.comp (continuous_const.add continuous_id')).sub continuous_mul_log
  have hx : ∀ᶠ b in 𝓝[>] (q*d), q*d < b ∧ f b < B := by
    filter_upwards [self_mem_nhdsWithin,
      hcont.continuousWithinAt.tendsto.eventually (gt_mem_nhds hB)] with b hb hl
    exact ⟨hb, hl⟩
  obtain ⟨b, hb, hfb⟩ := hx.exists
  have hqd := mul_pos hq hd
  have hfix := (fixed_limit hp hlim hcor (hqd.trans hb)).comp hm
  have hqW := hw.const_mul q
  filter_upwards [hm.eventually (eventually_gt_atTop 1), hqW.eventually (gt_mem_nhds hb),
    hqW.eventually (lt_mem_nhds hqd), hfix.eventually (gt_mem_nhds hfb)] with n hn hlt hpos hu
  have h1 : (1 : ℝ) < m n := by exact_mod_cast hn
  have h2 : 0 < (m n : ℝ) * log (m n) := mul_pos (zero_lt_one.trans h1) (log_pos h1)
  have hv : 0 < q * W n := by
    rw [← mul_div_assoc] at hpos
    simpa only [zero_mul] using (lt_div_iff₀ h2).mp hpos
  have hbound : q * W n ≤ b * ((m n : ℝ) * log (m n)) := by
    rw [← mul_div_assoc] at hlt
    exact ((div_lt_iff₀ h2).mp hlt).le
  rw [card_range]
  refine le_trans ?_ (le_of_lt hu)
  refine div_le_div_of_nonneg_right (log_le_log ?_ ?_) (Nat.cast_nonneg _)
  · refine prod_pos fun i _ => ?_
    have : 0 < (p i : ℝ) := Nat.cast_pos.mpr (hp i)
    exact add_pos zero_lt_one (div_pos hv this)
  · refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
    · exact add_nonneg zero_le_one (div_nonneg hv.le (Nat.cast_nonneg _))
    · exact add_le_add_right (div_le_div_of_nonneg_right hbound (Nat.cast_nonneg _)) _

/-- At either first crossing the location theorem supplies the moving
argument, so no additional asymptotic hypothesis on the weight is needed. -/
theorem crossing_tails (hp : StrictMono p) (hp₀ : 0 < p 0) (hlim : ProductLimit p)
    (hc : ∀ᶠ r in atTop, Crosses p r (m r)) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ᶠ r in atTop, ∀ a : ℕ → ℝ,
      (∀ i ∈ range (m r), 0 ≤ a i ∧ a i ≤ 1 / ((p i : ℝ) + 1)) →
        Tails (range (m r)) a ((2 : ℝ) ^ (r - 1)) δ c := by
  have hpos (i) : 0 < p i := hp₀.trans_le (hp.monotone (Nat.zero_le i))
  have hm := crossing_atTop hp hc
  have hu := primeUpper (W := fun r => (2 : ℝ) ^ (r - 1)) hpos hlim
    (SignFiberComparison.correction_tendsto hp) hm dStar_pos (location hp hlim hc)
  exact two_tails dStar_pos f_dStar (by simpa only [card_range] using hm)
    (fun i => Nat.cast_pos.mpr (hpos i)) (Eventually.of_forall fun _ => by positivity) hu

end GrossCrossings.Directional.SignFiberTailInput
