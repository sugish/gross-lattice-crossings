import GrossCrossings.Directional.SignFiberWindow

/-!
# From upper and lower tests to the jump in the ordinary tail

The inputs describe the two displaced chord tests, the overcount by
several rows and a bound for the other strata.  All errors are in units
of the main scale, which is allowed to vanish arbitrarily quickly.
-/

namespace GrossCrossings.Directional.SignFiberDyadicLaw

open Filter Topology
noncomputable section

/-- `a` is the total tail in units of the scale. `c` counts successful
rows on the central shell with multiplicity. `d` bounds both the excess
and the omitted mass. The lower test allows full coverage at equality. -/
structure Tests (a c t h e d : ℝ) : Prop where
  low : 1 / (min 1 (t + h)) ^ 3 - e ≤ c
  high : c ≤ 1 / (t - h) ^ 3 + e
  excess : c - d ≤ a
  missing : a ≤ c + d

variable {a c t h e d : ℕ → ℝ}

theorem tail (ht : ∀ᶠ i in atTop, 1/2 ≤ t i ∧ t i ≤ 1)
    (hh : Tendsto h atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 0))
    (H : ∀ᶠ i in atTop, Tests (a i) (c i) (t i) (h i) (e i) (d i)) :
    Tendsto (fun i => a i * t i ^ 3) atTop (𝓝 1) := by
  have ht3 : ∀ᶠ i in atTop, |t i ^ 3| ≤ 1 := by
    filter_upwards [ht] with i hi
    have hi0 : 0 ≤ t i := by linarith [hi.1]
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ hi0 hi.2
  have herr (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun i => f i * t i ^ 3) atTop (𝓝 0) := by
    have hfn := hf.norm
    rw [norm_zero] at hfn
    refine squeeze_zero_norm' ?_ hfn
    filter_upwards [ht3] with i hi
    rw [norm_mul, Real.norm_eq_abs (t i ^ 3)]
    exact mul_le_of_le_one_right (norm_nonneg _) hi
  have hr : Tendsto (fun i => h i / t i) atTop (𝓝 0) := by
    have h2 := hh.norm.mul_const 2
    rw [norm_zero, zero_mul] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [ht] with i hi
    have h0 : 0 < t i := by linarith [hi.1]
    rw [norm_div, Real.norm_of_nonneg h0.le, div_le_iff₀ h0, mul_assoc]
    exact le_mul_of_one_le_right (norm_nonneg _) (by linarith [hi.1])
  have hcut : Tendsto (fun i => min 1 (t i + h i) / t i) atTop (𝓝 1) := by
    have hb := tendsto_const_nhds (x := (1:ℝ)) |>.add hr
    rw [add_zero] at hb
    have hl := (tendsto_const_nhds (x := (1:ℝ))).min hb
    rw [min_self] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hb ?_ ?_
    · filter_upwards [ht] with i hi
      have h0 : 0 < t i := by linarith [hi.1]
      change min 1 (1 + h i / t i) ≤ min 1 (t i + h i) / t i
      rw [le_div_iff₀ h0]
      refine le_min (le_trans (mul_le_of_le_one_left h0.le (min_le_left _ _)) hi.2) ?_
      apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h0.le)
      rw [add_mul, one_mul, div_mul_cancel₀ _ h0.ne']
    · filter_upwards [ht] with i hi
      have h0 : 0 < t i := by linarith [hi.1]
      change min 1 (t i + h i) / t i ≤ 1 + h i / t i
      rw [div_le_iff₀ h0, add_mul, one_mul, div_mul_cancel₀ _ h0.ne']
      exact min_le_right _ _
  have hm := (tendsto_const_nhds (x := (1:ℝ))).sub hr
  rw [sub_zero] at hm
  have lo := (((hcut.pow 3).inv₀ (by norm_num)).sub (herr _ he)).sub (herr _ hd)
  have up := (((hm.pow 3).inv₀ (by norm_num)).add (herr _ he)).add (herr _ hd)
  simp only [one_pow, inv_one, sub_zero, add_zero] at lo up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
  · filter_upwards [H, ht] with i hH hi
    have h0 : 0 < t i := by linarith [hi.1]
    have hh' := mul_le_mul_of_nonneg_right
      ((sub_le_sub hH.low (le_refl (d i))).trans hH.excess) (pow_nonneg h0.le 3)
    rw [sub_mul, sub_mul, one_div, inv_mul_eq_div] at hh'
    simpa only [div_pow, inv_div] using hh'
  · filter_upwards [H, ht] with i hH hi
    have h0 : 0 < t i := by linarith [hi.1]
    have hh' := mul_le_mul_of_nonneg_right
      (hH.missing.trans (add_le_add hH.high (le_refl (d i)))) (pow_nonneg h0.le 3)
    rw [add_mul, add_mul, one_div, inv_mul_eq_div] at hh'
    have hid : 1 - h i / t i = (t i - h i) / t i := by
      rw [sub_div, div_self h0.ne']
    simpa only [hid, div_pow, inv_div] using hh'

/-- After scaling the jump by 2^r/8, the remaining factors are
the two relative errors, the endpoint correction and the tilted ratio.
Here `p` is the tail before the step, `p'` the tail after it,
`l` and `l'` are the scales L_k and L_(k+1). -/
theorem jump {p p' l l' q : ℕ → ℝ} {r k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop)
    (hp : Tendsto (fun i => p i / l i) atTop (𝓝 1))
    (hp' : Tendsto (fun i => p' i / l' i *
      (((2:ℝ)^k i + 1) / 2^(k i + 1)) ^ 3) atTop (𝓝 1))
    (hl : ∀ᶠ i in atTop, l' i / l i * 2^r i = q i)
    (hq : Tendsto q atTop (𝓝 1)) :
    Tendsto (fun i => p' i / p i / (8 / 2^r i)) atTop (𝓝 1) := by
  have hi := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).comp hk
  have ht : Tendsto (fun i => ((2:ℝ)^k i + 1) / 2^(k i + 1)) atTop (𝓝 (1/2)) := by
    have hx := (tendsto_const_nhds (x := (1:ℝ))).add hi.inv_tendsto_atTop
    rw [add_zero] at hx
    refine (hx.div_const 2).congr' (Eventually.of_forall fun i => ?_)
    change (1 + ((2:ℝ) ^ k i)⁻¹) / 2 = ((2:ℝ) ^ k i + 1) / 2 ^ (k i + 1)
    rw [pow_succ]
    field_simp
  have hnew := hp'.div (ht.pow 3) (by norm_num)
  have hlim := (((hnew.div hp one_ne_zero).mul hq).div_const 8)
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [hl, hp.eventually_ne one_ne_zero, hq.eventually_ne one_ne_zero]
    with i hi' hpi hqi
  have hl0 : l i ≠ 0 := by
    intro h
    simp [h] at hpi
  have hp0 : p i ≠ 0 := by
    intro h
    simp [h] at hpi
  have hl'0 : l' i ≠ 0 := by
    intro h
    simp [← hi', h] at hqi
  simp only [← hi']
  field_simp

/-- Conditional probability of equality, for a nonzero conditioning tail. -/
theorem atom {p p' : ℕ → ℝ} {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop)
    (hp : ∀ᶠ i in atTop, p i ≠ 0)
    (hj : Tendsto (fun i => p' i / p i / (8 / 2^r i)) atTop (𝓝 1)) :
    Tendsto (fun i => (p i - p' i) / p i) atTop (𝓝 1) := by
  have hi := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).comp hr
  have hx := (tendsto_const_nhds (x := (1:ℝ))).sub
    (hj.mul (hi.inv_tendsto_atTop.const_mul 8))
  rw [mul_zero, mul_zero, sub_zero] at hx
  refine hx.congr' ?_
  filter_upwards [hp] with i h
  change 1 - p' i / p i / (8 / 2^r i) * (8 * ((2:ℝ) ^ r i)⁻¹) = _
  rw [← div_eq_mul_inv, div_mul_cancel₀ _ (by positivity), sub_div, div_self h]

/-- Within a band there is no loss at a single step. The two tests
have the same scale and their relative positions differ by a factor
1 + 1/n, with n tending to infinity. -/
theorem interior {p p' l n b : ℕ → ℝ}
    (hn : Tendsto n atTop atTop)
    (hp : Tendsto (fun i => p i / l i * (n i / b i)^3) atTop (𝓝 1))
    (hp' : Tendsto (fun i => p' i / l i * ((n i + 1) / b i)^3) atTop (𝓝 1)) :
    Tendsto (fun i => p' i / p i) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).add hn.inv_tendsto_atTop
  rw [add_zero] at ht
  have hh := (hp'.div hp one_ne_zero).div (ht.pow 3) (by norm_num)
  norm_num at hh
  refine hh.congr' ?_
  filter_upwards [hp.eventually_ne one_ne_zero, hn.eventually (eventually_gt_atTop 0)]
    with i hi hni
  have hl : l i ≠ 0 := by
    intro h
    simp [h] at hi
  have hb : b i ≠ 0 := by
    intro h
    simp [h] at hi
  have hpi : p i ≠ 0 := by
    intro h
    simp [h] at hi
  have hn1 : 0 < n i + 1 := by positivity
  simp only [Pi.div_apply]
  field_simp

end
end GrossCrossings.Directional.SignFiberDyadicLaw
