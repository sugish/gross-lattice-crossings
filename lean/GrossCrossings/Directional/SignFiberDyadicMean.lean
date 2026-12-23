import GrossCrossings.Directional.SignFiberDyadicBand
import GrossCrossings.Directional.SignFiberDyadicJensen
import GrossCrossings.Directional.SignFiberRetilt
import GrossCrossings.Directional.SignFiberGeneralWeights
import GrossCrossings.Directional.SignFiberWindow

/-!
# Limiting tilted mean along the prime grid

At every fixed t, the log normalizer per coordinate converges at the
perturbed tilt exp(t) w. Jensen supplies a supporting line with slope
equal to the normalized mean. Two fixed secants then identify the limit
of those slopes. No differentiation of error terms is used.
-/

namespace GrossCrossings.Directional.SignFiberDyadicMean

open Real Finset Filter Topology SignFiberTilt SignFiberDyadicBand
  SignFiberDyadicJensen SignFiberRetilt SignFiberGeneral SignFiberWindow
  SignFiberCrossing SignTransition

noncomputable section

/-- A supporting line at zero suffices. The threshold for convergence of
the ordinates may depend on the fixed argument t. -/
theorem supporting_limit {L : ℕ → ℝ → ℝ} {B : ℕ → ℝ} {F : ℝ → ℝ} {b : ℝ}
    (hL : ∀ t, Tendsto (fun n => L n t) atTop (𝓝 (F t)))
    (hs : ∀ t, ∀ᶠ n in atTop, B n * t ≤ L n t - L n 0)
    (hd : HasDerivAt F b 0) : Tendsto B atTop (𝓝 b) := by
  have ht : Tendsto (fun t => (F t - F 0) / t) (𝓝[≠] 0) (𝓝 b) := by
    simpa only [zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hd.tendsto_slope_zero
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have he : ∀ᶠ t in 𝓝[<] (0:ℝ), t < 0 ∧ x < (F t - F 0) / t :=
      Filter.Eventually.and self_mem_nhdsWithin ((ht.mono_left (nhdsLT_le_nhdsNE 0)).eventually (lt_mem_nhds hx))
    obtain ⟨t,ht',hf⟩ := he.exists
    have hh := ((hL t).sub (hL 0)).div_const t
    filter_upwards [hs t,hh.eventually (lt_mem_nhds hf)] with n hn hl
    exact lt_of_not_ge fun hx' => not_lt_of_ge (mul_le_mul_of_nonpos_right hx' ht'.le)
      (hn.trans_lt ((lt_div_iff_of_neg ht').mp hl))
  · intro x hx
    have he : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ (F t - F 0) / t < x :=
      Filter.Eventually.and self_mem_nhdsWithin ((ht.mono_left (nhdsGT_le_nhdsNE 0)).eventually (gt_mem_nhds hx))
    obtain ⟨t,ht',hf⟩ := he.exists
    have hh := ((hL t).sub (hL 0)).div_const t
    filter_upwards [hs t,hh.eventually (gt_mem_nhds hf)] with n hn hl
    exact (mul_lt_mul_iff_left₀ ht').mp (hn.trans_lt ((div_lt_iff₀ ht').mp hl))

private theorem derivative {d : ℝ} (hd : 0 < d) :
    HasDerivAt (fun t => f (exp t * d)) (d * log (1+1/d)) 0 := by
  have df : HasDerivAt f (log (1+d) - log d) d := by
    have h := (hasDerivAt_id' d).const_add 1
    have hn : 1 + d ≠ 0 := by positivity
    have h' := (h.mul (h.log hn)).sub ((hasDerivAt_id' d).mul (hasDerivAt_log hd.ne'))
    simp only [one_div, one_mul, mul_inv_cancel₀ hn, mul_inv_cancel₀ hd.ne',
      add_sub_add_right_eq_sub] at h'
    exact h'
  have he := (hasDerivAt_exp 0).mul_const d
  have hf : HasDerivAt f (log (1+d) - log d) (exp 0*d) := by simpa using df
  rw [show (1:ℝ)+1/d = (1+d)/d by field_simp; ring, log_div (by positivity) hd.ne',
    mul_comm d]
  simpa only [exp_zero,one_mul,Function.comp_def] using hf.comp 0 he

variable {m p : ℕ → ℕ} {w : ℕ → ℝ} {d c : ℝ}

private theorem factor_eq (p : ℕ → ℕ) (m : ℕ) (w : ℝ) :
    factor univ (fun i : Fin m => (p i : ℝ)) w = P p w m :=
  Fin.prod_univ_eq_prod_range (fun i => ((p i : ℝ) + w) / ((p i : ℝ)+1)) m

/-- The statement also holds on every positive scale p_i ~ c i log i,
with the multiplier satisfying w / (m log m) → c d. -/
theorem scale_limit (hs : Scale p c) (hm : Tendsto m atTop atTop) (hd : 0 < d)
    (hw : Tendsto (fun n => w n / ((m n : ℝ) * log (m n))) atTop (𝓝 (c*d))) :
    Tendsto (fun n => A univ (fun i : Fin (m n) => (p i : ℝ)) (w n) / (m n : ℝ))
      atTop (𝓝 (d * log (1+1/d))) := by
  apply supporting_limit (L := fun n t => log (P p (exp t * w n) (m n)) / (m n:ℝ))
      _ _ (derivative hd)
  · intro t
    apply hs.moving_product hm (mul_pos (exp_pos t) hd)
    simpa only [mul_div_assoc, mul_left_comm c (exp t)] using hw.const_mul (exp t)
  · intro t
    filter_upwards [hm.eventually_gt_atTop 1, hw.eventually
      (lt_mem_nhds (mul_pos hs.cpos hd))] with n hn hpos
    have hm1 : 1 < (m n:ℝ) := by exact_mod_cast hn
    have hw' : 0 < w n := by
      have hlog := log_pos hm1
      have hprod := mul_pos (zero_lt_one.trans hm1) hlog
      simpa only [zero_mul] using (lt_div_iff₀ hprod).mp hpos
    have hp : ∀ i ∈ (univ : Finset (Fin (m n))), 0 ≤ (p i : ℝ) := fun _ _ => Nat.cast_nonneg _
    have hb := log_le_log (exp_pos _) (normalizer_lower hp hw' t)
    rw [log_exp, log_div (SignFiberDyadicTilt.factor_pos hp (mul_pos (exp_pos t) hw')).ne'
      (SignFiberDyadicTilt.factor_pos hp hw').ne',factor_eq,factor_eq] at hb
    rw [exp_zero,one_mul,div_mul_eq_mul_div,← sub_div]
    exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)

/-- Prime-grid specialization, with an arbitrary subsequence of sizes. -/
theorem limit (hs : PrimeScale (SignFiberPrime.q 1))
    (hm : Tendsto m atTop atTop) (hd : 0 < d)
    (hw : Tendsto (fun n => w n / ((m n : ℝ) * log (m n))) atTop (𝓝 d)) :
    Tendsto (fun n => A univ (N (m n)) (w n) / (m n : ℝ))
      atTop (𝓝 (d * log (1+1/d))) := by
  have h : Scale (SignFiberPrime.q 1) 1 :=
    ⟨SignFiberPrime.q_strictMono 1,fun i => (SignFiberPrime.q_prime 1 i).pos,zero_lt_one,hs⟩
  exact scale_limit h hm hd (by simpa only [one_mul] using hw)

end
end GrossCrossings.Directional.SignFiberDyadicMean
