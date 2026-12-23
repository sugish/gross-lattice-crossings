import GrossCrossings.Directional.ThreePivot
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Rate of the exceptional term for the selector

The parameter m may run through any subsequence. A positive finite limit
of the critical ratio forces r/m to vanish. The finite loss in replacing
the power by a falling factorial is at most r²/M in relative terms.
-/

namespace GrossCrossings.Directional.ThreeExceptionalRate

open Real Filter Topology ThreePrefix ThreePivot

noncomputable section

def falling (m r : ℕ) : ℝ := ((2^(m-1) : ℕ).descFactorial r : ℝ)

private theorem labels_pos (m : ℕ) : 0 < labels m := by unfold labels; positivity

theorem log_critical {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) :
    log (critical m r) = ((r : ℝ) - 1) * log 2 - (log m + log (log m)) := by
  have hm1 : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hl := log_pos hm1
  rw [critical, log_div (by positivity) (by positivity), log_pow,
    Nat.cast_sub hr, Nat.cast_one, log_mul (by positivity) hl.ne']

/-- Exact finite version of the logarithmic rate identity. -/
theorem log_identity {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) :
    log (labels m ^ r * mass m) / m =
    log (critical m r) + 1 - log 2 + remainder m / m -
      (((r : ℝ) / m - 2 / m) * log 2) := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ha : 0 < mass m := ThreeBudget.a_pos oddPrime_ge m
  rw [log_critical hm hr, log_mul (pow_pos (labels_pos m) r).ne' ha.ne',
    log_pow, remainder, labels, log_pow, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  field_simp
  ring

/-- A direct bound for the factorial ratio with no logarithmic input. -/
theorem ratio_bounds (m r : ℕ) (hr : (r : ℝ) ≤ labels m) :
    1 - (r : ℝ)^2 / labels m ≤ falling m r / labels m ^ r ∧
    falling m r / labels m ^ r ≤ 1 := by
  let N := (2 : ℕ)^(m-1)
  have hN : (N : ℝ) = labels m := by simp [N,labels]
  have hn : r ≤ N := by exact_mod_cast (hr.trans_eq hN.symm)
  have hp := labels_pos m
  have hfrac : (r : ℝ) / labels m ≤ 1 := (div_le_iff₀ hp).mpr (by simpa)
  constructor
  · calc
      _ = 1 + (r : ℝ) * (-(r : ℝ) / labels m) := by ring
      _ ≤ (1 + (-(r : ℝ) / labels m))^r := one_add_mul_le_pow
        (by rw [neg_div]; linarith) r
      _ = ((labels m - r) / labels m)^r := by
        rw [sub_div,div_self hp.ne', neg_div,sub_eq_add_neg]
      _ ≤ _ := by
        rw [div_pow]
        apply div_le_div_of_nonneg_right _ (pow_pos hp r).le
        have ha : (N-r)^r ≤ N.descFactorial r :=
          (Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.le_succ N) r) r).trans
            (Nat.pow_sub_le_descFactorial N r)
        rw [← hN, ← Nat.cast_sub hn, falling]
        exact_mod_cast ha
  · rw [div_le_iff₀ (pow_pos hp r), one_mul, ← hN, falling]
    exact_mod_cast Nat.descFactorial_le_pow N r

/-- The elementary exponential comparison is enough to absorb the loss. -/
theorem square_le_labels {m : ℕ} (hm : 7 ≤ m) : (m : ℝ)^2 ≤ labels m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [labels]
  | succ m h ih =>
    have h7 : (7:ℝ) ≤ m := by exact_mod_cast h
    have he : labels (m+1) = labels m * 2 := by
      rw [labels,labels,← pow_succ, Nat.add_sub_cancel, Nat.sub_add_cancel (by omega)]
    rw [he,Nat.cast_succ]
    nlinarith

variable {ι : Type*} {l : Filter ι} {m r : ι → ℕ} {L : ℝ}

private theorem cast_top (hm : Tendsto m l atTop) :
    Tendsto (fun i => (m i : ℝ)) l atTop :=
  tendsto_natCast_atTop_atTop.comp hm

theorem eventually_positive (hm : Tendsto m l atTop) (hL : 0 < L)
    (hc : Tendsto (fun i => critical (m i) (r i)) l (𝓝 L)) :
    ∀ᶠ i in l, 1 ≤ r i := by
  have h := cast_top hm
  have hh := hc.pos_mul_atTop hL (h.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp h))
  filter_upwards [hm.eventually (eventually_ge_atTop 2), hh.eventually (eventually_gt_atTop 1)]
    with i hi hu
  have hp : (1:ℝ) < m i := by exact_mod_cast (show 1 < m i by omega)
  have hl := log_pos hp
  change 1 < critical (m i) (r i) * ((m i : ℝ) * log (m i)) at hu
  rw [critical, div_mul_cancel₀ _ (by positivity)] at hu
  by_contra! hn
  rw [show r i - 1 = 0 by omega,pow_zero] at hu
  exact lt_irrefl _ hu

/-- No growth estimate for the order is assumed. -/
theorem order_small (hm : Tendsto m l atTop) (hL : 0 < L)
    (hc : Tendsto (fun i => critical (m i) (r i)) l (𝓝 L)) :
    Tendsto (fun i => (r i : ℝ) / m i) l (𝓝 0) := by
  have h := cast_top hm
  have hl : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hll : Tendsto (fun i => log (log (m i : ℝ)) / m i) l (𝓝 0) := by
    have hh := ((hl.comp Real.tendsto_log_atTop).mul hl).comp h
    rw [zero_mul] at hh
    refine hh.congr' ?_
    filter_upwards [hm.eventually (eventually_ge_atTop 2)] with i hi
    have hp : (1:ℝ) < m i := by exact_mod_cast (show 1 < m i by omega)
    change log (log (m i : ℝ)) / log (m i) * (log (m i) / m i) = _
    rw [← mul_div_assoc, div_mul_cancel₀ _ (log_pos hp).ne']
  have ht := (((((hc.log hL.ne').div_atTop h).add (hl.comp h)).add hll).add
    ((tendsto_const_nhds (x := log 2)).div_atTop h)).div_const (log 2)
  simp only [add_zero, zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [hm.eventually (eventually_ge_atTop 2), eventually_positive hm hL hc]
    with i hi hri
  have hp : (0:ℝ) < m i := by exact_mod_cast (show 0 < m i by omega)
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  simp only [Function.comp_apply,log_critical hi hri]
  field_simp
  ring

theorem factorial_ratio (hm : Tendsto m l atTop)
    (hs : Tendsto (fun i => (r i : ℝ) / m i) l (𝓝 0)) :
    Tendsto (fun i => falling (m i) (r i) / labels (m i) ^ r i) l (𝓝 1) := by
  have hh := (tendsto_const_nhds (x := (1:ℝ))).sub (hs.pow 2)
  norm_num at hh
  have ha : ∀ᶠ i in l, 1 - ((r i : ℝ) / m i)^2 ≤
      falling (m i) (r i) / labels (m i) ^ r i ∧
      falling (m i) (r i) / labels (m i) ^ r i ≤ 1 := by
    filter_upwards [hm.eventually (eventually_ge_atTop 7), hs.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with i hi hri
    have hp : (1:ℝ) < m i := by exact_mod_cast (show 1 < m i by omega)
    have hs' := square_le_labels hi
    have hle : (r i : ℝ) ≤ labels (m i) := by
      have hr := (div_lt_iff₀ (zero_lt_one.trans hp)).mp hri
      nlinarith
    obtain ⟨hlo,hhi⟩ := ratio_bounds (m i) (r i) hle
    refine ⟨le_trans ?_ hlo, hhi⟩
    rw [div_pow]
    exact sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hs') _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
    (ha.mono fun _ h => h.1) (ha.mono fun _ h => h.2)

/-- Equation (4) for the power normalization. The only prime distribution
input is the stated logarithmic estimate on the actual odd primorial. -/
theorem power_rate
    (hpnt : Tendsto (fun n : ℕ => log (primorial n) / n -
      (log n + log (log n) - 1)) atTop (𝓝 0))
    (hm : Tendsto m l atTop) (hL : 0 < L)
    (hc : Tendsto (fun i => critical (m i) (r i)) l (𝓝 L)) :
    Tendsto (fun i => (1 / (m i : ℝ)) * log (labels (m i) ^ r i * mass (m i)))
      l (𝓝 (log (L * exp 1 / 2))) := by
  have hrem := (remainder_tendsto hpnt).comp hm
  have hs := order_small hm hL hc
  have ht := ((((hc.log hL.ne').add_const 1).sub_const (log 2)).add hrem).sub
    ((hs.sub ((tendsto_const_nhds (x := (2:ℝ))).div_atTop (cast_top hm))).mul_const (log 2))
  rw [log_div (by positivity) (by norm_num),log_mul hL.ne' (exp_pos _).ne',log_exp]
  simp only [add_zero,sub_zero,zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hm.eventually (eventually_ge_atTop 2), eventually_positive hm hL hc]
    with i hi hri
  rw [one_div,inv_mul_eq_div,log_identity hi hri]
  rfl

/-- The identical rate holds for the exact falling factorial. -/
theorem falling_rate
    (hpnt : Tendsto (fun n : ℕ => log (primorial n) / n -
      (log n + log (log n) - 1)) atTop (𝓝 0))
    (hm : Tendsto m l atTop) (hL : 0 < L)
    (hc : Tendsto (fun i => critical (m i) (r i)) l (𝓝 L)) :
    Tendsto (fun i => (1 / (m i : ℝ)) * log (falling (m i) (r i) * mass (m i)))
      l (𝓝 (log (L * exp 1 / 2))) := by
  have hr := factorial_ratio hm (order_small hm hL hc)
  have he := (hr.log one_ne_zero).div_atTop (cast_top hm)
  have ht := (power_rate hpnt hm hL hc).add he
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hr.eventually (lt_mem_nhds zero_lt_one)] with i hi
  have hp := labels_pos (m i)
  have ha : 0 < mass (m i) := ThreeBudget.a_pos oddPrime_ge _
  have hq : 0 < falling (m i) (r i) / labels (m i) ^ r i := hi
  have heq : falling (m i) (r i) * mass (m i) =
      (labels (m i) ^ r i * mass (m i)) *
      (falling (m i) (r i) / labels (m i) ^ r i) := by field_simp
  rw [heq,log_mul (by positivity) hq.ne']
  ring

end

end GrossCrossings.Directional.ThreeExceptionalRate
