import GrossCrossings.Directional.ThreePrefix
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exact brackets at the first crossing of the selector budget

The arithmetic mass is that of the first m odd primes. We use the
logarithmic remainder of the mass itself, without assuming in advance
that the moving pivot lies in a bounded range of critical ratios.
-/

namespace GrossCrossings.Directional.ThreePivot

open Real Filter Topology ThreePrefix

noncomputable section

def labels (m : ℕ) : ℝ := 2 ^ (m-1)

def critical (m r : ℕ) : ℝ := 2 ^ (r-1) / ((m : ℝ) * log m)

def pivot (m R : ℕ) : Prop :=
  IsLeast {r : ℕ | 0 < r ∧ (3/4 : ℝ)^m < labels m ^ r * mass m} R

def remainder (m : ℕ) : ℝ :=
  log (mass m) + 2 * log (labels m) + m * (log m + log (log m) - 1)

def shift (m : ℕ) : ℝ :=
  (log (3/4) + log m + log (log m) - 1 - remainder m) / (m - 1)

variable {m R : ℕ}

private theorem mass_pos (m : ℕ) : 0 < mass m := ThreeBudget.a_pos oddPrime_ge m

private theorem labels_one (hm : 2 ≤ m) : 1 < labels m :=
  one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega : m - 1 ≠ 0)

theorem pivot_exists (hm : 2 ≤ m) : ∃ R, pivot m R := by
  classical
  let P := fun r : ℕ => 0 < r ∧ (3/4 : ℝ)^m < labels m ^ r * mass m
  have he : ∃ r, P r := by
    have h := labels_one hm
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((3/4 : ℝ)^m / mass m) h
    exact ⟨n+1, by omega, (div_lt_iff₀ (mass_pos m)).mp
      (hn.trans (pow_lt_pow_right₀ h (Nat.lt_succ_self n)))⟩
  exact ⟨Nat.find he, Nat.find_spec he, fun _ hr => Nat.find_min' he hr⟩

private theorem first_small (hm : 1 ≤ m) : (2 : ℝ)^m * mass m ≤ (3/4 : ℝ)^m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h : 12 * mass 1 ≤ mass 0 := ThreeBudget.step (K := 1) oddPrime_ge 0 (by decide)
    have h0 : mass 0 = 4 := by simp [mass,ThreeBudget.a]
    rw [pow_one,pow_one]
    linarith
  | succ m _ ih =>
    have hs := ThreeBudget.step (K := m+1) oddPrime_ge m (Nat.lt_succ_self m)
    rw [pow_succ, pow_succ]
    have hs' : (2 : ℝ)^m * (12 * mass (m+1)) ≤ 2^m * mass m :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    linarith [show 0 ≤ (3/4 : ℝ)^m by positivity]

theorem pivot_two (hm : 2 ≤ m) (hr : pivot m R) : 2 ≤ R := by
  have h1 : 0 < R := hr.1.1
  by_contra! hn
  have he : R = 1 := by omega
  have hx : (3/4 : ℝ)^m < labels m ^ R * mass m := hr.1.2
  rw [he,pow_one] at hx
  exact hx.not_ge ((mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le m 1))
      (mass_pos m).le).trans (first_small (by omega)))

theorem pivot_window (hm : 2 ≤ m) (hr : pivot m R) :
    (3/4 : ℝ)^m / labels m < labels m ^ (R-1) * mass m ∧
    labels m ^ (R-1) * mass m ≤ (3/4 : ℝ)^m := by
  have h2 := pivot_two hm hr
  constructor
  · rw [div_lt_iff₀ (zero_lt_one.trans (labels_one hm)), mul_right_comm, ← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ R)]
    exact hr.1.2
  · by_contra! h
    have : R ≤ R-1 := hr.2 (show R-1 ∈ _ from ⟨by omega,h⟩)
    omega

private theorem cast_gt_one (hm : 2 ≤ m) : (1 : ℝ) < m := by
  exact_mod_cast (show 1 < m by omega)

private theorem critical_log (hm : 2 ≤ m) (hR : 2 ≤ R) :
    ((m : ℝ)-1) * log (critical m (R-1)) =
      ((R : ℝ)-2) * log (labels m) - (m-1) * (log m + log (log m)) := by
  have hm1 := cast_gt_one hm
  have hmp : 0 < (m : ℝ) := by linarith
  have hl := log_pos hm1
  rw [critical, log_div (by positivity) (by positivity), log_pow,
    log_mul hmp.ne' hl.ne', labels, log_pow,
    Nat.cast_sub (by omega : 1 ≤ R-1), Nat.cast_sub (by omega : 1 ≤ R),
    Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  ring

private theorem shift_eq (hm : 2 ≤ m) :
    ((m : ℝ)-1) * (log (3/4) - 1 + shift m) =
      m * log (3/4) - 2 * log (labels m) - log (mass m) -
        (m-1) * (log m + log (log m)) := by
  have hd := sub_pos.mpr (cast_gt_one hm)
  rw [shift, mul_add, mul_div_cancel₀ _ hd.ne', remainder]
  ring

/-- The logarithmic interval has width log 2, with the lower endpoint open. -/
theorem log_bounds (hm : 2 ≤ m) (hr : pivot m R) :
    log (3/4) - 1 + shift m < log (critical m (R-1)) ∧
    log (critical m (R-1)) ≤ log (3/4) - 1 + shift m + log 2 := by
  have hR := pivot_two hm hr
  have hd := sub_pos.mpr (cast_gt_one hm)
  have hM := zero_lt_one.trans (labels_one hm)
  have ha := mass_pos m
  obtain ⟨hlo,hhi⟩ := pivot_window hm hr
  have hl := log_lt_log (by positivity) hlo
  have hu := log_le_log (by positivity) hhi
  rw [log_div (by positivity) hM.ne', log_pow, log_mul (by positivity) ha.ne',
    log_pow, Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one] at hl
  rw [log_mul (by positivity) ha.ne', log_pow, log_pow,
    Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one] at hu
  have he : ((m : ℝ)-1) * log 2 = log (labels m) := by
    rw [labels, log_pow, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [← mul_lt_mul_iff_right₀ hd, ← mul_le_mul_iff_right₀ hd,
    critical_log hm hR, shift_eq hm, mul_add _ _ (log 2), shift_eq hm, he]
  constructor <;> linarith only [hl,hu]

theorem fourfold (m : ℕ) (hR : 2 ≤ R) :
    critical m (R+1) = 4 * critical m (R-1) := by
  have he : R+1-1 = R-1-1+2 := by omega
  rw [critical, critical, he, pow_add]
  ring

/-- Equation (8) with a common, explicit multiplicative correction. -/
theorem bounds (hm : 2 ≤ m) (hr : pivot m R) :
    3 / (4 * exp 1) * exp (shift m) < critical m (R-1) ∧
    critical m (R-1) ≤ 3 / (2 * exp 1) * exp (shift m) ∧
    3 / exp 1 * exp (shift m) < critical m (R+1) ∧
    critical m (R+1) ≤ 6 / exp 1 * exp (shift m) := by
  have hm1 := cast_gt_one hm
  have hl := log_pos hm1
  have hn : 0 < critical m (R-1) := by unfold critical; positivity
  obtain ⟨hlo,hhi⟩ := log_bounds hm hr
  have hab := exp_lt_exp.mpr hlo
  have hbc := exp_le_exp.mpr hhi
  rw [exp_log hn, exp_add, exp_sub, exp_log (by norm_num : (0 : ℝ) < 3/4)] at hab
  rw [exp_log hn, exp_add, exp_add, exp_sub, exp_log (by norm_num : (0 : ℝ) < 3/4),
    exp_log (by norm_num : (0 : ℝ) < 2)] at hbc
  rw [fourfold m (pivot_two hm hr)]
  simp only [div_eq_mul_inv, mul_inv_rev] at hab hbc ⊢
  norm_num at hab hbc ⊢
  constructor
  · linarith only [hab]
  refine ⟨?_,?_,?_⟩ <;> linarith only [hab,hbc]

/-- The bounded-offset range for the critical ratio is a conclusion, not
a premise of the following convergence argument. -/
theorem shift_tendsto
    (h : Tendsto (fun m : ℕ => remainder m / m) atTop (𝓝 0)) :
    Tendsto shift atTop (𝓝 0) := by
  have hcast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hc (c : ℝ) : Tendsto (fun m : ℕ => c / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcast
  have hll : Tendsto (fun m : ℕ => log (log (m : ℝ)) / m) atTop (𝓝 0) := by
    have hh := ((hl.comp Real.tendsto_log_atTop).mul hl).comp hcast
    rw [zero_mul] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hp := log_pos (cast_gt_one hm)
    change log (log (m : ℝ)) / log m * (log m / m) = _
    rw [← mul_div_assoc, div_mul_cancel₀ _ hp.ne']
  have hnum := ((((hc (log (3/4))).add (hl.comp hcast)).add hll).sub (hc 1)).sub h
  have hden := (tendsto_const_nhds (x := (1:ℝ))).sub (hc 1)
  have ht := hnum.div hden (by norm_num : (1:ℝ)-0 ≠ 0)
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hp : (0:ℝ) < m := zero_lt_one.trans (cast_gt_one hm)
  have hp1 := sub_pos.mpr (cast_gt_one hm)
  rw [Pi.div_apply, shift]
  field_simp

theorem factor_tendsto
    (h : Tendsto (fun m : ℕ => remainder m / m) atTop (𝓝 0)) :
    Tendsto (fun m => exp (shift m)) atTop (𝓝 1) := by
  simpa only [exp_zero] using (shift_tendsto h).rexp

/-- Separation holds simultaneously for all first crossings at each
sufficiently large m. -/
theorem separated
    (h : Tendsto (fun m : ℕ => remainder m / m) atTop (𝓝 0)) :
    ∀ᶠ m : ℕ in atTop, ∀ R, pivot m R →
      critical m (R-1) < 2 / exp 1 ∧ 2 / exp 1 < critical m (R+1) := by
  have ht := factor_tendsto h
  filter_upwards [eventually_ge_atTop 2, ht.eventually
    (Ioo_mem_nhds (by norm_num : (2 : ℝ)/3 < 1) (by norm_num : (1 : ℝ) < 4/3))]
      with m hm hu
  intro R hr
  obtain ⟨_,h₁,h₂,_⟩ := bounds hm hr
  have hl : 2 / 3 < exp (shift m) := hu.1
  have hh : exp (shift m) < 4 / 3 := hu.2
  constructor
  · refine h₁.trans_lt ?_
    field_simp
    linarith
  · refine lt_trans ?_ h₂
    field_simp
    linarith

/-- Product of the first m odd primes, viewed in the reals. -/
def primorial (m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (oddPrime i : ℝ)

private theorem primorial_pos (m : ℕ) : 0 < primorial m :=
  Finset.prod_pos fun i _ => Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (oddPrime_ge i))

/-- A uniform additive error for the logarithm of the arithmetic budget. -/
theorem correction_bounds (hm : 2 ≤ m) :
    log (2/3) ≤ log (mass m) + 2 * log (labels m) + log (primorial m) ∧
    log (mass m) + 2 * log (labels m) + log (primorial m) ≤ 0 := by
  have hmono : StrictMono oddPrime := fun _ _ hij =>
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.succ_lt_succ hij)
  have hc : mass m * (labels m ^ 2 * primorial m) ∈ Set.Icc (2/3 : ℝ) 1 :=
    ThreeBudget.scaled_bounds (oddPrime_ge 0) hmono (by omega)
  have hM := zero_lt_one.trans (labels_one hm)
  have ha := mass_pos m
  have hp := primorial_pos m
  have hlog := log_le_log (by norm_num) hc.1
  have hlog' := log_le_log (by positivity) hc.2
  rw [log_mul ha.ne' (by positivity),log_mul (by positivity) hp.ne',
    log_pow, Nat.cast_ofNat] at hlog hlog'
  rw [log_one] at hlog'
  constructor <;> linarith

/-- The sole asymptotic input is the logarithmic estimate for the product
of the first m odd primes. -/
theorem remainder_tendsto
    (hpnt : Tendsto (fun m : ℕ => log (primorial m) / m -
      (log m + log (log m) - 1)) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => remainder m / m) atTop (𝓝 0) := by
  have h0 : Tendsto (fun m : ℕ => log (2/3) / (m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 := h0.sub hpnt
  rw [sub_zero] at h1
  have h2 := hpnt.neg
  rw [neg_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have h := div_le_div_of_nonneg_right (correction_bounds hm).1 (Nat.cast_nonneg (α := ℝ) m)
    have hmp := zero_lt_one.trans (cast_gt_one hm)
    simp only [remainder,add_div,mul_div_cancel_left₀ _ hmp.ne'] at h ⊢
    linarith
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have h := div_le_div_of_nonneg_right (correction_bounds hm).2 (Nat.cast_nonneg (α := ℝ) m)
    have hmp := zero_lt_one.trans (cast_gt_one hm)
    simp only [remainder,add_div,mul_div_cancel_left₀ _ hmp.ne',zero_div] at h ⊢
    linarith

/-- The four endpoints converge with the same relative correction. In
particular the preceding and following orders straddle the transition. -/
theorem prime_window
    (hpnt : Tendsto (fun m : ℕ => log (primorial m) / m -
      (log m + log (log m) - 1)) atTop (𝓝 0)) :
    Tendsto (fun m => exp (shift m)) atTop (𝓝 1) ∧
    ∀ᶠ m : ℕ in atTop, (∃ R, pivot m R) ∧ ∀ R, pivot m R →
      (3 / (4 * exp 1) * exp (shift m) < critical m (R-1) ∧
       critical m (R-1) ≤ 3 / (2 * exp 1) * exp (shift m) ∧
       3 / exp 1 * exp (shift m) < critical m (R+1) ∧
       critical m (R+1) ≤ 6 / exp 1 * exp (shift m)) ∧
      (critical m (R-1) < 2 / exp 1 ∧ 2 / exp 1 < critical m (R+1)) := by
  have h := remainder_tendsto hpnt
  refine ⟨factor_tendsto h, ?_⟩
  filter_upwards [eventually_ge_atTop 2, separated h] with m hm hs
  exact ⟨pivot_exists hm, fun R hr => ⟨bounds hm hr,hs R hr⟩⟩

end

end GrossCrossings.Directional.ThreePivot
