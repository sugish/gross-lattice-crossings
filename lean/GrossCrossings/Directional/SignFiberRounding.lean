import GrossCrossings.Directional.SignFiberCrossing
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Real crossing of the logarithmic fiber score and integer shifts

Here U is the positive model **excess**, called D in SignFiberCrossing.
The score interpolated in §3 of poisson-fiber-score.md is log U.
The adjacent-point construction is exact even at a zero at an integer.
The asymptotic part takes local slope limits and the relative
approximation to the actual excess as inputs.
-/

namespace GrossCrossings.Directional.SignFiberRounding

open Real Filter Topology SignFiberCrossing

/-- The signed offset j from sample size m. Negative indices truncate
to zero. For each fixed j, truncation is absent once m is large enough. -/
def shift (m : ℕ) (j : ℤ) : ℕ := ((m : ℤ) + j).toNat

noncomputable def step (U : ℕ → ℝ) (m : ℕ) (j : ℤ) : ℝ :=
  log (U (shift m (j+1))) - log (U (shift m j))

noncomputable def center (U : ℕ → ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) - log (U m) / step U m (-1)

/-- One affine piece on [i,i+1]. -/
noncomputable def line (U : ℕ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  ((i : ℝ) + 1 - x) * log (U i) + (x - i) * log (U (i+1))

/-- Each integer endpoint belongs to the piece to its left. At 1 the
score is strictly positive, so the domain (1,∞) contains every zero. -/
def IsZero (U : ℕ → ℝ) (x : ℝ) : Prop :=
  ∃ i : ℕ, 0 < i ∧ (i : ℝ) < x ∧ x ≤ (i : ℝ) + 1 ∧ line U i x = 0

section Finite

variable {U : ℕ → ℝ} {m : ℕ} {x : ℝ}

@[simp] theorem shift_zero (m : ℕ) : shift m 0 = m := by simp [shift]

theorem shift_cast (m : ℕ) (j : ℤ) (hj : 0 ≤ (m : ℤ) + j) :
    (shift m j : ℝ) = (m : ℝ) + j := by
  exact_mod_cast Int.toNat_of_nonneg hj

theorem step_last (U : ℕ → ℝ) (m : ℕ) :
    step U m (-1) = log (U m) - log (U (m-1)) := by
  have h : shift m (-1) = m-1 := by unfold shift; omega
  simp [step, h]

theorem previous_log_pos (hc : IsCrossing U m) : 0 < log (U (m-1)) := by
  have := hc.two_le
  exact log_pos (hc.before (m-1) (by omega) (by omega))

theorem crossing_log_nonpos (hc : IsCrossing U m) : log (U m) ≤ 0 :=
  log_nonpos (le_trans (by norm_num) hc.lower.le) hc.upper

theorem last_neg (hc : IsCrossing U m) : step U m (-1) < 0 := by
  rw [step_last]
  exact sub_neg.mpr ((crossing_log_nonpos hc).trans_lt (previous_log_pos hc))

theorem phase_mem (hc : IsCrossing U m) :
    0 ≤ (m : ℝ) - center U m ∧ (m : ℝ) - center U m < 1 := by
  rw [center, sub_sub_cancel]
  refine ⟨div_nonneg_of_nonpos (crossing_log_nonpos hc) (last_neg hc).le, ?_⟩
  rw [div_lt_iff_of_neg (last_neg hc), one_mul, step_last]
  exact sub_lt_self _ (previous_log_pos hc)

theorem crossing_log (hc : IsCrossing U m) :
    log (U m) = step U m (-1) * ((m : ℝ) - center U m) := by
  rw [center, sub_sub_cancel, mul_div_cancel₀ _ (last_neg hc).ne]

theorem center_mem (hc : IsCrossing U m) :
    (m : ℝ) - 1 < center U m ∧ center U m ≤ m := by
  obtain ⟨h₁, h₂⟩ := phase_mem hc
  constructor <;> linarith

theorem ceil_center (hc : IsCrossing U m) : ⌈center U m⌉ = (m : ℤ) := by
  rw [Int.ceil_eq_iff, Int.cast_natCast]
  exact center_mem hc

theorem natCeil_center (hc : IsCrossing U m) : ⌈center U m⌉₊ = m := by
  have := hc.two_le
  rw [Nat.ceil_eq_iff (by omega : m ≠ 0), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  exact center_mem hc

theorem center_eq_iff (hc : IsCrossing U m) : center U m = (m : ℝ) ↔ U m = 1 := by
  constructor
  · intro h
    have hlog := crossing_log hc
    rw [h, sub_self, mul_zero] at hlog
    have hp : 0 < U m := (by norm_num : (0:ℝ) < 1/2).trans hc.lower
    exact (exp_log hp).symm.trans (by rw [hlog, exp_zero])
  · intro h
    simp [center, h]

theorem line_last (hc : IsCrossing U m) (x : ℝ) :
    line U (m-1) x = (x - center U m) * step U m (-1) := by
  have hm := hc.two_le
  have h := crossing_log hc
  rw [step_last] at h
  rw [line, Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.cast_sub (by omega : 1 ≤ m),
    Nat.cast_one, step_last]
  linarith

theorem center_zero (hc : IsCrossing U m) : IsZero U (center U m) := by
  have hm := hc.two_le
  refine ⟨m-1, by omega, ?_, ?_, ?_⟩
  · rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    exact (center_mem hc).1
  · rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, sub_add_cancel]
    exact (center_mem hc).2
  · rw [line_last hc, sub_self, zero_mul]

/-- Positivity beyond the crossing is needed only to exclude other
logarithmic zeros there. -/
theorem zero_iff (hc : IsCrossing U m) (hp : ∀ i : ℕ, m < i → 0 < U i) :
    IsZero U x ↔ x = center U m := by
  refine ⟨?_, fun h => h.symm ▸ center_zero hc⟩
  rintro ⟨i, hi, hl, hu, hz⟩
  rcases lt_trichotomy (i+1) m with h | h | h
  · have h₁ := log_pos (hc.before i hi (by omega))
    have h₂ := log_pos (hc.before (i+1) (by omega) h)
    have hpos : 0 < line U i x :=
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) h₁.le)
        (mul_pos (sub_pos.mpr hl) h₂)
    exact (hpos.ne hz.symm).elim
  · rw [show i = m - 1 by omega, line_last hc] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (last_neg hc).ne)
  · have h₁ : log (U i) ≤ 0 := by
      rcases eq_or_lt_of_le (show m ≤ i by omega) with hmi | hmi
      · rw [← hmi]
        exact crossing_log_nonpos hc
      · exact (log_neg (hp _ hmi) (hc.after _ hmi)).le
    have h₂ := log_neg (hp _ h) (hc.after _ h)
    have hneg : line U i x < 0 :=
      add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) h₁)
        (mul_neg_of_pos_of_neg (sub_pos.mpr hl) h₂)
    exact (hneg.ne hz).elim

theorem model_center {p : ℕ → ℕ} {r : ℕ}
    (hp : StrictMono p) (hp0 : p 0 ≤ 3) (hr : 5 ≤ r) :
    ∃ m : ℕ, IsCrossing (D p (2^(r-1)) r) m ∧
      ⌈center (D p (2^(r-1)) r) m⌉ = (m : ℤ) ∧
      ∀ x : ℝ, IsZero (D p (2^(r-1)) r) x ↔ x = center (D p (2^(r-1)) r) m := by
  obtain ⟨m, hm, _⟩ := (both hp hp0 hr).2
  refine ⟨m, hm, ceil_center hm, fun x => zero_iff hm (fun i _ => ?_)⟩
  have hc : 0 < C r := (by norm_num : (0:ℝ) < 1/2).trans (half_lt_C (by omega))
  have hw : 1 < (2:ℝ)^(r-1) := one_lt_pow₀ (by norm_num) (by omega)
  rw [D_eq]
  exact mul_pos (by positivity) (SignFiberCenter.score_pos p hw i)

end Finite

section Asymptotic

variable {U : ℕ → ℕ → ℝ} {m : ℕ → ℕ} {θ τ : ℝ} {E : ℕ → ℝ}

/-- Differences at fixed signed offsets follow from single-step limits.
Only finitely many steps enter for each particular offset. -/
theorem shift_difference
    (hs : ∀ j : ℤ, Tendsto (fun n => step (U n) (m n) j) atTop (𝓝 (-θ))) (j : ℤ) :
    Tendsto (fun n => log (U n (shift (m n) j)) - log (U n (m n)))
      atTop (𝓝 (-θ * (j : ℝ))) := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show -θ * (((i:ℤ)+1 : ℤ) : ℝ) = -θ + -θ * ((i:ℤ) : ℝ) by push_cast; ring]
    refine ((hs i).add ih).congr' ?_
    filter_upwards [] with n
    unfold step
    ring
  | pred i ih =>
    simp only [Int.cast_neg] at ih
    rw [show -θ * ((-(i:ℤ)-1 : ℤ) : ℝ) = -θ * ((-(i:ℤ)) : ℝ) - -θ by push_cast; ring]
    refine (ih.sub (hs (-(i:ℤ)-1))).congr' ?_
    filter_upwards [] with n
    unfold step
    rw [sub_add_cancel]
    ring

private theorem vanishing_mul {f g : ℕ → ℝ} {B : ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (hg : ∀ᶠ n in atTop, |g n| ≤ B) :
    Tendsto (fun n => f n * g n) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, Real.norm_eq_abs]
  have hB := hf.abs.mul_const B
  rw [abs_zero, zero_mul] at hB
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hB
  filter_upwards [hg] with n hn
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)

/-- The approximation to the log score does not require convergence
of the rounding phase. -/
theorem log_error (hc : ∀ᶠ n in atTop, IsCrossing (U n) (m n))
    (hs : ∀ j : ℤ, Tendsto (fun n => step (U n) (m n) j) atTop (𝓝 (-θ))) (j : ℤ) :
    Tendsto (fun n => log (U n (shift (m n) j)) -
      (-θ * ((j : ℝ) + ((m n : ℝ) - center (U n) (m n))))) atTop (𝓝 0) := by
  have h₁ := (shift_difference hs j).sub_const (-θ * (j : ℝ))
  rw [sub_self] at h₁
  have h₂ := (hs (-1)).sub_const (-θ)
  rw [sub_self] at h₂
  have hb : ∀ᶠ n in atTop, |(m n : ℝ) - center (U n) (m n)| ≤ 1 := by
    filter_upwards [hc] with n hn
    rw [abs_of_nonneg (phase_mem hn).1]
    exact (phase_mem hn).2.le
  have h := h₁.add (vanishing_mul h₂ hb)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hc] with n hn
  linarith [crossing_log hn]

theorem rounded_log (hc : ∀ᶠ n in atTop, IsCrossing (U n) (m n))
    (hs : ∀ j : ℤ, Tendsto (fun n => step (U n) (m n) j) atTop (𝓝 (-θ)))
    (ht : Tendsto (fun n => (m n : ℝ) - center (U n) (m n)) atTop (𝓝 τ)) (j : ℤ) :
    Tendsto (fun n => log (U n (shift (m n) j))) atTop (𝓝 (-θ * ((j : ℝ) + τ))) := by
  have h := (log_error hc hs j).add ((ht.const_add (j : ℝ)).const_mul (-θ))
  simpa only [zero_add, sub_add_cancel] using h

/-- Any limiting rounding phase is in the closed unit interval. The
endpoint 1 is allowed, since this is a limit. -/
theorem phase_limit_mem (hc : ∀ᶠ n in atTop, IsCrossing (U n) (m n))
    (ht : Tendsto (fun n => (m n : ℝ) - center (U n) (m n)) atTop (𝓝 τ)) :
    0 ≤ τ ∧ τ ≤ 1 :=
  ⟨ge_of_tendsto ht (hc.mono fun _ h => (phase_mem h).1),
    le_of_tendsto ht (hc.mono fun _ h => (phase_mem h).2.le)⟩


/-- The model excess itself. A positive value at the observed offset
suffices to invert its logarithm. -/
theorem model_limit (hc : ∀ᶠ n in atTop, IsCrossing (U n) (m n))
    (hs : ∀ j : ℤ, Tendsto (fun n => step (U n) (m n) j) atTop (𝓝 (-θ)))
    (ht : Tendsto (fun n => (m n : ℝ) - center (U n) (m n)) atTop (𝓝 τ))
    (j : ℤ) (hp : ∀ᶠ n in atTop, 0 < U n (shift (m n) j)) :
    Tendsto (fun n => U n (shift (m n) j)) atTop (𝓝 (exp (-θ * ((j : ℝ) + τ)))) := by
  refine ((Real.continuous_exp.tendsto _).comp (rounded_log hc hs ht j)).congr' ?_
  filter_upwards [hp] with n hn
  exact exp_log hn

/-- Approximation for the actual excess E with no convergence hypothesis
on the rounding phase. The relative model estimate is an input. -/
theorem excess_error (hc : ∀ᶠ n in atTop, IsCrossing (U n) (m n))
    (hs : ∀ j : ℤ, Tendsto (fun n => step (U n) (m n) j) atTop (𝓝 (-θ)))
    (j : ℤ) (hp : ∀ᶠ n in atTop, 0 < U n (shift (m n) j))
    (he : Tendsto (fun n => E n / U n (shift (m n) j)) atTop (𝓝 1)) :
    Tendsto (fun n => E n -
      exp (-θ * ((j : ℝ) + ((m n : ℝ) - center (U n) (m n))))) atTop (𝓝 0) := by
  let A (n : ℕ) := -θ * ((j : ℝ) + ((m n : ℝ) - center (U n) (m n)))
  have hA : ∀ᶠ n in atTop, |exp (A n)| ≤ exp (|θ| * (|(j : ℝ)| + 1)) := by
    filter_upwards [hc] with n hn
    rw [abs_of_pos (exp_pos _), exp_le_exp]
    refine (le_abs_self (A n)).trans ?_
    unfold A
    rw [abs_mul, abs_neg]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_of_nonneg (phase_mem hn).1]
    exact (phase_mem hn).2.le
  have h₀ := (he.mul ((Real.continuous_exp.tendsto _).comp
    (log_error hc hs j))).sub_const 1
  rw [exp_zero, one_mul, sub_self] at h₀
  refine (vanishing_mul h₀ hA).congr' ?_
  filter_upwards [hp] with n hn
  change (E n / U n (shift (m n) j) *
    exp (log (U n (shift (m n) j)) - A n) - 1) * exp (A n) = E n - exp (A n)
  rw [exp_sub, exp_log hn, sub_mul, mul_assoc, div_mul_cancel₀ _ (exp_pos _).ne',
    div_mul_cancel₀ _ hn.ne', one_mul]

theorem excess_limit (hc : ∀ᶠ n in atTop, IsCrossing (U n) (m n))
    (hs : ∀ j : ℤ, Tendsto (fun n => step (U n) (m n) j) atTop (𝓝 (-θ)))
    (ht : Tendsto (fun n => (m n : ℝ) - center (U n) (m n)) atTop (𝓝 τ))
    (j : ℤ) (hp : ∀ᶠ n in atTop, 0 < U n (shift (m n) j))
    (he : Tendsto (fun n => E n / U n (shift (m n) j)) atTop (𝓝 1)) :
    Tendsto E atTop (𝓝 (exp (-θ * ((j : ℝ) + τ)))) := by
  have h := he.mul (model_limit hc hs ht j hp)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hp] with n hn
  exact div_mul_cancel₀ _ hn.ne'

end Asymptotic

section Product

variable {p m r : ℕ → ℕ} {d : ℝ}

theorem D_pos (p : ℕ → ℕ) {r : ℕ} (hr : 4 ≤ r) (i : ℕ) :
    0 < D p ((2:ℝ)^(r-1)) r i := by
  have hc : 0 < C r := (by norm_num : (0:ℝ) < 1/2).trans (half_lt_C hr)
  have hw : 1 < (2:ℝ)^(r-1) := one_lt_pow₀ (by norm_num) (by omega)
  rw [D_eq]
  exact mul_pos (by positivity) (SignFiberCenter.score_pos p hw i)

/-- Growth of the crossing indices follows from the score itself. -/
theorem index_tendsto (hp : StrictMono p) (hr : Tendsto r atTop atTop)
    (hc : ∀ᶠ n in atTop, IsCrossing (D p (2^(r n-1)) (r n)) (m n)) :
    Tendsto m atTop atTop := by
  have hr' : Tendsto (fun n => r n - 1) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [hr.eventually (eventually_ge_atTop (b+1))] with n hn
    exact Nat.le_sub_one_of_lt hn
  have hw : Tendsto (fun n => (2:ℝ)^(r n-1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hr'
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hc, hw.eventually (eventually_gt_atTop ((p b : ℝ) + 2))] with n hn hs
  have hm := hn.two_le
  have ha := hn.upper
  have hb := hn.before (m n - 1) (by omega) (by omega)
  rw [D_eq] at ha hb
  have hw' : 1 < (2:ℝ)^(r n-1) := by
    linarith [Nat.cast_nonneg (α := ℝ) (p b)]
  have h := hb.trans_le (previous_bound hw' (by omega) ha)
  rw [lt_div_iff₀ (by positivity)] at h
  by_contra! hlt
  have hle : (p (m n - 1) : ℝ) ≤ p b := by
    exact_mod_cast hp.monotone (show m n - 1 ≤ b by omega)
  linarith

/-- At valid signed offsets the logarithmic step is exactly the
logarithm of the next factor. -/
theorem step_D (p : ℕ → ℕ) {r : ℕ} (hr : 4 ≤ r)
    (m : ℕ) (j : ℤ) (hj : 0 ≤ (m:ℤ) + j) :
    step (D p (2^(r-1)) r) m j = log (SignFiberCenter.factor p (2^(r-1)) (shift m j)) := by
  have hs : shift m (j+1) = shift m j + 1 := by unfold shift; omega
  have hmul (i : ℕ) : D p (2^(r-1)) r (i+1) =
      D p (2^(r-1)) r i * SignFiberCenter.factor p (2^(r-1)) i := by
    rw [D_eq, D_eq, SignFiberCenter.score_succ, ← mul_assoc]
  have hw : 1 < (2:ℝ)^(r-1) := one_lt_pow₀ (by norm_num) (by omega)
  rw [step, hs, hmul, log_mul (D_pos p hr _).ne' (SignFiberCenter.factor_pos p hw _).ne',
    add_sub_cancel_left]

/-- Converts the ordinary local ratio w/p to the log step. In particular
the extra +1 in the denominator has not been discarded formally. -/
theorem slope (hr : Tendsto r atTop atTop) (hm : Tendsto m atTop atTop)
    (hd : 0 ≤ d) (j : ℤ) (hp : Tendsto (fun n => (p (shift (m n) j) : ℝ)) atTop atTop)
    (hw : Tendsto (fun n => (2:ℝ)^(r n-1)/(p (shift (m n) j) : ℝ)) atTop (𝓝 d)) :
    Tendsto (fun n => step (D p (2^(r n-1)) (r n)) (m n) j) atTop
      (𝓝 (-(log 2 - log (1+d)))) := by
  have hi := (tendsto_inv_atTop_zero.comp hp).const_add 1
  rw [add_zero] at hi
  have h := ((hw.const_add 1).div (hi.const_mul 2) (by norm_num)).log (by positivity)
  rw [mul_one, log_div (by positivity) (by norm_num), ← neg_sub] at h
  refine h.congr' ?_
  filter_upwards [hr.eventually (eventually_ge_atTop 4),
    hm.eventually (eventually_ge_atTop (-j).toNat), hp.eventually (eventually_gt_atTop 0)]
    with n hrn hmn hpn
  rw [step_D p hrn _ _ (by omega)]
  apply congrArg Real.log
  change (1 + (2:ℝ)^(r n-1)/(p (shift (m n) j) : ℝ)) /
      (2 * (1 + (p (shift (m n) j) : ℝ)⁻¹)) = _
  unfold SignFiberCenter.factor
  field_simp

end Product

end GrossCrossings.Directional.SignFiberRounding
