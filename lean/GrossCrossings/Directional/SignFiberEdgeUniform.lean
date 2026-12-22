import GrossCrossings.Directional.SignFiberEdgeLimit

/-!
# A uniform exponential approximation on the interval (2, 3]

The upper endpoint forces a discrepancy of p = (2 / 3)^(r - 3).
Absolute errors in the cumulative masses cost at most 24 ε / S, where
S is the untruncated geometric mass above two. No monotonicity assumption
is needed for the inequalities. The probability interpretation uses a
cumulative count B for the biased experiment.
-/

namespace GrossCrossings.Directional.SignFiberEdgeUniform

open Real Set SignFiberClipped SignFiberEdgeRatio SignFiberBeyond

noncomputable section

/-- Three approximations to cumulative masses with a common center m.
The exact comparison law is the truncated survival ratio (q-p)/(1-p). -/
theorem ratio_estimate {B₂ Ba B₃ m S p q ε : ℝ}
    (hs : 0 < S) (hp : 0 ≤ p) (hp' : p ≤ 2 / 3) (hpq : p ≤ q) (hq : q ≤ 1)
    (he : 0 ≤ ε) (hsmall : 12 * ε ≤ S)
    (h₂ : |B₂ - (m - S)| ≤ ε) (ha : |Ba - (m - q * S)| ≤ ε)
    (h₃ : |B₃ - (m - p * S)| ≤ ε) :
    0 < B₃ - B₂ ∧
    |(B₃ - Ba) / (B₃ - B₂) - (q - p) / (1 - p)| ≤ 24 * ε / S ∧
    |(B₃ - Ba) / (B₃ - B₂) - q| ≤ p + 24 * ε / S := by
  have hp1 : 0 < 1 - p := by linarith
  let v := (q - p) / (1 - p)
  have hv : 0 ≤ v := div_nonneg (by linarith) hp1.le
  have hv' : v ≤ 1 := (div_le_one hp1).mpr (by linarith)
  have hve : v * (1 - p) = q - p := div_mul_cancel₀ _ hp1.ne'
  rw [abs_le] at h₂ ha h₃
  have hd : S / 6 ≤ B₃ - B₂ := by
    linarith [mul_le_mul_of_nonneg_right hp' hs.le]
  have hd' : 0 < B₃ - B₂ := by linarith
  have hn : |B₃ - Ba - v * (B₃ - B₂)| ≤ 4 * ε := by
    have hd0 : -2 * ε ≤ B₃ - B₂ - (1 - p) * S := by linarith
    have hd1 : B₃ - B₂ - (1 - p) * S ≤ 2 * ε := by linarith
    have h₁ := mul_le_mul_of_nonneg_left hd0 hv
    have h₄ := mul_le_mul_of_nonneg_left hd1 hv
    have h₅ := mul_le_mul_of_nonneg_right hv' he
    have h₆ := congrArg (fun x : ℝ => x * S) hve
    rw [abs_le]
    constructor <;> linarith
  have hratio : |(B₃ - Ba) / (B₃ - B₂) - v| ≤ 24 * ε / S := by
    rw [div_sub' hd'.ne', mul_comm (B₃ - B₂) v, abs_div, abs_of_pos hd']
    apply le_trans (div_le_div_of_nonneg_right hn hd'.le)
    rw [div_le_div_iff₀ hd' hs]
    linarith [mul_le_mul_of_nonneg_left hd he]
  have hvq : |v - q| ≤ p := by
    rw [abs_le]
    have h₁ := mul_nonneg hv hp
    have h₄ := mul_le_mul_of_nonneg_right hv' hp
    constructor <;> linarith
  refine ⟨hd', hratio, ?_⟩
  exact (abs_sub_le _ v _).trans ((add_le_add hratio hvq).trans_eq (add_comm _ _))

/-- The omitted fraction above length three for the geometric model. -/
def loss (r : ℕ) : ℝ := (2 / 3 : ℝ) ^ (r - 3)

/-- Last possible value of the transformed coordinate. -/
def endpoint (r : ℕ) : ℝ := ((r : ℝ) - 3) * log (3 / 2)

/-- Survival for (r - 3) log(z/2) conditional on 2 < z ≤ 3.
The value is set to zero above the upper cutoff. -/
def survival (r : ℕ) (B : ℝ → ℝ) (t : ℝ) : ℝ :=
  if cut r t ≤ 3 then (B 3 - B (cut r t)) / (B 3 - B 2) else 0

/-- Error measured against the mean-one exponential survival function. -/
def discrepancy (r : ℕ) (B : ℝ → ℝ) : ℝ :=
  sSup ((fun t => |survival r B t - exp (-t)|) '' Ici 0)

variable {r : ℕ} {B : ℝ → ℝ} {Q ε t : ℝ}

private theorem r_pos (hr : 3 < r) : 0 < (r : ℝ) - 3 := sub_pos.mpr (by exact_mod_cast hr)

theorem endpoint_nonneg (hr : 3 < r) : 0 ≤ endpoint r :=
  mul_nonneg (r_pos hr).le (Real.log_nonneg (by norm_num))

theorem endpoint_cut (hr : 3 < r) : cut r (endpoint r) = 3 := by
  unfold cut endpoint
  rw [mul_div_cancel_left₀ _ (r_pos hr).ne', exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
  norm_num

theorem endpoint_exp (hr : 3 < r) : exp (-endpoint r) = loss r := by
  unfold endpoint loss
  rw [exp_neg, show (r : ℝ) - 3 = ↑(r - 3) by rw [Nat.cast_sub hr.le]; norm_num,
    exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 3 / 2), ← inv_pow]
  norm_num

theorem endpoint_error (hr : 3 < r) (B : ℝ → ℝ) :
    |survival r B (endpoint r) - exp (-endpoint r)| = loss r := by
  rw [survival, endpoint_cut hr, endpoint_exp hr, if_pos le_rfl, sub_self,
    zero_div, zero_sub, abs_neg, abs_of_nonneg]
  unfold loss
  positivity

private theorem cut_le (hr : 3 < r) : cut r t ≤ 3 ↔ loss r ≤ exp (-t) := by
  rw [← endpoint_exp hr, Real.exp_le_exp, neg_le_neg_iff]
  calc
    cut r t ≤ 3 ↔ cut r t ≤ cut r (endpoint r) := by rw [endpoint_cut hr]
    _ ↔ t ≤ endpoint r := by
      unfold cut
      rw [mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp,
        div_le_div_iff_of_pos_right (r_pos hr)]

/-- The finite-order input is an absolute error for the cumulative
masses on [2,3]. It does not require a relative error for short intervals. -/
def Approx (r : ℕ) (B : ℝ → ℝ) (Q ε : ℝ) : Prop :=
  ∀ a ∈ Icc (2 : ℝ) 3, |B a - Q * K r a| ≤ ε

theorem in_range (hr : 3 < r) (hq : 0 < Q) (he : 0 ≤ ε)
    (hsmall : 12 * ε ≤ scale r Q) (hB : Approx r B Q ε)
    (ht : 0 ≤ t) (hc : cut r t ≤ 3) :
    0 < B 3 - B 2 ∧
    |survival r B t - (exp (-t) - loss r) / (1 - loss r)| ≤ 24 * ε / scale r Q ∧
    |survival r B t - exp (-t)| ≤ loss r + 24 * ε / scale r Q := by
  let m := Q * ((r : ℝ) / (r - 3 : ℝ))
  have h₂ : m - scale r Q = Q * K r 2 := by unfold m scale; ring
  have h₃ : m - loss r * scale r Q = Q * K r 3 := by
    have h := K_tail_scale hr (by norm_num : (2 : ℝ) ≤ 3)
    change (r : ℝ) / (r - 3 : ℝ) - K r 3 = loss r * _ at h
    unfold m scale
    linear_combination Q * h
  have ha : m - exp (-t) * scale r Q = Q * K r (cut r t) := by
    have h := K_tail_exp hr ht
    unfold m scale cut
    linear_combination Q * h
  have hc' : 2 ≤ cut r t := by
    have h := Real.one_le_exp_iff.mpr (div_nonneg ht (r_pos hr).le)
    unfold cut
    linarith
  rw [survival, if_pos hc]
  refine ratio_estimate (m := m) (scale_pos hr hq)
    (by unfold loss; positivity) (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
    ((cut_le hr).mp hc) (Real.exp_le_one_iff.mpr (by linarith)) he hsmall ?_ ?_ ?_
  · rw [h₂]
    exact hB 2 (by norm_num)
  · rw [ha]
    exact hB _ ⟨hc', hc⟩
  · rw [h₃]
    exact hB 3 (by norm_num)

theorem denominator_pos (hr : 3 < r) (hq : 0 < Q) (he : 0 ≤ ε)
    (hsmall : 12 * ε ≤ scale r Q) (hB : Approx r B Q ε) :
    0 < B 3 - B 2 :=
  (in_range hr hq he hsmall hB (endpoint_nonneg hr) (endpoint_cut hr).le).1

/-- Uniform error, including cutoffs above three. -/
theorem survival_error (hr : 3 < r) (hq : 0 < Q) (he : 0 ≤ ε)
    (hsmall : 12 * ε ≤ scale r Q) (hB : Approx r B Q ε) (ht : 0 ≤ t) :
    |survival r B t - exp (-t)| ≤ loss r + 24 * ε / scale r Q := by
  by_cases hc : cut r t ≤ 3
  · exact (in_range hr hq he hsmall hB ht hc).2.2
  · rw [survival, if_neg hc, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact (le_of_not_ge (mt (cut_le hr).mpr hc)).trans
      (le_add_of_nonneg_right (div_nonneg (by positivity) (scale_pos hr hq).le))

/-- Sharp leading term for the supremum of the survival error.
With zero input error the upper and lower bounds coincide. -/
theorem discrepancy_bounds (hr : 3 < r) (hq : 0 < Q) (he : 0 ≤ ε)
    (hsmall : 12 * ε ≤ scale r Q) (hB : Approx r B Q ε) :
    loss r ≤ discrepancy r B ∧ discrepancy r B ≤ loss r + 24 * ε / scale r Q := by
  let U := (fun t => |survival r B t - exp (-t)|) '' Ici 0
  have hmem : loss r ∈ U := ⟨endpoint r, endpoint_nonneg hr, endpoint_error hr B⟩
  have hu : ∀ b ∈ U, b ≤ loss r + 24 * ε / scale r Q := by
    rintro _ ⟨t, ht, rfl⟩
    exact survival_error hr hq he hsmall hB ht
  exact ⟨le_csSup (show BddAbove U from ⟨_, hu⟩) hmem, csSup_le ⟨_, hmem⟩ hu⟩

end
end GrossCrossings.Directional.SignFiberEdgeUniform
