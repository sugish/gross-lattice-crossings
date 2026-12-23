import GrossCrossings.Directional.ThreePivot
import GrossCrossings.Directional.ThreeLowOrders
import GrossCrossings.Directional.ThreePivotSquare

/-!
# Locating the pivots and applying their moment bounds

The logarithmic prime-product estimate in ThreePivot is the number-theory
input. It implies a common logarithmic upper bound for every pivot, so the
small-score error and the eligibility test 2 R ≤ M require no new growth
assumption. The endpoint moments of the independent experiment remain inputs.
-/

namespace GrossCrossings.Directional.ThreeOrderRange

open Real Filter Topology Asymptotics ThreePivot ThreePrefix

noncomputable section

/-- The hypothesis of ThreePivot.prime_window. -/
def PrimeLog : Prop :=
  Tendsto (fun m : ℕ => log (primorial m) / m -
    (log m + log (log m) - 1)) atTop (𝓝 0)

/-- The number of sign labels modulo common reversal. -/
def count (m : ℕ) : ℕ := 2 ^ (m-1)

theorem count_cast (m : ℕ) : (count m : ℝ) = labels m := by
  simp [count, labels]

theorem upper_log {m R : ℕ} (hm : 2 ≤ m) (hu : critical m (R+1) ≤ 12) :
    (R : ℝ) ≤ (6 / log 2) * log m := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hl := log_pos (show (1:ℝ) < m by linarith)
  rw [critical, Nat.add_sub_cancel, div_le_iff₀ (by positivity)] at hu
  have hpow : (2:ℝ)^R ≤ (m:ℝ)^6 := calc
    _ ≤ 12 * ((m : ℝ) * log m) := hu
    _ ≤ 12 * ((m : ℝ) * m) := by
      have hle : log (m : ℝ) ≤ m := (log_le_sub_one_of_pos hp).trans (by linarith)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hp.le) (by norm_num)
    _ ≤ (m : ℝ)^4 * ((m : ℝ) * m) := by
      exact mul_le_mul_of_nonneg_right
        ((show (12 : ℝ) ≤ 2^4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hm' 4))
        (by positivity)
    _ = _ := by ring
  have hlog := log_le_log (by positivity) hpow
  rw [log_pow, log_pow, Nat.cast_ofNat] at hlog
  rw [div_mul_eq_mul_div, le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  exact hlog

private theorem log_small :
    ∀ᶠ m : ℕ in atTop, (6 / log 2) * log m ≤ (m : ℝ) := by
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (6 / log 2)
  rw [mul_zero] at h
  filter_upwards [eventually_gt_atTop 0, h.eventually (gt_mem_nhds zero_lt_one)]
    with m hm hi
  change 6 / log 2 * (log (m : ℝ) / m) < 1 at hi
  rw [← mul_div_assoc, div_lt_iff₀ (Nat.cast_pos.mpr hm), one_mul] at hi
  exact hi.le

/-- All sufficiently late prefixes are eligible. The quantifier over
pivots is after the eventual threshold and comes with existence. -/
theorem all_pivots (hpnt : PrimeLog) :
    ∀ᶠ m : ℕ in atTop, (∃ R, pivot m R) ∧ ∀ R, pivot m R →
      2 ≤ R ∧ (R : ℝ) ≤ (6 / log 2) * log m ∧ R ≤ m ∧ 2 * R ≤ count m := by
  obtain ⟨hf, hw⟩ := prime_window hpnt
  filter_upwards [hw, hf.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
    log_small, eventually_ge_atTop 2,
    ThreePivotSquare.rate_limit.eventually (gt_mem_nhds zero_lt_one)] with m h hs hl hm ht
  refine ⟨h.1, fun R hr => ?_⟩
  have hR := pivot_two hm hr
  have hc : critical m (R+1) ≤ 12 := calc
    _ ≤ 6 / exp 1 * exp (shift m) := (h.2 R hr).1.2.2.2
    _ ≤ 6 * (2 : ℝ) := mul_le_mul
      (div_le_self (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])) hs.le
      (exp_pos _).le (by norm_num)
    _ = 12 := by norm_num
  have hub := upper_log hm hc
  have hb : R ≤ m := Nat.cast_le.mp (hub.trans hl)
  have hcut : (3/4:ℝ)^m ≤ (count m : ℝ)^R * mass m := by
    rw [count_cast]
    exact hr.1.2.le
  exact ⟨hR, hub, hb, (ThreePivotSquare.finite_bound (by omega : 1 ≤ R)
    hb rfl hcut ht.le).1⟩

section Limits

variable {ι : Type*} {l : Filter ι} {m R : ι → ℕ}

private theorem admissible (hpnt : PrimeLog) (hm : Tendsto m l atTop)
    (hr : ∀ᶠ i in l, pivot (m i) (R i)) :
    (∀ᶠ i in l, 1 ≤ R i ∧ R i ≤ m i) ∧
    (∀ᶠ i in l, (3/4 : ℝ)^(m i) ≤ (count (m i) : ℝ)^(R i) * mass (m i)) := by
  constructor
  · filter_upwards [hm.eventually (all_pivots hpnt), hr] with i hi hri
    obtain ⟨hR, _, hle, _⟩ := hi.2 _ hri
    exact ⟨by omega, hle⟩
  · filter_upwards [hr] with i hi
    rw [count_cast]
    exact hi.1.2.le

theorem small_scores (hpnt : PrimeLog) (hm : Tendsto m l atTop)
    (hr : ∀ᶠ i in l, pivot (m i) (R i)) :
    (fun i => ThreePivotSquare.remainder (count (m i)) (R i)) =o[l] (fun i => mass (m i)) := by
  obtain ⟨hR, hcut⟩ := admissible hpnt hm hr
  exact (ThreePivotSquare.remainder_small hm (Eventually.of_forall fun _ => rfl) hR hcut).2

/-- On a moving finite sample, the mean of the next normalized score
controls the second moment at the pivot. -/
theorem pivot_second {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    {w : ∀ i, Ω i → ℝ} {Y : ∀ i, Ω i → ℕ}
    (hpnt : PrimeLog) (hm : Tendsto m l atTop)
    (hr : ∀ᶠ i in l, pivot (m i) (R i))
    (hw : ∀ᶠ i in l, ∀ j, 0 ≤ w i j)
    (hw₁ : ∀ᶠ i in l, ∑ j, w i j = 1)
    (hY : ∀ᶠ i in l, ∀ j, Y i j ≤ count (m i))
    (hnext : (fun i => ThreePivotSquare.first (count (m i)) (w i) (Y i) (R i + 1))
      =O[l] (fun i => mass (m i))) :
    (fun i => ThreePivotSquare.second (count (m i)) (w i) (Y i) (R i))
      =O[l] (fun i => mass (m i)) := by
  obtain ⟨hR, hcut⟩ := admissible hpnt hm hr
  exact ThreePivotSquare.second_isBigO hm (Eventually.of_forall fun _ => rfl)
    hR hcut hw hw₁ hY hnext

end Limits

/-- The low-order bound with the actual prime budget and pivot. The
endpoint bound and the discrepancies from selection are still required. -/
theorem low (hpnt : PrimeLog) (C x c : ℝ) (hC : 0 ≤ C) (hx : 0 ≤ x)
    (hc : c < log (4/3) / 2) :
    ∀ᶠ m : ℕ in atTop, ∀ {X : Type*} [Fintype X] (w : X → ℝ) (Y : X → ℕ)
      {K R : ℕ} {p : ℝ} (Δ : ℕ → ℝ),
      pivot m R → m ≤ K → 0 < p → 1 ≤ p * mass K →
      (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, Y i ≤ count m) →
      ThreeLowOrders.first w Y (R - 1) ≤ x ^ (R - 1) + 1 →
      (∀ k, 1 ≤ k → k < R → |Δ k| ≤ C * (((K - m : ℕ) : ℝ) + 1) * k *
        √(ThreeLowOrders.second w Y k / p)) →
      ∀ k, 1 ≤ k → k < R → |Δ k| ≤ exp (-c * m) := by
  filter_upwards [all_pivots hpnt, eventually_ge_atTop 2,
    ThreeLowOrders.simultaneous (6 / log 2) C x c hC hx hc] with m h hm hlo
  intro X _ w Y K R p Δ hr hmK hp hK hw h1 hY hE h6
  have h7 : (((K - m : ℕ) : ℝ) + 1)^4 ≤ 2 * p * mass m := by
    rw [mul_assoc]
    exact (ThreeSelector.fourth _).trans
      (mul_le_mul_of_nonneg_left
        (ThreeSelector.geometric hp (ThreeBudget.step oddPrime_ge) hK hmK) (by norm_num))
  have hcut : (count m : ℝ)^(R-1) * mass m ≤ (3/4:ℝ)^m := by
    rw [count_cast]
    exact (pivot_window hm hr).2
  have hM : 1 ≤ count m := Nat.one_le_iff_ne_zero.mpr (by unfold count; positivity)
  have ha : 0 < mass m := ThreeBudget.a_pos oddPrime_ge _
  exact hlo w Y Δ hw h1 hY hM (h.2 R hr).2.1 hp ha.le
    (by simp) h7 hcut hE h6

end

end GrossCrossings.Directional.ThreeOrderRange
