import GrossCrossings.Directional.SignFiberShape
import GrossCrossings.Directional.SignFiberFormula
import GrossCrossings.Directional.SignFiberCDF

/-!
# Reading a growing moment from the distribution of the shortest length

The observation is the proportion, under tuple weighting, with rescaled
shortest length at most two. No convergence of the prime score is assumed.
All analytic inputs are stated in SignFiberShape.Estimates.
-/

namespace GrossCrossings.Directional.SignFiberInverse

open Real Filter Topology SignFiberShape SignFiberClipped SignFiberFormula

/-- A common error bound for arbitrary finite cutoffs. In particular there is
no upper bound on T, and no division by the probability of the short event. -/
theorem calibration {F r T K B D ε : ℝ} (hf : F ∈ Set.Icc (0 : ℝ) 1)
    (h : SignFiberMixture.Bounds A F r T K B D ε) :
    0 < D ∧ |B / D - (1 - 1 / D) * F| ≤ 4 * ε + 3 / (r - 3) := by
  let q := A * T
  let δ := 3 / (r - 3)
  have hq : 0 ≤ q := mul_nonneg A_pos.le h.nonneg
  have hr := sub_pos.mpr h.order
  have hd : 0 ≤ δ := div_nonneg (by norm_num) hr.le
  have he := le_trans (abs_nonneg _) h.numerator
  have hden : |D - (1 + q + q * δ)| ≤ ε := by
    have hu : r / (r - 3) = 1 + δ := by
      dsimp [δ]
      field_simp
      ring
    simpa only [hu, mul_add, mul_one, ← add_assoc, q] using h.denominator
  have hbase : q + 1 / 2 ≤ D := by
    linarith only [(abs_le.mp hden).1, h.small, mul_nonneg hq hd]
  have hD : 0 < D := by linarith
  have hnum : |B - q * K| ≤ ε := h.numerator
  have hmul : |(D - (1 + q + q * δ)) * F| ≤ ε := by
    rw [abs_mul, abs_of_nonneg hf.1]
    exact (mul_le_mul_of_nonneg_right hden hf.1).trans
      ((mul_le_mul_of_nonneg_left hf.2 he).trans (mul_one _).le)
  have hfit : 2 * ε + q * δ ≤ (4 * ε + δ) * D := by
    have half : 1 / 2 ≤ D := by linarith
    have hqd : q ≤ D := by linarith
    linarith only [mul_le_mul_of_nonneg_left half he, mul_le_mul_of_nonneg_right hqd hd]
  refine ⟨hD, ?_⟩
  rw [one_sub_div hD.ne', div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos hD,
      div_le_iff₀ hD]
  refine le_trans ?_ hfit
  have hup : q * K ≤ q * (F + δ) := mul_le_mul_of_nonneg_left h.upper hq
  have hlo : q * F ≤ q * K := mul_le_mul_of_nonneg_left h.lower hq
  have hδ : q * δ * F ≤ q * δ := by
    simpa using mul_le_mul_of_nonneg_left hf.2 (mul_nonneg hq hd)
  rw [abs_le]
  constructor
  · linarith only [hlo, hδ, (abs_le.mp hnum).1, (abs_le.mp hmul).2]
  · linarith only [hup, mul_nonneg (mul_nonneg hq hd) hf.1,
      (abs_le.mp hnum).2, (abs_le.mp hmul).1]

variable {r : ℕ → ℕ} {T B D ε : ℕ → ℝ} {a : ℝ}

theorem discrepancy (ha : 0 ≤ a) (h : Estimates a r T B D ε) :
    Tendsto (fun n => B n / D n - (1 - 1 / D n) * F a) atTop (𝓝 0) := by
  have h3 : Tendsto (fun n => (r n : ℝ) - 3) atTop atTop := by
    have hr : Tendsto (fun n => (r n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.grows
    refine tendsto_atTop.2 fun u => ?_
    filter_upwards [hr.eventually (eventually_ge_atTop (u+3))] with n hn
    linarith only [hn]
  have he : Tendsto (fun n => 4 * ε n + 3 / ((r n : ℝ) - 3)) atTop (𝓝 0) := by
    simpa using (h.small.const_mul 4).add ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop h3)
  refine squeeze_zero_norm' ?_ he
  filter_upwards [bounds ha h] with n hn
  rw [Real.norm_eq_abs]
  exact (calibration (F_mem ha) hn).2

theorem inverse_iff (h : Estimates 2 r T B D ε) (l : ℝ) :
    Tendsto (fun n => B n / D n) atTop (𝓝 l) ↔
      Tendsto (fun n => 1 / D n) atTop (𝓝 (1 - l)) := by
  have hd := discrepancy (by norm_num) h
  simp only [F_of_two_le le_rfl, mul_one] at hd
  constructor
  · intro hb
    have hh := (hb.sub hd).const_sub 1
    rw [sub_zero] at hh
    exact hh.congr' (Eventually.of_forall fun n => by dsimp; ring)
  · intro hi
    have hh := hd.add (hi.const_sub 1)
    rw [zero_add, sub_sub_cancel] at hh
    exact hh.congr' (Eventually.of_forall fun n => by dsimp; ring)

theorem recovers_profile {B' ε' : ℕ → ℝ} (h : Estimates 2 r T B D ε)
    (ha : 0 ≤ a) (h' : Estimates a r T B' D ε') {l : ℝ}
    (hl : Tendsto (fun n => B n / D n) atTop (𝓝 l)) :
    Tendsto (fun n => B' n / D n) atTop (𝓝 (l * F a)) := by
  have hu := (discrepancy ha h').add ((((inverse_iff h l).mp hl).const_sub 1).mul_const (F a))
  rw [zero_add, sub_sub_cancel] at hu
  exact hu.congr' (Eventually.of_forall fun n => by dsimp; ring)

theorem finite_iff_moment (h : Estimates 2 r T B D ε) {l : ℝ} (hl : l < 1) :
    Tendsto (fun n => B n / D n) atTop (𝓝 l) ↔
      Tendsto D atTop (𝓝 (1 / (1 - l))) := by
  rw [inverse_iff h]
  have hne := (sub_pos.mpr hl).ne'
  constructor
  · intro hi
    simpa only [one_div, inv_inv] using hi.inv₀ hne
  · intro hm
    simpa only [one_div, inv_inv] using
      hm.inv₀ (one_div_ne_zero (show 1 - l ≠ 0 from hne))

theorem infinite_iff_moment (h : Estimates 2 r T B D ε) :
    Tendsto (fun n => B n / D n) atTop (𝓝 1) ↔ Tendsto D atTop atTop := by
  rw [inverse_iff h, sub_self]
  constructor
  · intro hi
    refine tendsto_atTop.2 fun u => ?_
    have hu : 0 < max u 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [bounds (by norm_num) h, hi.eventually (gt_mem_nhds (one_div_pos.mpr hu))]
      with n hn hs
    have hpos := (calibration (F_mem (by norm_num)) hn).1
    exact (le_max_left u 1).trans ((one_div_lt_one_div hpos hu).mp hs).le
  · exact fun hd => (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hd

theorem approx (h : Estimates a r T B D ε) : Approx r D T := by
  have hh : Tendsto (fun n => D n - geometry (r n) * T n - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h.small
    filter_upwards [h.grows.eventually (eventually_gt_atTop 3), h.total] with n hn he
    rw [Real.norm_eq_abs, geometry, SignFiberSection.normalized_integral hn]
    unfold A at he
    convert he using 2
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  simpa [Approx] using hh.add_const 1

/-- The observed fraction at a single cutoff determines the prime score. -/
theorem finite_iff_score (h : Estimates 2 r T B D ε) {l : ℝ} (hl : l < 1) :
    Tendsto (fun n => B n / D n) atTop (𝓝 l) ↔
      Tendsto T atTop (𝓝 (l / ((1 - l) * A))) := by
  rw [finite_iff_moment h hl, ← SignFiberFormula.finite_iff h.grows (approx h)]
  have ha := A_pos
  have h0 := sub_pos.mpr hl
  rw [show 1 + 6 / π ^ 2 * (l / ((1 - l) * A)) = 1 / (1-l) by
    change 1 + A * _ = _
    field_simp
    ring]

theorem infinite_iff_score (h : Estimates 2 r T B D ε) :
    Tendsto (fun n => B n / D n) atTop (𝓝 1) ↔ Tendsto T atTop atTop :=
  (infinite_iff_moment h).trans (SignFiberFormula.infinite_iff h.grows (approx h))

end GrossCrossings.Directional.SignFiberInverse
