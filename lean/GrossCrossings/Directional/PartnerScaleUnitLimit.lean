import GrossCrossings.Directional.PartnerScaleUnitRows
import GrossCrossings.Directional.PartnerScaleSmooth

/-!
# Dense sharp presence from ordinary coprime multiplicities

A fixed logarithmic loss can be moved to the discrepancy by scaling
both the observation and its mean. This allows the source estimates
and sharp window to be kept unchanged.
-/

open Finset Filter
open scoped Topology

namespace GrossCrossings.Directional.PartnerScale

theorem discrepancy_scale (s : Finset ℕ) (w y : ℕ → ℕ → ℝ) (m : ℕ → ℝ)
    {L : ℝ} (hl : 0 ≤ L) :
    discrepancy s w (fun D j => L * y D j) (fun D => L * m D) =
      L * discrepancy s w y m := by
  rw [discrepancy, discrepancy, mul_sum]
  refine sum_congr rfl fun D _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg hl, mul_left_comm]

theorem scaled_mean_lower (s : Finset ℕ) (m : ℕ → ℕ) {D : ℕ}
    {η R I c k x L : ℝ} (hR : 0 < R) (hI : 0 < I) (hc : 0 < c) (hk : 0 < k)
    (hx : k * X η R ≤ x) (hm : c * T R ≤ L * unitMass s m D) :
    k * I * c * (delta η R * T R) ≤ L * smoothMean s m x R I D := by
  have ht : 0 < T R := by rw [T_eq hR]; positivity
  have hp : 0 < X η R := by rw [X]; positivity
  have hpos := (mul_pos hk hp).trans_le hx
  calc
    _ = k * X η R / R ^ 2 * I * (c * T R) := by rw [delta]; ring
    _ ≤ x / R ^ 2 * I * (L * unitMass s m D) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hx (sq_nonneg _)) hI.le) hm
        (mul_pos hc ht).le (by positivity)
    _ = _ := by rw [smoothMean]; ring

/-- Replace the rowwise totient lower bound by a count of coprime blocks
with multiplicity, allowing an arbitrary fixed logarithmic loss. -/
theorem probability_K_one_of_count {η a b l u I c d k : ℝ} {F : ℝ → ℝ}
    (hη : 1 / 7 < η) (hF : Subpower F) (hc : 0 < c) (hd : 0 < d)
    (hk : 0 < k) (hI : 0 < I) (hl : 0 < l) (hu : 0 < u) (ha : a < l) (hb : u < b)
    (ψ : ℝ → ℝ) (hsupp : ∀ t, ψ t ≠ 0 → l ≤ t ∧ t ≤ u)
    (s : ℝ → Finset ℕ) (m : ℝ → ℕ → ℕ) (w : ℝ → ℕ → ℕ → ℝ) (x : ℝ → ℝ)
    (hs : Box s) (z : ℕ)
    (hdata : ∀ᶠ R in atTop, 1 ≤ Q η R →
      (∀ D ∈ s R, ∀ j ∈ range D, 0 ≤ w R D j) ∧
      k * X η R ≤ x R ∧
      (∀ D ∈ s R, c * T R ≤ Real.log R ^ z * coprimeMass (s R) (m R) D) ∧
      discrepancy (s R) (w R) (PartnerIncidence.smooth (s R) (m R) (x R) R ψ)
        (smoothMean (s R) (m R) (x R) R I) ≤ F R * mainScale η R * loss η R ∧
      d * weightScale R ≤ Real.log R ^ 2 * total (s R) (w R)) :
    Tendsto (fun R =>
      probability (s R) (PartnerIncidence.K (s R) (m R) a b (x R)) (w R))
        atTop (𝓝 1) := by
  have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hcp : 0 < Real.log 2 / 4 * c := by positivity
  let L (R : ℝ) := Real.log R ^ (z + 1)
  let y (R : ℝ) := PartnerIncidence.smooth (s R) (m R) (x R) R ψ
  let M (R : ℝ) := smoothMean (s R) (m R) (x R) R I
  refine probability_one s (fun R => PartnerIncidence.K (s R) (m R) a b (x R))
    w hη ((Subpower.log_pow (z + 1)).mul hF) (mul_pos (mul_pos hk hI) hcp) hd
    (fun R => k * I * (Real.log 2 / 4 * c) * (delta η R * T R))
    (fun R D => L R * M R D) (fun R D j => L R * y R D j) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hs.inner hl hu ha hb, hs.unit_from_count (m := m) (c := c) z, hdata]
    with R hR hlog hinner hunit H
  intro hq
  obtain ⟨hw, hx, hm, he, ht⟩ := H hq
  have hr := zero_lt_one.trans hR
  have hx' : 0 < x R := (mul_pos hk (by rw [X]; positivity)).trans_le hx
  have hL : 0 ≤ L R := pow_nonneg (Real.log_nonneg hR.le) _
  refine ⟨hw, ?_, ?_, ?_, ?_, ht⟩
  · intro D hD
    exact scaled_mean_lower _ _ hr hI hcp hk hx (hunit D (hm D hD))
  · intro D hD j hj hK
    have hD' := (Nat.zero_le j).trans_lt (mem_range.mp hj)
    have hz : y R D j = 0 := PartnerIncidence.smooth_zero_of_K_zero _ _ hD' hx' hr hsupp
      (hinner D hD).1 (hinner D hD).2 hK
    rw [hz, mul_zero]
  · rw [discrepancy_scale _ _ (y R) (M R) hL]
    refine (mul_le_mul_of_nonneg_left he hL).trans_eq ?_
    unfold L
    ring
  · apply le_mul_of_one_le_left _ (one_le_pow₀ hlog)
    rw [deltaT_eq η hr]
    positivity

end GrossCrossings.Directional.PartnerScale
