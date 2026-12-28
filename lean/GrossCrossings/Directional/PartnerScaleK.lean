import GrossCrossings.Directional.PartnerScaleProbability
import GrossCrossings.Directional.PartnerIncidence

/-!
# Sparse limit for the actual sharp count

The finite incidence inequality counts every coprime numerator with its
partner multiplicity. No upper bound for the occupied mass is assumed.
-/

open Filter Finset
open scoped Topology

namespace GrossCrossings.Directional.PartnerScale
noncomputable section

variable {η a b c C : ℝ} {F G : ℝ → ℝ}

/-- Deterministic rescaling of the grid second moment and the two
multiplicity sums. The same constant C can majorize both fixed factors. -/
theorem occupied_K (s : Finset ℕ) (m : ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    {R x u v : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hu : 0 ≤ u)
    (ha : 0 ≤ a * x) (hb : 0 ≤ b * x)
    (hx : b * x ≤ C * X η R) (hm : (∑ D ∈ s, (m D : ℝ)) ≤ C * T R)
    (hm₂ : (∑ D ∈ s, (m D : ℝ) ^ 2) ≤ v * T R)
    (hgrid : ∀ D ∈ s, (∑ j ∈ range D, w D j ^ 2) ≤
      (u * (R * h R) * (m D : ℝ) ^ 2) ^ 2) :
    occupied s (PartnerIncidence.K s m a b x) w ≤
      u * v * C * (R * h R * T R * Real.sqrt (X η R * T R)) := by
  have ht : 0 < T R := by rw [T_eq hR]; positivity
  have hx' : 0 < X η R := by rw [X]; positivity
  have hcoef : 0 ≤ u * (R * h R) := by rw [h]; positivity
  have hs : Real.sqrt (b * x * ∑ D ∈ s, (m D : ℝ)) ≤
      C * Real.sqrt (X η R * T R) := by
    have H := Real.sqrt_le_sqrt (mul_le_mul hx hm
      (sum_nonneg fun _ _ => Nat.cast_nonneg _) (mul_nonneg hC hx'.le))
    rw [mul_mul_mul_comm C (X η R), ← sq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hC] at H
    exact H
  have hnon : 0 ≤ u * (R * h R) * ∑ D ∈ s, (m D : ℝ) ^ 2 :=
    mul_nonneg hcoef (sum_nonneg fun _ _ => sq_nonneg _)
  refine (PartnerIncidence.occupied_sum s m w ha hb hcoef hgrid).trans ?_
  refine (mul_le_mul_of_nonneg_left hs hnon).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm₂ hcoef)
    (mul_nonneg hC (Real.sqrt_nonneg _))).trans_eq ?_
  ring

/-- The weighted frequency of positive counts in the interval
(a x, b x] vanishes for η < 1/7. The actual width x can vary within
the specified upper scale. The envelopes F and G can be different. -/
theorem probability_K_zero (hη : η < 1 / 7) (hF : Subpower F) (hG : Subpower G)
    (hc : 0 < c) (hC : 0 ≤ C) (s : ℝ → Finset ℕ) (m : ℝ → ℕ → ℕ)
    (w : ℝ → ℕ → ℕ → ℝ) (x : ℝ → ℝ)
    (hb : ∀ᶠ R in atTop, (∀ D ∈ s R, ∀ j ∈ range D, 0 ≤ w R D j) ∧
      0 ≤ F R ∧ 0 ≤ a * x R ∧ 0 ≤ b * x R ∧ b * x R ≤ C * X η R ∧
      (∑ D ∈ s R, (m R D : ℝ)) ≤ C * T R ∧
      (∑ D ∈ s R, (m R D : ℝ) ^ 2) ≤ G R * T R ∧
      (∀ D ∈ s R, (∑ j ∈ range D, w R D j ^ 2) ≤
        (F R * (R * h R) * (m R D : ℝ) ^ 2) ^ 2) ∧
      c * weightScale R ≤ Real.log R ^ 2 * total (s R) (w R)) :
    Tendsto (fun R =>
      probability (s R) (PartnerIncidence.K (s R) (m R) a b (x R)) (w R))
        atTop (𝓝 0) := by
  refine probability_zero s (fun R => PartnerIncidence.K (s R) (m R) a b (x R))
    w hη ((hF.mul hG).mul (Subpower.const C)) hc ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hb] with R hR H
  obtain ⟨hw, hu, ha, hb', hx, hm, hm₂, hgrid, ht⟩ := H
  exact ⟨hw, occupied_K _ _ _ hR hC hu ha hb' hx hm hm₂ hgrid, ht⟩

end
end GrossCrossings.Directional.PartnerScale
