import GrossCrossings.Directional.PartnerGridScaleInterval
import GrossCrossings.Directional.PartnerDivisor
import GrossCrossings.Directional.PartnerScaleUnitRows

/-!
# Uniform sharp-grid convergence above the period scale

No average over numerators or moduli is required when η > 1.
The totient ratio is at least the reciprocal of the divisor count,
and the latter is smaller than every positive power of the radius.
-/

namespace GrossCrossings.Directional.PartnerGridScale

open Filter Finset PartnerIncidence PartnerScale

private theorem tau_bound {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ E : ℕ, (E:ℝ) ≤ 2 * R^2 →
      (E.divisors.card : ℝ)^2 ≤ C * R^t := by
  obtain ⟨c,hc,h⟩ := PartnerDivisor.divisor_subpower (show 0 < t/4 by positivity)
  refine ⟨(c * 2^(t/4))^2, by positivity, ?_⟩
  intro R hr E he
  have h₁ : (E.divisors.card:ℝ) ≤ c * 2^(t/4) * R^(t/2) := by
    calc
      _ ≤ c * (E:ℝ)^(t/4) := h E
      _ ≤ c * (2 * R^2)^(t/4) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) he (by positivity)) hc.le
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),
          ← Real.rpow_natCast_mul hr.le, show ((2:ℕ):ℝ) * (t/4) = t/2 by push_cast; ring,
          mul_assoc]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hr.le,
    show t/2 * ((2:ℕ):ℝ) = t by push_cast; ring]

private theorem length_gain {η a b : ℝ} (he : 1 < η) (hab : a < b) :
    ∀ᶠ R in atTop, ∀ D E : ℕ, 0 < D → (D:ℝ) ≤ 2 * R^2 → (E:ℝ) ≤ 2 * R^2 →
      (E.divisors.card:ℝ)^2 ≤ R^(-((η-1)/2)) * ((b-a)*X η R/D) := by
  let t := (η-1)/4
  have ht : 0 < t := by unfold t; linarith only [he]
  obtain ⟨c,hc,h⟩ := tau_bound ht
  have hu := sub_pos.mpr hab
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop ht).eventually (eventually_ge_atTop (c / ((b-a)/2)))]
      with R hr hlim
  intro D E hd hd' hE
  have h₀ : c ≤ R^t * ((b-a)/2) := (div_le_iff₀ (by positivity : 0 < (b-a)/2)).mp hlim
  have hD : (0:ℝ) < D := by positivity
  have hx : 0 < X η R := by unfold X; positivity
  calc
    _ ≤ c * R^t := h R hr E hE
    _ ≤ (R^t * ((b-a)/2)) * R^t :=
      mul_le_mul_of_nonneg_right h₀ (by positivity)
    _ = R^(-((η-1)/2)) * ((b-a)*X η R/(2*R^2)) := by
      have hp : R^t * R^t * R^2 = R^(-((η-1)/2)) * X η R := by
        rw [X, ← Real.rpow_natCast, ← Real.rpow_add hr, ← Real.rpow_add hr,
          ← Real.rpow_add hr]
        congr 1
        unfold t
        push_cast
        ring
      field_simp
      linear_combination hp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) hD hd') (by positivity)

private theorem compare_count {τ c ρ L y : ℝ}
    (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ) (hφ : 1 ≤ τ * ρ)
    (hle : |y - L * ρ| ≤ τ) (ht : τ^2 ≤ c * L) :
    |y - L * ρ| ≤ c * (L * ρ) := by
  refine hle.trans ?_
  calc
    _ ≤ τ * (τ * ρ) := le_mul_of_one_le_right hτ hφ
    _ = τ^2 * ρ := by ring
    _ ≤ c * L * ρ := mul_le_mul_of_nonneg_right ht hρ
    _ = _ := mul_assoc _ _ _

/-- Uniform relative error in each sharp row, including arbitrary natural
multiplicities and every integer representative used in the count. -/
theorem long_grid {s : ℝ → Finset ℕ} {η a b : ℝ} (hs : Box s)
    (he : 1 < η) (hab : a < b) :
    ∀ᶠ R in atTop, ∀ D ∈ s R, ∀ (m : ℕ → ℕ) (j : ℕ),
      |(K (s R) m a b (X η R) D j:ℝ) - mean (s R) m a b (X η R) D| ≤
        R^(-((η-1)/2)) * mean (s R) m a b (X η R) D := by
  filter_upwards [eventually_gt_atTop (0:ℝ),hs.rows,length_gain he hab] with R hR hr hg
  intro D hD m j
  have hx : 0 < X η R := by unfold X; positivity
  obtain ⟨hd,hd'⟩ := hr D hD
  rw [K, Nat.cast_sum, mean, mul_sum, ← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun E hE => ?_
  obtain ⟨hp,hp'⟩ := hr E (mem_filter.mp hE).1
  have h := compare_count (Nat.cast_nonneg _)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (divisor_totient hp)
    (numerators_error j hab.le hx.le hp) (hg D E hd hd' hp')
  rw [Nat.cast_mul,show (b-a) * X η R / D * ((m E:ℝ)*E.totient/E) =
      (m E:ℝ) * ((b-a) * X η R / D * ((E.totient:ℝ)/E)) by ring,
    ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring)

end GrossCrossings.Directional.PartnerGridScale
