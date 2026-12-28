import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponents for the moving gap variance

The analytic estimates for the diagonal, the moving sums and the lower
bound are external inputs. We verify the full parameter range of the
three preliminary inequalities and the incompatibility of the power
bounds, including at β = 5/6. The scale R is real and may tend to
infinity along any unbounded family.
-/

namespace GrossCrossings.Directional.GapPowers

open Filter Real
open scoped Topology

variable {β τ ρ ε δ η : ℝ}

/-- Positivity of τ and ρ is unnecessary for these upper bounds. -/
theorem margins (hb : 5 / 6 ≤ β) (hb' : β ≤ 6 / 7) (ht : τ < 1 / 3)
    (hr : ρ ≤ 1 / 1000) :
    2 * ρ + 1 / 2 - 3 * β / 4 + 2 * τ * (1 - β) < -(107 / 9000) ∧
    4 * ρ + 1 - 3 * β / 2 + 4 * τ * (1 - β) < -(107 / 4500) ∧
    7 / 36 < 3 * β / 2 - 1 - τ * (1 - β) := by
  have ht' := mul_lt_mul_of_pos_right ht (show 0 < 1 - β by linarith only [hb'])
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [hb, hr, ht']

theorem signs (hb : 5 / 6 ≤ β) (hb' : β ≤ 6 / 7) (ht : τ < 1 / 3)
    (hr : ρ ≤ 1 / 1000) :
    2 * ρ + 1 / 2 - 3 * β / 4 + 2 * τ * (1 - β) < 0 ∧
    4 * ρ + 1 - 3 * β / 2 + 4 * τ * (1 - β) < 0 ∧
    0 < 3 * β / 2 - 1 - τ * (1 - β) := by
  obtain ⟨h₁, h₂, h₃⟩ := margins hb hb' ht hr
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [h₁, h₂, h₃]

/-- Subtracting the exponent of J from that of R² h² T². -/
theorem exponents (β ε : ℝ) :
    2 - 2 * β + 2 * (2 * (1 - β) + (1 - β / 2)) = 8 - 7 * β ∧
    (8 - 7 * β) - (3 * β - 1 + ε) = (9 - 10 * β) - ε ∧
    (4 - 4 * β) - (9 - 10 * β) = 6 * β - 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem ratio_limit {a b : ℝ} (hab : a < b) :
    Tendsto (fun R : ℝ => R ^ a / R ^ b) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  change R ^ (-(b - a)) = R ^ a / R ^ b
  rw [neg_sub, Real.rpow_sub hR]

/-- Constants A and C may already incorporate the constants in the
diagonal and covariance bounds after division by the window length. -/
theorem normalized_limit (hb : 5 / 6 ≤ β) (he : 2 * η < ε) (hd : η < δ)
    (A C : ℝ) :
    Tendsto (fun R : ℝ =>
      (A * R ^ (9 - 10 * β - ε + η) + 2 * C * R ^ (9 - 10 * β - δ)) /
        R ^ (4 - 4 * β - η)) atTop (𝓝 0) := by
  have h₁ := ratio_limit (show 9 - 10 * β - ε + η < 4 - 4 * β - η by
    linarith only [hb, he])
  have h₂ := ratio_limit (show 9 - 10 * β - δ < 4 - 4 * β - η by
    linarith only [hb, hd])
  simpa only [mul_zero, add_zero, add_div, mul_div_assoc] using
    (h₁.const_mul A).add (h₂.const_mul (2 * C))

/-- ε and δ are the extra window length and the saving in (G).
A common loss η may be used on the diagonal upper bound and on the
lower bound. V may have either sign. -/
theorem eventually_below (hb : 5 / 6 ≤ β) (he : 2 * η < ε) (hd : η < δ)
    {A c C b : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hpos : 0 < b) :
    ∀ᶠ R : ℝ in atTop, ∀ D₀ J V : ℝ,
      D₀ ≤ A * R ^ (8 - 7 * β + η) →
      c * R ^ (3 * β - 1 + ε) ≤ J →
      V ≤ C * J * R ^ (9 - 10 * β - δ) →
      (D₀ + 2 * V) / J < b * R ^ (4 - 4 * β - η) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (normalized_limit hb he hd (A / c) C).eventually (gt_mem_nhds hpos)] with R hR h
  intro D₀ J V hD hJ hV
  have hj := mul_pos hc (Real.rpow_pos_of_pos hR (3 * β - 1 + ε))
  have hj' := hj.trans_le hJ
  have hdiag : D₀ / J ≤ A / c * R ^ (9 - 10 * β - ε + η) := by
    calc
      _ ≤ (A * R ^ (8 - 7 * β + η)) / J := div_le_div_of_nonneg_right hD hj'.le
      _ ≤ (A * R ^ (8 - 7 * β + η)) / (c * R ^ (3 * β - 1 + ε)) :=
        div_le_div_of_nonneg_left (mul_nonneg hA (Real.rpow_nonneg hR.le _)) hj hJ
      _ = _ := by
        rw [mul_div_mul_comm, ← Real.rpow_sub hR]
        congr 2
        ring
  have hv : V / J ≤ C * R ^ (9 - 10 * β - δ) := by
    rw [div_le_iff₀ hj']
    exact hV.trans_eq (by ring)
  refine lt_of_le_of_lt ?_ ((div_lt_iff₀ (Real.rpow_pos_of_pos hR _)).mp h)
  rw [add_div, mul_div_assoc]
  linarith only [hdiag, hv]

/-- Even arbitrarily large sporadic lower bounds contradict an eventual
diagonal estimate, window lower bound and (G) with a positive saving.
Take η = 0 when there is no loss. -/
theorem obstruction (hb : 5 / 6 ≤ β) (he : 2 * η < ε) (hd : η < δ)
    {A c C b : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hpos : 0 < b)
    (D₀ J V : ℝ → ℝ)
    (hD : ∀ᶠ R : ℝ in atTop, D₀ R ≤ A * R ^ (8 - 7 * β + η))
    (hJ : ∀ᶠ R : ℝ in atTop, c * R ^ (3 * β - 1 + ε) ≤ J R)
    (hl : ∃ᶠ R : ℝ in atTop, b * R ^ (4 - 4 * β - η) ≤
      (D₀ R + 2 * V R) / J R) :
    ¬ ∀ᶠ R : ℝ in atTop, V R ≤ C * J R * R ^ (9 - 10 * β - δ) := by
  intro hV
  apply hl
  filter_upwards [eventually_below (C := C) hb he hd hA hc hpos, hD, hJ, hV]
    with R h hD' hJ' hV'
  exact not_le.mpr (h _ _ _ hD' hJ' hV')

/-- The first two normalized errors vanish while the last scale grows. -/
theorem preliminary_limits (hb : 5 / 6 ≤ β) (hb' : β ≤ 6 / 7) (ht : τ < 1 / 3)
    (hr : ρ ≤ 1 / 1000) :
    Tendsto (fun R : ℝ => R ^ (2 * ρ + 1 / 2 - 3 * β / 4 + 2 * τ * (1 - β)))
      atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => R ^ (4 * ρ + 1 - 3 * β / 2 + 4 * τ * (1 - β)))
      atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => R ^ (3 * β / 2 - 1 - τ * (1 - β))) atTop atTop := by
  obtain ⟨h₁, h₂, h₃⟩ := signs hb hb' ht hr
  refine ⟨?_, ?_, tendsto_rpow_atTop h₃⟩
  · simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr h₁)
  · simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr h₂)

/-- On any family of scales tending to infinity, the subpower versions
of the diagonal and the lower bound exclude *every* positive saving δ.
All comparison constants may depend on the chosen small loss. -/
theorem no_power_saving {ι : Type*} {l : Filter ι} {R : ι → ℝ}
    (hR : Tendsto R l atTop) (hb : 5 / 6 ≤ β) (he : 0 < ε)
    (D₀ J V : ι → ℝ)
    (hD : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧
      ∀ᶠ i in l, D₀ i ≤ A * R i ^ (8 - 7 * β + η))
    (hJ : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, c * R i ^ (3 * β - 1 + ε) ≤ J i)
    (hl : ∀ η : ℝ, 0 < η → ∃ b : ℝ, 0 < b ∧
      ∃ᶠ i in l, b * R i ^ (4 - 4 * β - η) ≤ (D₀ i + 2 * V i) / J i) :
    ¬ ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ i in l, V i ≤ C * J i * R i ^ (9 - 10 * β - δ) := by
  rintro ⟨δ, C, hd, hV⟩
  let η := min ε δ / 3
  have hp : 0 < η := div_pos (lt_min he hd) (by norm_num)
  have h₁ : 2 * η < ε := by
    unfold η
    linarith only [he, min_le_left ε δ]
  have h₂ : η < δ := by
    unfold η
    linarith only [hd, min_le_right ε δ]
  obtain ⟨A, hA, hD'⟩ := hD η hp
  obtain ⟨c, hc, hJ'⟩ := hJ
  obtain ⟨b, hpos, hl'⟩ := hl η hp
  apply hl'
  have h := hR.eventually (eventually_below (C := C) hb h₁ h₂ hA hc hpos)
  filter_upwards [h, hD', hJ', hV] with i hi hd' hj' hv'
  exact not_le.mpr (hi _ _ _ hd' hj' hv')

end GrossCrossings.Directional.GapPowers
