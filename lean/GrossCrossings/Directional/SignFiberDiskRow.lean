import GrossCrossings.Directional.SignFiberDiskEvent
import GrossCrossings.Directional.SignFiberAverageRows

/-!
# Integrating a geometric signed row

Use the common translated disk in the reduced basis to realize the
conditional row integral. The signed shear correction is measurable.
The cutoff may reach the vertical half-spacing because only the open
interval is needed for integration against the length density.
-/

namespace GrossCrossings.Directional.SignFiberDiskRow

open MeasureTheory Real Finset SignFiberDiskEvent SignFiberAverageRows
  SignFiberHaarPair SignFiberGrid SignFiberVerticalPattern
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

private theorem coe_measurable : Measurable (fun x : ℝ => (x : Circle)) :=
  (AddCircle.continuous_mk' (1 : ℝ)).measurable

/-- Measurability of the actual vertical shift at fixed internal ordinates. -/
theorem measurable_shift (L : κ → ℕ) {t₂ : ℝ → ℝ} (ht₂ : Measurable t₂)
    (k : κ → ℕ) : Measurable (fun s => shift L (t₂ s) k) := by
  unfold shift
  exact coe_measurable.comp (ht₂.add_const _)

private theorem round_measurable : Measurable (fun q : ℝ => (round q : ℝ)) := by
  apply Monotone.measurable
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  dsimp only
  apply Int.cast_le.mpr
  by_contra! hgt
  have h : (round y : ℝ) + 1 ≤ round x := by exact_mod_cast (show round y + 1 ≤ round x by omega)
  linarith only [h, hlt, (abs_le.mp (abs_sub_round x)).1, (abs_le.mp (abs_sub_round y)).2]

omit [DecidableEq ι] in
/-- The signed centered vertical lift in the shear remains measurable
even at the discontinuities of nearest-integer rounding. -/
theorem measurable_arcCenter (N : ι → ℕ) (σ : ι → Bool) (L : κ → ℕ)
    {β t₁ t₂ : ℝ → ℝ} (hβ : Measurable β) (ht₁ : Measurable t₁) (ht₂ : Measurable t₂)
    (k : κ → ℕ) (x : ∀ i, Point (N i)) :
    Measurable (fun s => arcCenter N σ L (β s) (t₁ s) (t₂ s) k x) := by
  have hl : Measurable (fun s => SignFiberDiskEvent.lift N σ L (t₂ s) k x) :=
    (ht₂.add_const _).add_const _
  have hv : Measurable (fun s => centered (SignFiberDiskEvent.lift N σ L (t₂ s) k x)) := by
    unfold centered
    exact hl.sub (round_measurable.comp hl)
  unfold arcCenter
  exact (coe_measurable.comp ((ht₁.add_const _).add (hβ.mul hv))).neg

/-- Integrate the observed ordered fraction of labels meeting the closed
disk in one external sign row. -/
def diskRow (N : ι → ℕ) (J : Finset ι) (σ : ↥Jᶜ → Bool)
    (β t₁ t₂ : ℝ → ℝ) (u M W a : ℝ) (r : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..u*a, 6*s/π * (M*W^J.card) *
    diskMean N J σ s (β s) u (t₁ s) (t₂ s) r

/-- On the interval of separated vertical translates, the geometric
integral equals the integrated conditional section. The endpoint has
measure zero even when the cutoff reaches the half-spacing. -/
theorem diskRow_eq_of_le (N : ι → ℕ) (J : Finset ι) (σ : ↥Jᶜ → Bool)
    (β t₁ t₂ : ℝ → ℝ) (u M W a : ℝ) (r : ℕ)
    (hu : 0 < u) (ha : 0 ≤ a) (hh : u ^ 2 * a ≤ 1 / 2) (hr : 0 < r) :
    diskRow N J σ β t₁ t₂ u M W a r =
      row N J σ (fun s => shift (orders N J) (t₂ s))
        (fun s => arcCenter (orders N Jᶜ) σ (orders N J) (β s) (t₁ s) (t₂ s))
        u M W a r := by
  have ht := mul_nonneg hu.le ha
  rw [diskRow, row, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hsep : u * s < 1 / 2 := by
    rw [sq, mul_assoc] at hh
    exact (mul_lt_mul_of_pos_left hs.2 hu).trans_le hh
  dsimp only
  rw [diskMean_eq N J σ hs.1 hu hsep _ _ _ hr]

theorem diskRow_eq (N : ι → ℕ) (J : Finset ι) (σ : ↥Jᶜ → Bool)
    (β t₁ t₂ : ℝ → ℝ) (u M W a : ℝ) (r : ℕ)
    (hu : 0 < u) (ha : 0 ≤ a) (hh : u ^ 2 * a < 1 / 2) (hr : 0 < r) :
    diskRow N J σ β t₁ t₂ u M W a r =
      row N J σ (fun s => shift (orders N J) (t₂ s))
        (fun s => arcCenter (orders N Jᶜ) σ (orders N J) (β s) (t₁ s) (t₂ s))
        u M W a r :=
  diskRow_eq_of_le N J σ β t₁ t₂ u M W a r hu ha hh.le hr

/-- With measurable shear and shifts the actual geometric integrand
is interval integrable, including at the limiting cutoff. -/
theorem diskRow_integrable (N : ι → ℕ) (J : Finset ι) (σ : ↥Jᶜ → Bool)
    {β t₁ t₂ : ℝ → ℝ} (hβ : Measurable β) (ht₁ : Measurable t₁) (ht₂ : Measurable t₂)
    (u M W a : ℝ) (r : ℕ) (hu : 0 < u) (ha : 0 ≤ a)
    (hh : u ^ 2 * a ≤ 1 / 2) (hr : 0 < r) :
    IntervalIntegrable (fun s => 6*s/π * (M*W^J.card) *
      diskMean N J σ s (β s) u (t₁ s) (t₂ s) r) volume 0 (u*a) := by
  have hi := SignFiberPatternRate.eventMean_integrable N J σ
    (t := fun s => shift (orders N J) (t₂ s))
    (c := fun s => arcCenter (orders N Jᶜ) σ (orders N J) (β s) (t₁ s) (t₂ s))
    (measurable_shift _ ht₂) (measurable_arcCenter _ _ _ hβ ht₁ ht₂) u (M*W^J.card) a r
  have ht := mul_nonneg hu.le ha
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mpr
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp hi).congr_fun ?_ measurableSet_Ioo
  intro s hs
  have hsep : u * s < 1 / 2 := by
    rw [sq, mul_assoc] at hh
    exact (mul_lt_mul_of_pos_left hs.2 hu).trans_le hh
  dsimp only
  rw [diskMean_eq N J σ hs.1 hu hsep _ _ _ hr]
  rfl

end
end GrossCrossings.Directional.SignFiberDiskRow
