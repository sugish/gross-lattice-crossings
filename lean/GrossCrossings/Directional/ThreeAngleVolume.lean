import GrossCrossings.Directional.ThreeRadialVolume

/-!
# The angular cutoff in the six-dimensional frame measure

The radial profile from the unmarked problem is multiplied by the angle
threshold. A clipped first radius gives proportionality on all lower
rectangles. The explicit polynomial applies to the ordered radii.
-/

namespace GrossCrossings.Directional.ThreeAngleVolume

open MeasureTheory Real Set
open scoped RealInnerProductSpace

noncomputable section

abbrev E := ThreeRadialVolume.E

variable {a b c : ℝ}

/-- The angle coordinate is twice the absolute shear. -/
def sector (a b c : ℝ) : Set (E × E) :=
  {p | ‖p.1‖ ≤ ‖p.2‖ ∧ 2 * |⟪p.1,p.2⟫| ≤ c * ‖p.1‖ ^ 2 ∧ ‖p.1‖ ≤ a ∧ ‖p.2‖ ≤ b}

theorem sector_measurable (a b c : ℝ) : MeasurableSet (sector a b c) := by
  have h₁ : Continuous (fun p : E × E => 2 * |⟪p.1,p.2⟫|) := by fun_prop
  have h₂ : Continuous (fun p : E × E => c * ‖p.1‖ ^ 2) := by fun_prop
  have hs : IsClosed (sector a b c) :=
    (isClosed_le continuous_fst.norm continuous_snd.norm).inter
      ((isClosed_le h₁ h₂).inter
        ((isClosed_le continuous_fst.norm (continuous_const (y := a))).inter
          (isClosed_le continuous_snd.norm (continuous_const (y := b)))))
  exact hs.measurableSet

theorem sector_one (a b : ℝ) : sector a b 1 = ThreeRadialVolume.sector a b := by
  simp [sector, ThreeRadialVolume.sector]

/-- Volume of the second-vector slice for a nonzero first vector. -/
def Sections (b c : ℝ) : Prop :=
  ∀ x : E, 0 < ‖x‖ → ‖x‖ ≤ b → 0 ≤ c → c ≤ 1 →
    volume {y : E | ‖x‖ ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ 2 * |⟪x,y⟫| ≤ c * ‖x‖^2} =
      ENNReal.ofReal (π * c * ‖x‖ * (b^2 - ‖x‖^2))

/-- The first vector is nonzero almost everywhere. Its radius must be
at most both cutoffs because the second vector is at least as long. -/
theorem section_ae (a : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hsec : Sections b c) :
    ∀ᵐ x : E, volume (Prod.mk x ⁻¹' sector a b c) =
      ENNReal.ofReal (c * ThreeRadialVolume.profile (min a b) b ‖x‖) := by
  have hn : ∀ᵐ x : E, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with x hx
  have hx' := norm_pos_iff.mpr hx
  by_cases hxa : ‖x‖ ≤ min a b
  · obtain ⟨ha, hb⟩ := le_min_iff.mp hxa
    have h : Prod.mk x ⁻¹' sector a b c =
        {y : E | ‖x‖ ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ 2 * |⟪x,y⟫| ≤ c * ‖x‖^2} := by
      ext y
      simp [sector, ha, and_comm]
    rw [h, hsec x hx' hb hc hc1, ThreeRadialVolume.profile,
      indicator_of_mem (mem_Ioc.mpr ⟨hx', hxa⟩)]
    congr 1
    ring
  · have h : Prod.mk x ⁻¹' sector a b c = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hxa (le_min hy.2.2.1 (hy.1.trans hy.2.2.2))
    rw [h, measure_empty, ThreeRadialVolume.profile, indicator_of_notMem
      (show ‖x‖ ∉ Ioc 0 (min a b) from fun ht => hxa ht.2), mul_zero, ENNReal.ofReal_zero]

/-- Fubini separates the mark without dividing by the threshold. -/
theorem sector_integral (a : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hsec : Sections b c) :
    volume (sector a b c) =
      ENNReal.ofReal (c * ∫ x : E, ThreeRadialVolume.profile (min a b) b ‖x‖) := by
  have hn : 0 ≤ᵐ[volume] (fun x : E => c * ThreeRadialVolume.profile (min a b) b ‖x‖) :=
    Filter.Eventually.of_forall fun _ =>
      mul_nonneg hc (ThreeRadialVolume.profile_nonneg (min_le_right _ _) _)
  have hi := (ThreeRadialVolume.profile_integrable (min a b) b).const_mul c
  rw [Measure.volume_eq_prod, Measure.prod_apply (sector_measurable a b c),
    lintegral_congr_ae (section_ae a hc hc1 hsec),
    ← ofReal_integral_eq_lintegral_ofReal hi hn, integral_const_mul]

/-- Proportionality on every lower rectangle, including unordered or
negative thresholds for either length. -/
theorem sector_scale (a b : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hsec : Sections b c) (hfull : Sections b 1) :
    volume (sector a b c) = ENNReal.ofReal c * volume (sector a b 1) := by
  rw [sector_integral a hc hc1 hsec, sector_integral a zero_le_one le_rfl hfull,
    one_mul, ENNReal.ofReal_mul hc]

/-- Marked frame volume for 0 ≤ a ≤ b and the full closed range 0 ≤ c ≤ 1. -/
theorem sector_volume (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hsec : Sections b c) :
    volume (sector a b c) = ENNReal.ofReal (c * π^2 * (a^4 * b^2 - 2 * a^6 / 3)) := by
  rw [sector_integral a hc hc1 hsec, min_eq_left hab, ThreeRadialVolume.radial ha b,
    mul_assoc c]

theorem sector_real (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hsec : Sections b c) :
    (volume (sector a b c)).toReal = c * π^2 * (a^4 * b^2 - 2 * a^6 / 3) := by
  have hn : 0 ≤ π^2 * (a^4 * b^2 - 2 * a^6 / 3) := by
    rw [← ThreeRadialVolume.radial ha b]
    exact integral_nonneg (fun _ => ThreeRadialVolume.profile_nonneg hab _)
  rw [sector_volume ha hab hc hc1 hsec, mul_assoc c, ENNReal.toReal_ofReal (mul_nonneg hc hn)]

end

end GrossCrossings.Directional.ThreeAngleVolume
