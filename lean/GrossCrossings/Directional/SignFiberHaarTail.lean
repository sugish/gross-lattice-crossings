import GrossCrossings.Directional.SignFiberHaarDensity

/-!
# The exact cost of a height cutoff in the reduced Haar integral

The density calculation gives mass 3/(πH) to the omitted region y > H
for H ≥ 1. A bound on a conditional statistic is needed only on this
region. It may depend on both the shear and the shortest length.

Section 6 of `poisson-fiber-law.md` uses M = 2^(m-1) and H = M^4.
Its conditional bound from (III) and (IV) remains an input. This file
evaluates the resulting absolute error in the normalized shape integral.
-/

namespace GrossCrossings.Directional.SignFiberHaarTail

open SignFiberHaarDensity MeasureTheory Real Set

noncomputable section

variable {H M C : ℝ}

/-- The boundary y = H belongs to the retained region. -/
theorem tail_mass (hH : 1 ≤ H) :
    3 / π * (∫ y : ℝ in Ioi H, ∫ _x in slice y, 1 / y ^ 2) = 3 / (π * H) := by
  have hpos := zero_lt_one.trans_le hH
  have hb := length_mem hH
  have h := cusp_mass hb.1 hb.2
  rw [div_pow, one_pow, sq_sqrt hpos.le, one_div_one_div] at h
  rw [h]
  ring

/-- Exact M⁻⁴ shape mass in the factorial comparison. -/
theorem fourth_mass (hM : 1 ≤ M) :
    3 / π * (∫ y : ℝ in Ioi (M ^ 4), ∫ _x in slice y, 1 / y ^ 2) =
      (3 / π) * (M ^ 4)⁻¹ := by
  rw [tail_mass (one_le_pow₀ hM)]
  ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A horizontal integral of the test conditional on shape. The arguments
of g are the shear and the shortest length, respectively. -/
def horizontal (g : ℝ → ℝ → V) (y : ℝ) : V :=
  ∫ x in slice y, (1 / y ^ 2) • g x (1 / √y)

variable {g : ℝ → ℝ → V}

private theorem horizontal_bound {y : ℝ} (hy : 1 ≤ y)
    (hg : ∀ x ∈ slice y, ‖g x (1 / √y)‖ ≤ C) :
    ‖horizontal g y‖ ≤ 1 / y ^ 2 * C := by
  have he : ‖horizontal g y‖ ≤ 1 / y ^ 2 * C *
      (volume.restrict (slice y)).real univ := by
    have : IsFiniteMeasure (volume.restrict (slice y)) := by
      rw [slice_above_one hy]
      infer_instance
    apply norm_integral_le_of_norm_le_const
    filter_upwards [ae_restrict_mem (show MeasurableSet (slice y) by
      rw [slice_above_one hy]; exact measurableSet_Icc)] with x hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / y ^ 2)]
    exact mul_le_mul_of_nonneg_left (hg x hx) (by positivity)
  rwa [measureReal_restrict_apply_univ, slice_width hy, mul_one] at he

/-- A uniform bound for the conditional expectation costs exactly that
bound times the normalized mass of the discarded shapes. -/
theorem tail_bound (hH : 1 ≤ H)
    (hg : ∀ y : ℝ, H < y → ∀ x ∈ slice y, ‖g x (1 / √y)‖ ≤ C) :
    ‖(3 / π) • (∫ y in Ioi H, horizontal g y)‖ ≤ 3 / (π * H) * C := by
  have hp := zero_lt_one.trans_le hH
  have hv : (∫ y in Ioi H, 1 / y ^ 2) = 1 / H := by
    rw [← integral_Ici_eq_integral_Ioi, vertical_integral hp]
  have hi : Integrable (fun y : ℝ ↦ 1 / y ^ 2) (volume.restrict (Ioi H)) := by
    by_contra h
    exact (one_div_pos.mpr hp).ne' (hv.symm.trans (integral_undef h))
  have ht : ‖∫ y in Ioi H, horizontal g y‖ ≤ ∫ y in Ioi H, 1 / y ^ 2 * C := by
    apply norm_integral_le_of_norm_le (hi.mul_const C)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact horizontal_bound (hH.trans hy.le) (hg y hy)
  rw [integral_mul_const, hv] at ht
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 3 / π)]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 3 / π)).trans_eq (by ring)

/-- Difference of the full integral and the actual truncated integral. -/
theorem truncation_error (hH : 1 ≤ H) (hi : IntegrableOn (horizontal g) (Ioi 0))
    (hg : ∀ y : ℝ, H < y → ∀ x ∈ slice y, ‖g x (1 / √y)‖ ≤ C) :
    ‖(3 / π) • (∫ y in Ioi 0, horizontal g y) -
      (3 / π) • (∫ y in Ioc 0 H, horizontal g y)‖ ≤ 3 / (π * H) * C := by
  have hp := zero_le_one.trans hH
  have he := setIntegral_union (μ := volume) Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hp))
  rw [Ioc_union_Ioi_eq_Ioi hp] at he
  rw [he, smul_add, add_sub_cancel_left]
  exact tail_bound hH hg

/-- The auxiliary conditional estimate is required only at s < M⁻². -/
theorem fourth_error (hM : 1 ≤ M) (hi : IntegrableOn (horizontal g) (Ioi 0))
    (hg : ∀ s ∈ Ioo (0 : ℝ) (1 / M ^ 2), ∀ x : ℝ, |x| ≤ 1 / 2 → ‖g x s‖ ≤ C) :
    ‖(3 / π) • (∫ y in Ioi 0, horizontal g y) -
      (3 / π) • (∫ y in Ioc 0 (M ^ 4), horizontal g y)‖ ≤ 3 / (π * M ^ 4) * C := by
  apply truncation_error (one_le_pow₀ hM) hi
  intro y hy x hx
  have hpos := zero_lt_one.trans_le hM
  have hy' : 0 < y := (pow_pos hpos 4).trans hy
  have hs : M ^ 2 < √y := by
    have h := sqrt_lt_sqrt (pow_nonneg hpos.le 4) hy
    rwa [show M ^ 4 = (M ^ 2) ^ 2 by ring, sqrt_sq (sq_nonneg M)] at h
  exact hg _ ⟨by positivity, one_div_lt_one_div_of_lt (by positivity) hs⟩ x hx.2

/-- The 16 in the constant comes from the quotient by global sign. -/
theorem exponential_cost (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) :
    3 / (π * ((2 : ℝ) ^ (m - 1)) ^ 4) * exp ((log 2 + ε) * m) =
      48 / π * exp (-(3 * log 2 - ε) * m) := by
  let M := (2 : ℝ) ^ (m - 1)
  have hp : 0 < M := by unfold M; positivity
  have he : exp ((log 2 + ε) * m) / M ^ 4 =
      16 * exp (-(3 * log 2 - ε) * m) := by
    calc
      _ = exp ((log 2 + ε) * m - log (M ^ 4)) := by
        rw [exp_sub, exp_log (by positivity : 0 < M ^ 4)]
      _ = exp (4 * log 2 + -(3 * log 2 - ε) * m) := by
        congr 1
        unfold M
        rw [log_pow, log_pow, Nat.cast_sub hm, Nat.cast_one]
        push_cast
        ring
      _ = _ := by
        rw [exp_add, show exp (4 * log 2) = 16 by
          norm_num [show exp (4 * log 2) = (2 : ℝ) ^ 4 by
            rw [← exp_log (by norm_num : (0 : ℝ) < 2 ^ 4), log_pow]; norm_num]]
  change 3 / (π * M ^ 4) * _ = _
  calc
    _ = (3 / π) * (exp ((log 2 + ε) * m) / M ^ 4) := by ring
    _ = _ := by rw [he]; ring

/-- The height cutoff costs an exponentially small absolute error when
ε < 3 log 2, uniformly for a test obeying the conditional estimate. -/
theorem window_error (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : ε < 3 * log 2)
    (hi : IntegrableOn (horizontal g) (Ioi 0))
    (hg : ∀ s ∈ Ioo (0 : ℝ) (1 / ((2 : ℝ) ^ (m - 1)) ^ 2),
      ∀ x : ℝ, |x| ≤ 1 / 2 → ‖g x s‖ ≤ exp ((log 2 + ε) * m)) :
    0 < 3 * log 2 - ε ∧
    ‖(3 / π) • (∫ y in Ioi 0, horizontal g y) -
      (3 / π) • (∫ y in Ioc 0 (((2 : ℝ) ^ (m - 1)) ^ 4), horizontal g y)‖ ≤
      48 / π * exp (-(3 * log 2 - ε) * m) :=
  ⟨sub_pos.mpr hε, (fourth_error (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hi hg).trans_eq
    (exponential_cost m hm ε)⟩

end

end GrossCrossings.Directional.SignFiberHaarTail
