import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Rectangles in the ratio and product coordinates of a primitive frame

Write `r ≤ s` for the two lengths. On the region `r*s^2 ≤ 1`, imposing
`r/s ≤ v` and `r*s^2 ≤ w` gives the smaller of two bounds on `r`.
We integrate the real density after the primitive-frame formula, keeping
the integral over the third coordinate explicit. No frame count or
arithmetic transfer is assumed to have been formalized here.
-/

namespace GrossCrossings.Directional.ThreeUniformBox

open Set MeasureTheory

noncomputable section

def cap (v w s : ℝ) : ℝ := min (v*s) (w/s^2)

def slice (v w s : ℝ) : ℝ := s * ∫ r in Icc 0 (cap v w s), r^3

def mass (v w Z : ℝ) : ℝ := 12 / Z * ∫ s in Ioi 0, slice v w s

def box (c v w Z : ℝ) : ℝ :=
  12 / Z * ∫ s in Ioi 0, s * ∫ r in Icc 0 (cap v w s), r^3 * ∫ _ in Icc 0 c, (1 : ℝ)

variable {r s v w c T Z : ℝ}

theorem cap_nonneg (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : 0 ≤ s) : 0 ≤ cap v w s :=
  le_min (mul_nonneg hv hs) (div_nonneg hw (sq_nonneg s))

/-- The order and product bounds are already present in the capped slice. -/
theorem mem_cap_iff (hs : 0 < s) (hv : v ≤ 1) (hw : w ≤ 1) :
    r ∈ Icc 0 (cap v w s) ↔
      0 ≤ r ∧ r ≤ s ∧ r*s^2 ≤ 1 ∧ r/s ≤ v ∧ r*s^2 ≤ w := by
  rw [mem_Icc, cap, le_min_iff, le_div_iff₀ (sq_pos_of_pos hs), div_le_iff₀ hs]
  exact ⟨fun ⟨h, h₁, h₂⟩ => ⟨h, h₁.trans (mul_le_of_le_one_left hs.le hv),
    h₂.trans hw, h₁, h₂⟩, fun ⟨h, _, _, h₁, h₂⟩ => ⟨h, h₁, h₂⟩⟩

theorem cap_left (hv : 0 ≤ v) (h : v*T^3 = w) (hs : 0 < s) (hst : s ≤ T) :
    cap v w s = v*s := by
  apply min_eq_left
  rw [le_div_iff₀ (sq_pos_of_pos hs), mul_assoc, ← pow_succ', ← h]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hst _) hv

theorem cap_right (hv : 0 ≤ v) (h : v*T^3 = w) (hT : 0 < T) (hts : T ≤ s) :
    cap v w s = w/s^2 := by
  apply min_eq_right
  rw [div_le_iff₀ (sq_pos_of_pos (hT.trans_le hts)), mul_assoc, ← pow_succ', ← h]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hts _) hv

theorem slice_eq (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : 0 ≤ s) :
    slice v w s = s * (cap v w s)^4 / 4 := by
  rw [slice, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (cap_nonneg hv hw hs), integral_pow]
  norm_num
  ring

/-- Both pieces have the same mass. We prove convergence at infinity
before adding the two pieces. -/
theorem split (hv : 0 ≤ v) (hT : 0 < T) (h : v*T^3 = w) :
    IntegrableOn (slice v w) (Ioi 0) ∧
    (∫ s in Ioc 0 T, slice v w s) = v^2*w^2/24 ∧
    (∫ s in Ioi T, slice v w s) = v^2*w^2/24 := by
  have hw : 0 ≤ w := h ▸ mul_nonneg hv (by positivity)
  have h₁ : EqOn (slice v w) (fun s => v^4/4 * s^5) (Ioc 0 T) := by
    intro s hs
    rw [slice_eq hv hw hs.1.le, cap_left hv h hs.1 hs.2]
    ring
  have h₂ : EqOn (slice v w) (fun s => w^4/4 * s^(-7:ℝ)) (Ioi T) := by
    intro s hs
    have hs' : 0 < s := lt_trans hT hs
    rw [slice_eq hv hw hs'.le, cap_right hv h hT (le_of_lt hs)]
    dsimp only
    rw [Real.rpow_neg hs'.le, show s^(7:ℝ) = s^(7:ℕ) by norm_cast]
    field_simp
  have he : (-7 : ℝ) < -1 := by norm_num
  have h₃ : IntegrableOn (slice v w) (Ioc 0 T) :=
    ((show Continuous (fun s : ℝ => v^4/4 * s^5) by fun_prop).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).congr_fun h₁.symm measurableSet_Ioc
  have h₄ : IntegrableOn (slice v w) (Ioi T) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt he hT).const_mul (w^4/4))
      h₂.symm measurableSet_Ioi
  refine ⟨?_, ?_, ?_⟩
  · rw [← Ioc_union_Ioi_eq_Ioi hT.le]
    exact h₃.union h₄
  · rw [setIntegral_congr_fun measurableSet_Ioc h₁, ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_const_mul, integral_pow, ← h]
    norm_num
    ring
  · rw [setIntegral_congr_fun measurableSet_Ioi h₂, MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt he hT, show (-7:ℝ) + 1 = -6 by norm_num,
      Real.rpow_neg hT.le, show T^(6:ℝ) = T^(6:ℕ) by norm_cast, ← h]
    field_simp
    ring

/-- The positive switch point in the length variable. -/
theorem switch_point (hv : 0 < v) (hw : 0 < w) :
    ∃ T : ℝ, 0 < T ∧ v*T^3 = w := by
  refine ⟨(w/v)^((3:ℝ)⁻¹), by positivity, ?_⟩
  rw [show ((w/v)^((3:ℝ)⁻¹))^3 = w/v by
    simpa using Real.rpow_inv_natCast_pow (div_nonneg hw.le hv.le) (by decide : (3:ℕ) ≠ 0)]
  exact mul_div_cancel₀ _ hv.ne'

theorem slice_integral (hv : 0 ≤ v) (hw : 0 ≤ w) :
    (∫ s in Ioi 0, slice v w s) = v^2*w^2/12 := by
  rcases hv.eq_or_lt with hv0 | hv'
  · subst v
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0:ℝ)) ?_]
    · simp
    intro s hs
    rw [slice_eq le_rfl hw (le_of_lt hs), cap, zero_mul,
      min_eq_left (div_nonneg hw (sq_nonneg s))]
    simp
  rcases hw.eq_or_lt with hw0 | hw'
  · subst w
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0:ℝ)) ?_]
    · simp
    intro s hs
    rw [slice_eq hv le_rfl (le_of_lt hs), cap, zero_div,
      min_eq_right (mul_nonneg hv (le_of_lt hs))]
    simp
  obtain ⟨T, hT, ht⟩ := switch_point hv' hw'
  obtain ⟨hi, hi₁, hi₂⟩ := split hv hT ht
  rw [← Ioc_union_Ioi_eq_Ioi hT.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hT.le)), hi₁, hi₂]
  ring

theorem mass_eq (hv : 0 ≤ v) (hw : 0 ≤ w) (Z : ℝ) :
    mass v w Z = v^2*w^2 / Z := by
  rw [mass, slice_integral hv hw]
  ring

theorem box_eq (hc : 0 ≤ c) (hv : 0 ≤ v) (hw : 0 ≤ w) (Z : ℝ) :
    box c v w Z = c*v^2*w^2 / Z := by
  have ha : (∫ _ in Icc 0 c, (1 : ℝ)) = c := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hf (s : ℝ) :
      s * (∫ r in Icc 0 (cap v w s), r^3 * ∫ _ in Icc 0 c, (1 : ℝ)) = slice v w s * c := by
    simp_rw [ha]
    rw [MeasureTheory.integral_mul_const, slice, mul_assoc]
  unfold box
  simp_rw [hf]
  rw [MeasureTheory.integral_mul_const, slice_integral hv hw]
  ring

theorem normalized (hc : 0 ≤ c) (hv : 0 ≤ v) (hw : 0 ≤ w) (hZ : 0 < Z) :
    box c v w Z / mass 1 1 Z = c*v^2*w^2 := by
  rw [box_eq hc hv hw, mass_eq zero_le_one zero_le_one]
  field_simp

/-- The original constraints, with strictly positive lengths. -/
def event (c v w Z : ℝ) : ℝ :=
  12 / Z * ∫ s in Ioi 0, s *
    ∫ r in {r : ℝ | 0 < r ∧ r ≤ s ∧ r*s^2 ≤ 1 ∧ r/s ≤ v ∧ r*s^2 ≤ w},
      r^3 * ∫ _ in {t : ℝ | t ∈ Icc 0 1 ∧ t ≤ c}, (1 : ℝ)

theorem event_box (hc : c ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1) (Z : ℝ) :
    event c v w Z = box c v w Z := by
  have hangle : {t : ℝ | t ∈ Icc 0 1 ∧ t ≤ c} = Icc 0 c := by
    ext t
    exact ⟨fun ⟨h, ht⟩ => ⟨h.1, ht⟩, fun h => ⟨⟨h.1, h.2.trans hc⟩, h.2⟩⟩
  unfold event box
  rw [hangle]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro s hs
  have hslice : {r : ℝ | 0 < r ∧ r ≤ s ∧ r*s^2 ≤ 1 ∧ r/s ≤ v ∧ r*s^2 ≤ w} =
      Ioc 0 (cap v w s) := by
    ext r
    exact ⟨fun ⟨hr, h⟩ => ⟨hr, ((mem_cap_iff hs hv hw).mpr ⟨hr.le, h⟩).2⟩,
      fun ⟨hr, h⟩ => ⟨hr, ((mem_cap_iff hs hv hw).mp ⟨hr.le, h⟩).2⟩⟩
  dsimp only
  rw [hslice, integral_Icc_eq_integral_Ioc (y := cap v w s)]

theorem event_eq (hc : c ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hw : w ∈ Icc (0:ℝ) 1) (Z : ℝ) :
    event c v w Z = c*v^2*w^2 / Z := by
  rw [event_box hc.2 hv.2 hw.2, box_eq hc.1 hv.1 hw.1]

/-- The normalized lower-box probabilities in the slope, squared ratio
and squared product coordinates are exactly Euclidean box volumes. -/
theorem uniform (hc : c ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hw : w ∈ Icc (0:ℝ) 1) (hZ : 0 < Z) :
    event c (Real.sqrt v) (Real.sqrt w) Z / event 1 1 1 Z = c*v*w := by
  have h₁ : (1 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : Real.sqrt t ∈ Icc (0:ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, by simpa using Real.sqrt_le_sqrt h.2⟩
  rw [event_eq hc (hs hv) (hs hw), event_eq h₁ h₁ h₁, Real.sq_sqrt hv.1, Real.sq_sqrt hw.1]
  field_simp

end

end GrossCrossings.Directional.ThreeUniformBox
