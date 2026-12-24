import GrossCrossings.Directional.WindowTransferFixed

/-!
# Completeness of the angular coordinates and measurability on the limit

These statements allow zero cosines. Signs of the second and third
vectors are free once the first direction is fixed. A measurable version
for the limiting law is obtained only after the continuity argument.
-/

noncomputable section

namespace GrossCrossings.Directional.WindowFixed

open MeasureTheory Filter Topology Set

private theorem sign_of_abs {u a : ℝ} (h : |u| = |a|) :
    ∃ x : ℝ, x ^ 2 = 1 ∧ u = x * a := by
  rcases abs_eq_abs.mp h with h|h
  · exact ⟨1, by norm_num, by simpa using h⟩
  · exact ⟨-1, by norm_num, by simpa using h⟩

/-- The three absolute cosines and one product are a complete invariant
of the edge signs under independent changes of vector signs. -/
theorem complete {a b c u v w : ℝ} :
    (|u| = |a| ∧ |v| = |b| ∧ |w| = |c| ∧ u * v * w = a * b * c) ↔
      ∃ x y : ℝ, x ^ 2 = 1 ∧ y ^ 2 = 1 ∧
        u = x * a ∧ v = y * b ∧ w = (x * y) * c := by
  constructor
  · rintro ⟨ha,hb,hc,hp⟩
    obtain ⟨x,hx,rfl⟩ := sign_of_abs ha
    obtain ⟨y,hy,rfl⟩ := sign_of_abs hb
    obtain ⟨z,hz,wz⟩ := sign_of_abs hc
    by_cases h₁ : a = 0
    · refine ⟨y*z,y, by rw [mul_pow,hy,hz,one_mul], hy, by simp [h₁], rfl, ?_⟩
      rw [show y * z * y = y^2 * z by ring, hy, one_mul, wz]
    by_cases h₂ : b = 0
    · refine ⟨x,x*z,hx, by rw [mul_pow,hx,hz,one_mul], rfl, by simp [h₂], ?_⟩
      rw [show x * (x * z) = x^2 * z by ring, hx, one_mul, wz]
    refine ⟨x,y,hx,hy,rfl,rfl,?_⟩
    apply mul_left_cancel₀ (mul_ne_zero h₁ h₂)
    calc
      _ = (x * y) * (x * a * (y * b) * w) := by
        rw [show x * y * (x * a * (y * b) * w) = x ^ 2 * y ^ 2 * (a * b * w) by ring,
          hx, hy, one_mul, one_mul]
      _ = _ := by rw [hp]; ring
  · rintro ⟨x,y,hx,hy,rfl,rfl,rfl⟩
    have ax : |x| = 1 := by simpa [Real.sqrt_sq_eq_abs] using congrArg Real.sqrt hx
    have ay : |y| = 1 := by simpa [Real.sqrt_sq_eq_abs] using congrArg Real.sqrt hy
    refine ⟨by rw [abs_mul,ax,one_mul], by rw [abs_mul,ay,one_mul],
      by rw [abs_mul,abs_mul,ax,ay,one_mul,one_mul], ?_⟩
    rw [show x * a * (y * b) * (x * y * c) = x ^ 2 * y ^ 2 * (a*b*c) by ring,
      hx, hy, one_mul, one_mul]

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Any values at the exceptional shapes are allowed. -/
theorem ae_observe {μ : Measure X} {f : X → Observation}
    (hf : ∀ᵐ x ∂μ, ContinuousAt f x) : AEMeasurable f μ := by
  classical
  let bad := {x | ¬ ContinuousAt f x}
  let U := (toMeasurable μ bad)ᶜ
  have hU : MeasurableSet U := (measurableSet_toMeasurable μ bad).compl
  have h : ContinuousOn f U := by
    intro x hx
    have hx' : ContinuousAt f x := by
      by_contra ha
      exact hx (subset_toMeasurable μ bad (show x ∈ bad from ha))
    exact hx'.continuousWithinAt
  refine ⟨U.piecewise f 0, h.measurable_piecewise continuous_zero.continuousOn hU, ?_⟩
  have hae : ∀ᵐ x ∂μ, x ∈ U := by
    rw [ae_iff]
    simp only [U, mem_compl_iff, not_not]
    change μ (toMeasurable μ bad) = 0
    rw [measure_toMeasurable]
    exact ae_iff.mp hf
  filter_upwards [hae] with x hx
  exact (piecewise_eq_of_mem _ _ _ hx).symm

end GrossCrossings.Directional.WindowFixed
