import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# Changing coordinates in the two conditional box laws

The inputs are lower-orthant probabilities in the original coordinates.
The conclusions give closed boxes of the powered coordinates, including
threshold zero. Null exceptions are allowed in the original measure.
The geometric calculation of those input probabilities is separate.
-/

namespace GrossCrossings.Directional.ThreePoweredBox

open Set MeasureTheory ProbabilityTheory Filter

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {D : Set Ω} {f g s t U : Ω → ℝ} {X Y c b : ℝ}

/-- The closed lower box in three real coordinates. -/
def closedBox (f g U : Ω → ℝ) (X Y c : ℝ) : Set Ω :=
  {ω | f ω ∈ Icc 0 X ∧ g ω ∈ Icc 0 Y ∧ U ω ∈ Icc 0 c}

/-- Pass from ratios of real masses to the conditional measure. -/
theorem conditional_real (μ : Measure Ω) (hD : MeasurableSet D) (A : Set Ω) :
    (μ[|D]).real A = μ.real (D ∩ A) / μ.real D := by
  simp only [Measure.real, cond_apply hD, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_mul_inv, mul_comm]

/-- Extract the nonnegative root inside the unit interval. -/
theorem root_in_unit {n : ℕ} (hn : n ≠ 0) (hX : X ∈ Icc (0 : ℝ) 1) :
    ∃ x : ℝ, x ∈ Icc (0 : ℝ) 1 ∧ x ^ n = X := by
  exact ⟨X ^ ((n : ℝ)⁻¹), ⟨Real.rpow_nonneg hX.1 _,
    Real.rpow_le_one hX.1 hX.2 (by positivity)⟩, Real.rpow_inv_natCast_pow hX.1 hn⟩

private theorem mem_power {a x : ℝ} {n : ℕ} (hn : n ≠ 0) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    a ^ n ∈ Icc 0 (x ^ n) ↔ a ≤ x := by
  rw [mem_Icc, and_iff_right (pow_nonneg ha n), pow_le_pow_iff_left₀ ha hx hn]

/-- Conditioning preserves the ambient null exceptions. Any positive
integral powers are allowed and the third coordinate is left unchanged. -/
theorem powered_box {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hsupp : ∀ᵐ ω ∂μ, 0 ≤ f ω ∧ 0 ≤ g ω ∧ 0 ≤ U ω)
    (hlaw : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
      (μ[|D]).real {ω | f ω ≤ x ∧ g ω ≤ y ∧ U ω ≤ z} = z * x ^ m * y ^ n)
    (hX : X ∈ Icc (0 : ℝ) 1) (hY : Y ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    (μ[|D]).real (closedBox (fun ω => f ω ^ m) (fun ω => g ω ^ n) U X Y c) = X * Y * c := by
  obtain ⟨x, hx, rfl⟩ := root_in_unit hm hX
  obtain ⟨y, hy, rfl⟩ := root_in_unit hn hY
  calc
    _ = (μ[|D]).real {ω | f ω ≤ x ∧ g ω ≤ y ∧ U ω ≤ c} := by
      apply measureReal_congr
      apply cond_absolutelyContinuous.ae_eq
      filter_upwards [hsupp] with ω hω
      apply propext
      change f ω ^ m ∈ Icc 0 (x ^ m) ∧ g ω ^ n ∈ Icc 0 (y ^ n) ∧ U ω ∈ Icc 0 c ↔
        f ω ≤ x ∧ g ω ≤ y ∧ U ω ≤ c
      rw [mem_power hm hω.1 hx.1, mem_power hn hω.2.1 hy.1, mem_Icc, and_iff_right hω.2.2]
    _ = _ := by rw [hlaw x hx y hy c hc]; ring

/-- Conditional on the product cut, square both the ratio and the product. -/
theorem product_box
    (hs : ∀ᵐ ω ∂μ, 0 < s ω) (ht : ∀ᵐ ω ∂μ, 0 < t ω)
    (hU : ∀ᵐ ω ∂μ, U ω ∈ Icc (0 : ℝ) 1)
    (hlaw : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
      (μ[|{ω | s ω * t ω ^ 2 ≤ 1}]).real
        {ω | s ω / t ω ≤ x ∧ s ω * t ω ^ 2 ≤ y ∧ U ω ≤ z} = z * x ^ 2 * y ^ 2)
    (hX : X ∈ Icc (0 : ℝ) 1) (hY : Y ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    (μ[|{ω | s ω * t ω ^ 2 ≤ 1}]).real
      (closedBox (fun ω => (s ω / t ω) ^ 2) (fun ω => (s ω * t ω ^ 2) ^ 2) U X Y c)
      = X * Y * c := by
  refine powered_box (f := fun ω => s ω / t ω) (g := fun ω => s ω * t ω ^ 2)
    (by decide : 2 ≠ (0 : ℕ)) (by decide : 2 ≠ (0 : ℕ)) ?_ hlaw hX hY hc
  filter_upwards [hs, ht, hU] with ω hsω htω hUω
  exact ⟨div_nonneg hsω.le htω.le, mul_nonneg hsω.le (sq_nonneg _), hUω.1⟩

/-- Conditional on the second length cut, take the fourth and sixth
powers. The change of coordinates only needs b > 0. In the Haar
application the input law is available for 0 < b ≤ 1. -/
theorem second_box (hb : 0 < b)
    (hs : ∀ᵐ ω ∂μ, 0 < s ω) (ht : ∀ᵐ ω ∂μ, 0 < t ω)
    (hU : ∀ᵐ ω ∂μ, U ω ∈ Icc (0 : ℝ) 1)
    (hlaw : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
      (μ[|{ω | t ω ≤ b}]).real
        {ω | s ω / t ω ≤ x ∧ t ω ≤ b * y ∧ U ω ≤ z} = z * x ^ 4 * y ^ 6)
    (hX : X ∈ Icc (0 : ℝ) 1) (hY : Y ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    (μ[|{ω | t ω ≤ b}]).real
      (closedBox (fun ω => (s ω / t ω) ^ 4) (fun ω => (t ω / b) ^ 6) U X Y c)
      = X * Y * c := by
  refine powered_box (f := fun ω => s ω / t ω) (g := fun ω => t ω / b)
    (by decide : 4 ≠ (0 : ℕ)) (by decide : 6 ≠ (0 : ℕ)) ?_ ?_ hX hY hc
  · filter_upwards [hs, ht, hU] with ω hsω htω hUω
    exact ⟨div_nonneg hsω.le htω.le, div_nonneg htω.le hb.le, hUω.1⟩
  · intro x hx y hy z hz
    simp only [div_le_iff₀ hb, mul_comm y b]
    exact hlaw x hx y hy z hz

end

end GrossCrossings.Directional.ThreePoweredBox
