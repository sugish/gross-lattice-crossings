import GrossCrossings.Directional.SharpWindowGrid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Integer obstruction for a continuous limiting comparison law

Use the unit-width comparison values as the random variable and the
normalized source weights as the probability weights. One weak limit
then handles every fixed width. A uniform upper bound on the first
moment is a separate hypothesis. No convergence of that moment is used.
-/

namespace GrossCrossings.Directional.SharpWindow.Grid

open Filter Finset MeasureTheory Real
open scoped Topology
noncomputable section

variable {a b ℓ C : ℝ} {μ : Measure ℝ}

/-- A bounded continuous minorant of the distance from ℓx to the integers. -/
def sineTest (ℓ x : ℝ) := |sin (ℓ*x*π)| / π

theorem sineTest_continuous (ℓ : ℝ) : Continuous (sineTest ℓ) := by
  unfold sineTest
  fun_prop

theorem sineTest_nonneg (ℓ x : ℝ) : 0 ≤ sineTest ℓ x :=
  div_nonneg (abs_nonneg _) pi_pos.le

theorem sineTest_bound (ℓ x : ℝ) : |sineTest ℓ x| ≤ 1 / π := by
  rw [abs_of_nonneg (sineTest_nonneg ℓ x)]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) pi_pos.le

theorem sineTest_le (ℓ x : ℝ) (k : ℕ) : sineTest ℓ x ≤ |(k:ℝ) - ℓ*x| := by
  have h : |sin ((k:ℝ)*π - ℓ*x*π)| ≤ |(k:ℝ)*π - ℓ*x*π| := Real.abs_sin_le_abs
  rw [sin_nat_mul_pi_sub, abs_neg, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, ← sub_mul, abs_mul, abs_of_pos pi_pos] at h
  exact (div_le_iff₀ pi_pos).mpr h

theorem integral_sineTest_pos [IsProbabilityMeasure μ] [NullSingletonClass μ] (hℓ : 0 < ℓ) :
    0 < ∫ x, sineTest ℓ x ∂μ := by
  have hint : Integrable (sineTest ℓ) μ := by
    refine (integrable_const (1 / π)).mono' (sineTest_continuous ℓ).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact sineTest_bound _ _
  have ha : ∀ᵐ x ∂μ, ∀ n : ℤ, x ≠ (n:ℝ)/ℓ := by
    refine ae_all_iff.mpr fun n => ae_iff.mpr ?_
    simp
  have hn : ∀ᵐ x ∂μ, sineTest ℓ x ≠ 0 := by
    filter_upwards [ha] with x hx
    refine div_ne_zero (abs_ne_zero.mpr ?_) pi_pos.ne'
    intro h
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp h
    apply hx n
    rw [eq_div_iff hℓ.ne', mul_comm]
    exact (mul_right_cancel₀ pi_pos.ne' hn).symm
  have hz : 0 ≤ᵐ[μ] sineTest ℓ := Eventually.of_forall (sineTest_nonneg ℓ)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hz) fun h => ?_
  have he := (integral_eq_zero_iff_of_nonneg_ae hz hint).mp h.symm
  obtain ⟨_, hx, hne⟩ := (he.and hn).exists
  exact hne hx

variable (G : Grid)

/-- Weighted mean on the unit-width comparison values. -/
def meanL (f : ℝ → ℝ) :=
  (∑ i ∈ G.sources, G.W i * f (G.L 0 1 i.1)) / (∑ i ∈ G.sources, G.W i)

theorem L_width (a b : ℝ) (D : ℕ) : G.L a b D = (b-a) * G.L 0 1 D := by
  simp only [L, sub_zero, one_mul, mul_div_assoc, mul_assoc]

private theorem sineSum_le (k : Label → ℕ) (a b : ℝ) :
    (∑ i ∈ G.sources, G.W i * sineTest (b-a) (G.L 0 1 i.1)) ≤
      ∑ i ∈ G.sources, G.W i * |(k i:ℝ) - G.L a b i.1| := by
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (G.W_nonneg i hi)
  rw [G.L_width a b]
  exact sineTest_le _ _ _

private theorem sineSum_le_denominator (hab : a < b) :
    (∑ i ∈ G.sources, G.W i * sineTest (b-a) (G.L 0 1 i.1)) ≤ G.denominator a b := by
  refine (G.sineSum_le (fun _ => 0) a b).trans (sum_le_sum fun i hi => ?_)
  have hl : 0 ≤ G.L a b i.1 :=
    mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) G.X_pos.le)
      (Nat.cast_nonneg _)) (G.total_nonneg _)
  rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hl]

/-- Finite obstruction. A positive test average automatically ensures
that the sharp denominator is positive. -/
theorem sineMean_le_relativeError (hab : a < b)
    (hmax : G.meanL id ≤ C) (hp : 0 < G.meanL (sineTest (b-a))) :
    0 < G.denominator a b ∧
      G.meanL (sineTest (b-a)) / ((b-a)*C) ≤ G.relativeError a b := by
  have hw : 0 < ∑ i ∈ G.sources, G.W i := by
    refine lt_of_le_of_ne (sum_nonneg G.W_nonneg) (fun hz => ?_)
    simp [meanL, ← hz] at hp
  have ht := (lt_div_iff₀ hw).mp hp
  rw [zero_mul] at ht
  have hd := ht.trans_le (G.sineSum_le_denominator hab)
  have hbound : G.denominator a b ≤ (∑ i ∈ G.sources, G.W i) * ((b-a)*C) := by
    have h := (div_le_iff₀ hw).mp hmax
    calc
      _ = (b-a) * (∑ i ∈ G.sources, G.W i * id (G.L 0 1 i.1)) := by
        rw [denominator, mul_sum]
        exact sum_congr rfl fun i _ => by rw [id_eq, G.L_width a b, mul_left_comm]
      _ ≤ (b-a) * (C * ∑ i ∈ G.sources, G.W i) :=
        mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab.le)
      _ = _ := by ring
  refine ⟨hd, ?_⟩
  rw [meanL, div_div, relativeError]
  refine (div_le_div_of_nonneg_left ?_ hd hbound).trans
    (div_le_div_of_nonneg_right (G.sineSum_le (G.K a b) a b) hd.le)
  exact sum_nonneg fun i hi => mul_nonneg (G.W_nonneg i hi) (sineTest_nonneg _ _)

section Limit

variable {α : Type*} {𝓕 : Filter α} (g : α → Grid)

/-- Weak convergence of the weighted laws, tested on bounded continuous
real functions only. -/
def WeakL (𝓕 : Filter α) (μ : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → (∃ M : ℝ, ∀ x, |f x| ≤ M) →
    Tendsto (fun y => (g y).meanL f) 𝓕 (𝓝 (∫ x, f x ∂μ))

/-- A single test suffices. Taking the liminf in the extended reals
allows divergence to infinity without a boundedness assumption on K. -/
theorem liminf_of_sine [𝓕.NeBot] {m : ℝ} (hab : a < b)
    (hmax : ∀ᶠ y in 𝓕, (g y).meanL id ≤ C) (hm : 0 < m)
    (ht : Tendsto (fun y => (g y).meanL (sineTest (b-a))) 𝓕 (𝓝 m)) :
    (∀ᶠ y in 𝓕, 0 < (g y).denominator a b) ∧
      (↑(m / ((b-a)*C)) : EReal) ≤
        liminf (fun y => ((g y).relativeError a b : EReal)) 𝓕 := by
  have he := (hmax.and (ht.eventually (lt_mem_nhds hm))).mono
    (fun y hy => (g y).sineMean_le_relativeError hab hy.1 hy.2)
  refine ⟨he.mono (fun _ hy => hy.1), ?_⟩
  rw [← (EReal.tendsto_coe.mpr (ht.div_const ((b-a)*C))).liminf_eq]
  exact liminf_le_liminf (he.mono fun _ hy => EReal.coe_le_coe_iff.mpr hy.2)

/-- An atomless probability limit gives a positive obstruction at every
fixed positive width. The bound is pointwise in the width. -/
theorem liminf_bound_of_weakL [𝓕.NeBot] [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hc : 0 < C) (hmax : ∀ᶠ y in 𝓕, (g y).meanL id ≤ C)
    (hw : WeakL g 𝓕 μ) (hab : a < b) :
    (∀ᶠ y in 𝓕, 0 < (g y).denominator a b) ∧
      0 < (∫ x, sineTest (b-a) x ∂μ) / ((b-a)*C) ∧
      (↑((∫ x, sineTest (b-a) x ∂μ) / ((b-a)*C)) : EReal) ≤
        liminf (fun y => ((g y).relativeError a b : EReal)) 𝓕 := by
  have hℓ := sub_pos.mpr hab
  have hm := integral_sineTest_pos (μ := μ) hℓ
  have ht := hw (sineTest (b-a)) (sineTest_continuous _) ⟨1/π, sineTest_bound _⟩
  obtain ⟨hd, hl⟩ := liminf_of_sine g hab hmax hm ht
  exact ⟨hd, div_pos hm (mul_pos hℓ hc), hl⟩

theorem liminf_of_weakL [𝓕.NeBot] [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hc : 0 < C) (hmax : ∀ᶠ y in 𝓕, (g y).meanL id ≤ C)
    (hw : WeakL g 𝓕 μ) (hab : a < b) :
    0 < liminf (fun y => ((g y).relativeError a b : EReal)) 𝓕 := by
  obtain ⟨_, hp, hl⟩ := liminf_bound_of_weakL g hc hmax hw hab
  exact (EReal.coe_pos.mpr hp).trans_le hl

end Limit

end
end GrossCrossings.Directional.SharpWindow.Grid
