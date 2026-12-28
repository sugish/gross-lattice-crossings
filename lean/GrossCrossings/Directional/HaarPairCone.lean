import GrossCrossings.Directional.HaarExact
import GrossCrossings.Directional.HaarLayer

/-! # Two columns on the determinant cone

Rescaling the two free columns costs t². The positive cone normalization
cancels its integral exactly, including for Borel sets of infinite volume.
-/
namespace GrossCrossings.Directional.HaarPairCone

open MeasureTheory WindowBasis Set
open scoped ENNReal
noncomputable section

private theorem height :
    (3 : ℝ≥0∞) * (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ 2)) = 1 := by
  have hi : IntegrableOn (fun t : ℝ => t^2) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((show Continuous (fun t : ℝ => t^2) by fun_prop).intervalIntegrable _ _)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun t => t^2) :=
    Filter.Eventually.of_forall fun t => sq_nonneg t
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow,
    ← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private def pair (p : E 3 × E 3) (t : ℝ) : E 3 × E 3 :=
  (t ^ (-((3 : ℕ) : ℝ)⁻¹) • p.1, t ^ (-((3 : ℕ) : ℝ)⁻¹) • p.2)

private theorem at_height (s : Set (E 3 × E 3)) (hs : MeasurableSet s)
    (t : ℝ) (ht : 0 < t) :
    (∫⁻ p, s.indicator (fun _ => (1 : ℝ≥0∞)) (pair p t)) =
      ENNReal.ofReal (t ^ 2) * volume s := by
  let f := s.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hs
  have hm : Measurable (fun x : E 3 => ∫⁻ y, f (x,y)) := hf.lintegral_prod_right'
  have ha : Measurable (fun p : E 3 × E 3 => f (pair p t)) := by
    apply hf.comp
    unfold pair
    fun_prop
  have hy (x : E 3) : (∫⁻ y, f (x, t ^ (-((3:ℕ):ℝ)⁻¹) • y)) =
      ENNReal.ofReal t * ∫⁻ y, f (x,y) :=
    HaarExact.scale (n := 2) (f := fun y => f (x,y)) (hf.comp measurable_prodMk_left) ht
  rw [Measure.volume_eq_prod, lintegral_prod _ ha.aemeasurable]
  simp only [pair,hy]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, HaarExact.scale (n := 2) hm ht,
    ← lintegral_prod f hf.aemeasurable, ← Measure.volume_eq_prod, ← mul_assoc,
    ENNReal.ofReal_pow ht.le, sq]
  simp [f,lintegral_indicator hs]

theorem scaled (s : Set (E 3 × E 3)) (hs : MeasurableSet s) :
    (3 : ℝ≥0∞) * (∫⁻ x : E 3, ∫⁻ y : E 3, ∫⁻ t in Set.Ioc (0 : ℝ) 1,
      s.indicator (fun _ => (1 : ℝ≥0∞))
        (t ^ (-((3:ℕ):ℝ)⁻¹) • x, t ^ (-((3:ℕ):ℝ)⁻¹) • y)) = volume s := by
  let f (p : E 3 × E 3) (t : ℝ) := s.indicator (fun _ => (1 : ℝ≥0∞)) (pair p t)
  have hm : Measurable (Function.uncurry f) := by
    have h : Measurable (s.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hs
    apply h.comp
    unfold pair
    fun_prop
  have hm' : Measurable (fun p => ∫⁻ t in Ioc (0:ℝ) 1, f p t) := hm.lintegral_prod_right
  change (3 : ℝ≥0∞) * (∫⁻ x, ∫⁻ y, ∫⁻ t in Ioc (0 : ℝ) 1, f (x,y) t) = _
  rw [← lintegral_prod _ hm'.aemeasurable, ← Measure.volume_eq_prod,
    lintegral_lintegral_swap hm.aemeasurable]
  have he : (∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ p, f p t) =
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ 2) * volume s :=
    setLIntegral_congr_fun measurableSet_Ioc fun t ht => at_height s hs t ht.1
  rw [he, lintegral_mul_const _ (by fun_prop), ← mul_assoc,height,one_mul]

end
end GrossCrossings.Directional.HaarPairCone
