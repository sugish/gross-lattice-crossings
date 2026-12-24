import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Prod

/-! # Sum and proportion on the positive quadrant

Translation to the sum, Tonelli on the open triangle, then an affine
parametrization of its sections. The nonnegative integral may be infinite.
-/

namespace GrossCrossings.Directional.HaarSplit

open MeasureTheory Set
open scoped ENNReal

private theorem translate (x : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ y in Ioi (0 : ℝ), f y) = ∫⁻ t in Ioi x, f (t - x) := by
  have hi : (fun t => t - x) '' Ioi x = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      change 0 < t - x
      exact sub_pos.mpr (show x < t from ht)
    · intro hy
      exact ⟨y + x, lt_add_of_pos_left x hy, add_sub_cancel_right y x⟩
  have H := lintegral_image_eq_lintegral_abs_deriv_mul
    (f := fun t => t - x) (f' := fun _ => 1) (s := Ioi x)
    measurableSet_Ioi (fun t _ => ((hasDerivAt_id' t).sub_const x).hasDerivWithinAt)
    (fun a _ b _ h => by
      change a - x = b - x at h
      linarith) f
  simpa only [hi, abs_one, ENNReal.ofReal_one, one_mul] using H

private theorem triangle (g : ℝ → ℝ → ℝ≥0∞) (hg : Measurable (Function.uncurry g)) :
    (∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioi x, g x t) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in Ioo (0 : ℝ) t, g x t := by
  let G := fun x t => if x < t then g x t else 0
  have hG : Measurable (Function.uncurry G) :=
    hg.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const
  calc
    _ = ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), G x t := by
      refine setLIntegral_congr_fun measurableSet_Ioi ?_
      intro x hx
      change 0 < x at hx
      change (∫⁻ t in Ioi x, g x t) = ∫⁻ t in Ioi (0 : ℝ), G x t
      have h : G x = (Ioi x).indicator (g x) := by ext t; simp [G, indicator]
      rw [h, setLIntegral_indicator measurableSet_Ioi,
        inter_eq_self_of_subset_left (Ioi_subset_Ioi hx.le)]
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ), G x t :=
      lintegral_lintegral_swap hG.aemeasurable
    _ = _ := by
      refine lintegral_congr fun t => ?_
      have h : (fun x => G x t) = (Iio t).indicator (fun x => g x t) := by
        ext x
        simp [G, indicator]
      have hi : Iio t ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) t := by
        ext x
        exact and_comm
      rw [h, setLIntegral_indicator measurableSet_Iio, hi]

private theorem section_integral {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioo (0 : ℝ) t, f x (t - x)) =
      ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal t * f (t * (1 - u)) (t * u) := by
  have hi : (fun u => t * (1 - u)) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) t := by
    ext x
    constructor
    · rintro ⟨u, ⟨hu, hu'⟩, rfl⟩
      exact ⟨mul_pos ht (sub_pos.mpr hu'), mul_lt_of_lt_one_right ht (sub_lt_self _ hu)⟩
    · rintro ⟨hx, hx'⟩
      refine ⟨1 - x / t, ⟨sub_pos.mpr ((div_lt_one ht).mpr hx'),
        sub_lt_self _ (div_pos hx ht)⟩, ?_⟩
      change t * (1 - (1 - x / t)) = x
      rw [sub_sub_cancel, mul_div_cancel₀ _ ht.ne']
  have hd (u : ℝ) : HasDerivAt (fun u => t * (1 - u)) (-t) u := by
    simpa using (((hasDerivAt_id' u).const_sub 1).const_mul t)
  have H := lintegral_image_eq_lintegral_abs_deriv_mul
    (f := fun u => t * (1 - u)) (f' := fun _ => -t) (s := Ioo (0 : ℝ) 1)
    measurableSet_Ioo (fun u _ => (hd u).hasDerivWithinAt)
    (fun a _ b _ h => by
      have hh : 1 - a = 1 - b := mul_left_cancel₀ ht.ne' h
      linarith)
    (fun x => f x (t - x))
  have he (u : ℝ) : t - t * (1 - u) = t * u := by ring
  simpa only [hi, abs_neg, abs_of_pos ht, he] using H

/-- The Jacobian for $(t,u) \mapsto (t(1-u),tu)$ is $t$ on the open strip. -/
theorem split (f : ℝ → ℝ → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) :
    (∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), f x y) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioo (0 : ℝ) 1,
        ENNReal.ofReal t * f (t * (1 - u)) (t * u) := by
  calc
    _ = ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioi x, f x (t - x) :=
      lintegral_congr fun x => translate x (f x)
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in Ioo (0 : ℝ) t, f x (t - x) :=
      triangle (fun x t => f x (t - x))
        (hf.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst)))
    _ = _ := setLIntegral_congr_fun measurableSet_Ioi (fun _ ht => section_integral ht f)

end GrossCrossings.Directional.HaarSplit
