import GrossCrossings.Directional.HaarFiberSlice

/-! # Keeping the completion coordinates in the primitive pair integral

The first chart uses the top minor. The coordinates in this chart come
from a vertical completion. The torus measure will allow the section to
be changed to the orthogonal completion.
-/
namespace GrossCrossings.Directional.HaarMarked
open MeasureTheory Set HaarGroup HaarCone WindowBasis HaarFiber
open scoped ENNReal
noncomputable section

abbrev Pair := E 3 × E 3
abbrev Mark := ℝ × ℝ

def square : Set Mark := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
theorem measurable_square : MeasurableSet square := measurableSet_Ico.prod measurableSet_Ico

def pair (A : Frame 3) : Pair := (A 0, A 1)
def pivot (A : Frame 3) : Mark := (u A, v A)

theorem measurable_pair : Measurable pair :=
  (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
theorem measurable_pivot : Measurable pivot := measurable_u.prodMk measurable_v

def avg (f : Pair × Mark → ℝ≥0∞) (p : Pair) : ℝ≥0∞ :=
  ∫⁻ m in square, f (p,m)

theorem measurable_avg {f : Pair × Mark → ℝ≥0∞} (hf : Measurable f) :
    Measurable (avg f) := hf.lintegral_prod_right'

def rescale (p : Pair) (t : ℝ) : Pair :=
  (t ^ (-((3 : ℕ) : ℝ)⁻¹) • p.1, t ^ (-((3 : ℕ) : ℝ)⁻¹) • p.2)

theorem measurable_rescale : Measurable (Function.uncurry rescale) := by
  unfold Function.uncurry rescale
  fun_prop

theorem pivot_append {x y : E 3} (h : minor 0 1 x y ≠ 0) (r : E 3)
    {c : ℝ} (hc : c ≠ 0) :
    pivot (c • (![x,y,appendLinear x y r] : Frame 3)) = (r 0, r 1) := by
  have he (p q : E 3) : minor 0 1 (c • p) (c • q) = c^2 * minor 0 1 p q := by
    simp [minor]
    ring
  have hs : minor 0 1 (c • x) (c • y) ≠ 0 := by
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ hc) h
  have hu : minor 0 1 (appendLinear x y r) y = r 0 * minor 0 1 x y := by
    simp [minor, appendLinear, axes]
    ring
  have hv : minor 0 1 x (appendLinear x y r) = r 1 * minor 0 1 x y := by
    simp [minor, appendLinear, axes]
    ring
  let w := appendLinear x y r
  let ratio (p q : E 3) :=
    if minor 0 1 (c • x) (c • y) ≠ 0 then
      minor 0 1 p q / minor 0 1 (c • x) (c • y)
    else if minor 0 2 (c • x) (c • y) ≠ 0 then
      minor 0 2 p q / minor 0 2 (c • x) (c • y)
    else minor 1 2 p q / minor 1 2 (c • x) (c • y)
  change (ratio (c • w) (c • y), ratio (c • x) (c • w)) = _
  unfold ratio w
  rw [if_pos hs, if_pos hs, he, he, he, hu, hv, mul_div_mul_left _ _ (pow_ne_zero 2 hc),
    mul_div_mul_left _ _ (pow_ne_zero 2 hc), mul_div_cancel_right₀ _ h, mul_div_cancel_right₀ _ h]

def onCone (f : Pair × Mark → ℝ≥0∞) (A : Frame 3) : ℝ≥0∞ :=
  (cone univ).indicator (fun B =>
    f (pair (normal (axes 3) B), pivot (normal (axes 3) B))) A

theorem measurable_onCone {f : Pair × Mark → ℝ≥0∞} (hf : Measurable f) :
    Measurable (onCone f) :=
  (hf.comp ((measurable_pair.prodMk measurable_pivot).comp (measurable_normal _))).indicator
    (measurable_cone MeasurableSet.univ)

theorem onCone_append {x y : E 3} (h : minor 0 1 x y ≠ 0)
    (f : Pair × Mark → ℝ≥0∞) (a b t : ℝ) :
    onCone f ![x,y,appendLinear x y (WithLp.toLp 2 ![a,b,t])] =
    square.indicator (fun m =>
      (Ioc (0 : ℝ) 1).indicator (fun t => f (rescale (x,y) t, m)) t) (a,b) := by
  let r : E 3 := WithLp.toLp 2 ![a,b,t]
  let A : Frame 3 := ![x,y,appendLinear x y r]
  let c := t ^ (-((3 : ℕ) : ℝ)⁻¹)
  have hd : D (axes 3) A = t := D_append h r
  have hn : normal (axes 3) A = c • A := by rw [normal, hd]
  change (cone univ).indicator _ A = _
  by_cases ht : t ∈ Ioc (0 : ℝ) 1
  · have hc : c ≠ 0 := (Real.rpow_pos_of_pos ht.1 _).ne'
    have hu : A ∈ cone univ ↔ (a,b) ∈ square := by
      change (0 < D (axes 3) A ∧ D (axes 3) A ≤ 1 ∧ normal (axes 3) A ∈ slice univ) ↔ _
      rw [hd, hn]
      exact ⟨fun H => (box_append h r hc).mp H.2.2.1, fun H =>
        ⟨ht.1,ht.2,(box_append h r hc).mpr H,mem_univ _⟩⟩
    by_cases hab : (a,b) ∈ square
    · rw [indicator_of_mem (hu.mpr hab), indicator_of_mem hab, indicator_of_mem ht, hn,
        show pivot (c • A) = (a,b) from pivot_append h r hc]
      rfl
    rw [indicator_of_notMem (mt hu.mp hab), indicator_of_notMem hab]
  have hu : A ∉ cone univ := fun H => ht (hd ▸ (show D (axes 3) A ∈ Ioc (0 : ℝ) 1 from
    ⟨H.1,H.2.1⟩))
  simp [hu, ht]

theorem section_integral {f : Pair × Mark → ℝ≥0∞} (hf : Measurable f)
    {x y : E 3} (h : minor 0 1 x y ≠ 0) :
    (∫⁻ z : E 3, onCone f ![x,y,z]) =
    ∫⁻ t in Ioc (0 : ℝ) 1, avg f (rescale (x,y) t) := by
  have hm : Measurable (fun z : E 3 => (![x,y,z] : Frame 3)) := by
    apply measurable_pi_lambda
    intro i
    fin_cases i
    · exact measurable_const
    · exact measurable_const
    · exact measurable_id
  have hz : Measurable (fun z : E 3 => onCone f ![x,y,z]) := (measurable_onCone hf).comp hm
  have hp := (append_preserving h).comp (PiLp.volume_preserving_toLp (Fin 3))
  rw [← hp.lintegral_comp hz]
  refine Eq.trans (triple (hz.comp hp.measurable)) ?_
  change (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ t : ℝ, onCone f
      ![x,y,appendLinear x y (WithLp.toLp 2 ![a,b,t])]) = _
  simp_rw [onCone_append h f]
  let F (m : Mark) (t : ℝ) := f (rescale (x,y) t, m)
  have hF : Measurable (Function.uncurry F) :=
    hf.comp ((measurable_rescale.comp (measurable_const.prodMk measurable_snd)).prodMk
      measurable_fst)
  have eq (a b : ℝ) :
      (∫⁻ t : ℝ, square.indicator (fun m =>
        (Ioc (0 : ℝ) 1).indicator (fun t => f (rescale (x,y) t, m)) t) (a,b)) =
      square.indicator (fun m => ∫⁻ t in Ioc (0 : ℝ) 1, F m t) (a,b) := by
    by_cases hab : (a,b) ∈ square
    · simp only [indicator_of_mem hab, lintegral_indicator measurableSet_Ioc, F]
    simp [hab]
  simp_rw [eq]
  have hi : Measurable (square.indicator (fun m => ∫⁻ t in Ioc (0 : ℝ) 1, F m t)) :=
    hF.lintegral_prod_right.indicator measurable_square
  rw [← lintegral_prod _ hi.aemeasurable, ← Measure.volume_eq_prod,
    lintegral_indicator measurable_square, lintegral_lintegral_swap hF.aemeasurable]
  rfl

end
end GrossCrossings.Directional.HaarMarked
