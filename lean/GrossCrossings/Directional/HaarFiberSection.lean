import GrossCrossings.Directional.HaarFiberLinear
import GrossCrossings.Directional.HaarFiberTriple

/-! # Integrating out the two coordinates of the unit square -/
namespace GrossCrossings.Directional.HaarFiber
open MeasureTheory Set HaarGroup HaarCone WindowBasis
open scoped ENNReal
noncomputable section

def cone (s : Set (E 3 × E 3)) : Set (Frame 3) := sector (axes 3) 0 1 (slice s)

theorem measurable_cone {s : Set (E 3 × E 3)} (hs : MeasurableSet s) :
    MeasurableSet (cone s) := measurable_sector _ _ _ (measurable_slice hs)

def weights (s : Set (E 3 × E 3)) (x y : E 3) (t : ℝ) : ℝ≥0∞ :=
  (Ioc (0 : ℝ) 1).indicator (fun t => s.indicator (fun _ => 1)
    (t ^ (-((3:ℕ):ℝ)⁻¹) • x, t ^ (-((3:ℕ):ℝ)⁻¹) • y)) t

theorem section_eq {x y : E 3} (h : minor 0 1 x y ≠ 0)
    (s : Set (E 3 × E 3)) (a b t : ℝ) :
    (cone s).indicator (fun _ => (1 : ℝ≥0∞))
      ![x,y,appendLinear x y (WithLp.toLp 2 ![a,b,t])] =
    (Ico (0 : ℝ) 1).indicator (fun _ =>
      (Ico (0 : ℝ) 1).indicator (fun _ => weights s x y t) b) a := by
  let r : E 3 := WithLp.toLp 2 ![a,b,t]
  let A : Frame 3 := ![x,y,appendLinear x y r]
  let c := t ^ (-((3:ℕ):ℝ)⁻¹)
  have hd : D (axes 3) A = t := D_append h r
  have hn : normal (axes 3) A = c • A := by rw [normal, hd]
  have hm : A ∈ cone s ↔ (a ∈ Ico (0 : ℝ) 1 ∧ b ∈ Ico (0 : ℝ) 1) ∧
      t ∈ Ioc (0 : ℝ) 1 ∧ (c • x, c • y) ∈ s := by
    change (0 < D (axes 3) A ∧ D (axes 3) A ≤ 1 ∧ normal (axes 3) A ∈ slice s) ↔ _
    rw [hd, hn]
    by_cases ht : 0 < t
    · have hc : c ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
      have hu : c • A ∈ box ↔ a ∈ Ico (0 : ℝ) 1 ∧ b ∈ Ico (0 : ℝ) 1 := box_append h r hc
      change (0 < t ∧ t ≤ 1 ∧ c • A ∈ box ∧ (c • x, c • y) ∈ s) ↔ _
      rw [hu, mem_Ioc]
      tauto
    · simp [ht]
  change (cone s).indicator _ A = _
  classical
  simp only [Set.indicator, hm, weights, c]
  split_ifs <;> first | rfl | tauto

private theorem drop {X : Type*} [MeasureSpace X] (w : X → ℝ≥0∞) :
    (∫⁻ a : ℝ, ∫⁻ t, (Ico (0 : ℝ) 1).indicator (fun _ => w t) a) = ∫⁻ t, w t := by
  have hi (a : ℝ) : (∫⁻ t, (Ico (0 : ℝ) 1).indicator (fun _ => w t) a) =
      (Ico (0 : ℝ) 1).indicator (fun _ => ∫⁻ t, w t) a := by
    by_cases ha : a ∈ Ico (0 : ℝ) 1
    · simp [ha]
    · simp [ha]
  simp_rw [hi]
  rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico]
  simp

theorem section_lintegral {s : Set (E 3 × E 3)} (hs : MeasurableSet s)
    {x y : E 3} (h : minor 0 1 x y ≠ 0) :
    (∫⁻ z : E 3, (cone s).indicator (fun _ => (1 : ℝ≥0∞)) ![x,y,z]) =
    ∫⁻ t in Ioc (0 : ℝ) 1, s.indicator (fun _ => (1 : ℝ≥0∞))
      (t ^ (-((3:ℕ):ℝ)⁻¹) • x, t ^ (-((3:ℕ):ℝ)⁻¹) • y) := by
  have hm : Measurable (fun z : E 3 => (![x,y,z] : Frame 3)) := by
    apply measurable_pi_lambda
    intro i
    fin_cases i
    · exact measurable_const
    · exact measurable_const
    · exact measurable_id
  have hf : Measurable (fun z : E 3 => (cone s).indicator
      (fun _ => (1 : ℝ≥0∞)) ![x,y,z]) :=
    (measurable_one.indicator (measurable_cone hs)).comp hm
  have hp := (append_preserving h).comp (PiLp.volume_preserving_toLp (Fin 3))
  rw [← hp.lintegral_comp hf]
  refine Eq.trans (triple (hf.comp hp.measurable)) ?_
  change (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ t : ℝ, (cone s).indicator (fun _ => (1 : ℝ≥0∞))
      ![x,y,appendLinear x y (WithLp.toLp 2 ![a,b,t])]) = _
  simp_rw [section_eq h s]
  have hk (a : ℝ) :
      (∫⁻ b : ℝ, ∫⁻ t : ℝ, (Ico (0 : ℝ) 1).indicator (fun _ =>
        (Ico (0 : ℝ) 1).indicator (fun _ => weights s x y t) b) a) =
      (Ico (0 : ℝ) 1).indicator (fun _ => ∫⁻ t, weights s x y t) a := by
    by_cases ha : a ∈ Ico (0 : ℝ) 1
    · simp only [indicator_of_mem ha]
      exact drop _
    · simp [ha]
  simp_rw [hk]
  rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico]
  simp only [sub_zero, ENNReal.ofReal_one, mul_one, weights]
  rw [lintegral_indicator measurableSet_Ioc]

end
end GrossCrossings.Directional.HaarFiber
