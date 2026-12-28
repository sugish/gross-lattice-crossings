import GrossCrossings.Directional.HaarProduct
import GrossCrossings.Directional.HaarHomogeneous
import GrossCrossings.Directional.HaarExact
import GrossCrossings.Directional.HaarLayer
import GrossCrossings.Directional.HaarChartBox

/-! # Disintegration of cone measure along the first column

A homogeneous choice of transverse scale keeps the row parameter fixed.
Scaling the first column contributes exactly one power of the determinant,
which turns the cone integral in dimension n into the next section formula.
-/
namespace GrossCrossings.Directional.HaarDisintegration
open MeasureTheory Set WindowBasis HaarCone HaarGroup HaarChart
open scoped ENNReal
noncomputable section
variable {n : ℕ} [NeZero n] {f : Frame (n+1) → ℝ≥0∞}

def cone (n : ℕ) := {A : Frame n | 0 < D (axes n) A ∧ D (axes n) A ≤ 1}

theorem measurable_cone (n : ℕ) : MeasurableSet (cone n) :=
  (continuous_D _).measurable measurableSet_Ioc

def total (f : Frame (n+1) → ℝ≥0∞) (B : Frame n) :=
  ∫⁻ u : Fin n → ℝ, ∫⁻ x : E (n+1), f (HaarChart.join x u B)

theorem measurable_total (hf : Measurable f) : Measurable (total f) := by
  have h : Measurable (fun p : (Frame n × (Fin n → ℝ)) × E (n+1) =>
      f (HaarChart.join p.2 p.1.2 p.1.1)) :=
    hf.comp (measurable_join_of measurable_snd measurable_fst.snd measurable_fst.fst)
  exact h.lintegral_prod_right'.lintegral_prod_right'

theorem inner (hf : Measurable f) (B : Frame n) :
    (∫⁻ u, ∫⁻ x, (cone (n+1)).indicator (fun A => f (normal (axes (n+1)) A))
      (HaarChart.join x u B)) =
    (cone n).indicator (fun A => ENNReal.ofReal (D (axes n) A) *
      total f (normal (axes n) A)) B := by
  by_cases h : B ∈ cone n
  · rw [indicator_of_mem h, total, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun u => ?_
    have hm : Measurable (fun x => f (HaarChart.join x u (normal (axes n) B))) :=
      hf.comp (measurable_join_of measurable_id measurable_const measurable_const)
    refine Eq.trans ?_ (HaarExact.scale hm h.1)
    refine lintegral_congr_ae ((HaarTorus.ae_first (n+1)).mono fun x hx => ?_)
    have hd := D_join x hx u B
    have hk : HaarChart.join x u B ∈ cone (n+1) := by
      simp only [cone, mem_ofPred_eq, hd]
      exact h
    dsimp only
    rw [indicator_of_mem hk, HaarHomogeneous.normal_join h.1 rfl hd]
  · rw [indicator_of_notMem h]
    suffices hv : ∀ u : Fin n → ℝ,
        (∫⁻ x, (cone (n+1)).indicator (fun A => f (normal (axes (n+1)) A))
          (HaarChart.join x u B)) = 0 by simp_rw [hv]; simp
    intro u
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
    filter_upwards [HaarTorus.ae_first (n+1)] with x hx
    apply indicator_of_notMem
    simpa only [cone, mem_ofPred_eq, D_join x hx u B] using h

theorem formula (hf : Measurable f) :
    (∫⁻ A, f A ∂surface (axes (n+1))) =
    ∫⁻ B, ∫⁻ u, ∫⁻ x, f (HaarChart.join x u B) ∂volume ∂volume ∂surface (axes n) := by
  have hm : Measurable ((cone (n+1)).indicator (fun A => f (normal (axes (n+1)) A))) :=
    (hf.comp (measurable_normal (axes (n+1)))).indicator (measurable_cone (n+1))
  rw [surface, lintegral_smul_measure, smul_eq_mul, lintegral_map hf (measurable_normal _)]
  change (↑(n+1 : ℕ) : ℝ≥0∞) * (∫⁻ A in cone (n+1), f (normal (axes (n+1)) A)) = _
  rw [Nat.cast_add, Nat.cast_one, ← lintegral_indicator (measurable_cone (n+1)),
    HaarProduct.lintegral_join_rev _ hm]
  refine Eq.trans (congrArg ((n + 1 : ℝ≥0∞) * ·) (lintegral_congr (inner hf))) ?_
  rw [lintegral_indicator (measurable_cone n)]
  exact HaarLayer.layer (NeZero.pos n) (measurable_total hf)

theorem box {S : Set (Frame n)} (hS : MeasurableSet S) (R : ℝ) :
    surface (axes (n+1)) (HaarChartBox.P S R) =
      surface (axes n) S * volume (Metric.closedBall (0 : E (n+1)) R) := by
  have hm := HaarChartBox.measurable_P hS R
  rw [← lintegral_indicator_one hm, formula (measurable_one.indicator hm)]
  exact HaarChartBox.integral_P hS R
end
end GrossCrossings.Directional.HaarDisintegration
