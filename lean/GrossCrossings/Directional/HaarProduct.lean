import GrossCrossings.Directional.HaarChartAPI
import GrossCrossings.Directional.HaarJacobian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Ambient integration over the first-column chart

Split off the first column and factor each remaining column into
one real parameter and an n-vector. Fubini then separates all the real
parameters from the transverse frame. The exceptional hyperplane
has zero ambient measure.
-/

namespace GrossCrossings.Directional.HaarProduct

open MeasureTheory WindowBasis HaarGroup HaarChart
open scoped ENNReal

noncomputable section

variable {n : ℕ}

theorem prepend (V : Type*) [MeasureSpace V] [SigmaFinite (volume : Measure V)] :
    MeasurePreserving (fun p : V × (Fin n → V) =>
      (Fin.cons p.1 p.2 : Fin (n+1) → V)) volume volume := by
  convert! (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => V) 0).symm using 1
  funext p
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

theorem pack :
    MeasurePreserving (fun p : ℝ × E n => WithLp.toLp 2
      (Fin.cons p.1 (WithLp.ofLp p.2) : Fin (n+1) → ℝ)) volume volume := by
  have h : MeasurePreserving (fun p : ℝ × E n => (p.1, WithLp.ofLp p.2)) volume volume :=
    MeasurePreserving.prod (MeasurePreserving.id volume) (PiLp.volume_preserving_ofLp (Fin n))
  exact (PiLp.volume_preserving_toLp (Fin (n+1))).comp ((prepend ℝ).comp h)

theorem ae_nonzero : ∀ᵐ x : E (n+1), x 0 ≠ 0 := by
  have h := Measure.quasiMeasurePreserving_eval
    (fun _ : Fin (n+1) => (volume : Measure ℝ)) 0
  have hz : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  exact (h.comp (PiLp.volume_preserving_ofLp (Fin (n+1))).quasiMeasurePreserving).ae hz

variable [NeZero n]

theorem fibres (x : E (n+1))
    (h : MeasurePreserving (fun y : E (n+1) =>
      fibre x (y 0) (WithLp.toLp 2 (fun i : Fin n => y i.succ))) volume volume) :
    MeasurePreserving (fun p : (Fin n → ℝ) × Frame n =>
      fun j => fibre x (p.1 j) (p.2 j)) volume volume := by
  have h₁ : MeasurePreserving (fun p : ℝ × E n => fibre x p.1 p.2) volume volume := by
    exact h.comp (pack (n := n))
  have h₂ : MeasurePreserving (fun z : Fin n → ℝ × E n =>
      fun j => fibre x (z j).1 (z j).2) volume volume :=
    volume_preserving_pi (α' := fun _ : Fin n => ℝ × E n)
      (β' := fun _ => E (n+1)) (f := fun _ p => fibre x p.1 p.2) (fun _ => h₁)
  exact h₂.comp (volume_measurePreserving_arrowProdEquivProdArrow ℝ (E n) (Fin n)).symm

/-- Split a nonnegative measurable integral on the entire ambient space.
Only the one-column Jacobian is needed in the good chart. -/
theorem lintegral_of_fibre
    (h : ∀ x : E (n+1), x 0 ≠ 0 → MeasurePreserving (fun y : E (n+1) =>
      fibre x (y 0) (WithLp.toLp 2 (fun i : Fin n => y i.succ))) volume volume)
    (f : Frame (n+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ A, f A) = ∫⁻ x : E (n+1), ∫⁻ u : Fin n → ℝ, ∫⁻ B : Frame n,
      f (HaarChart.join x u B) := by
  let pack₀ (p : E (n+1) × (Fin n → E (n+1))) : Frame (n+1) := Fin.cons p.1 p.2
  have hp : MeasurePreserving pack₀ volume volume := prepend _
  rw [← hp.lintegral_comp hf]
  change (∫⁻ p, (f ∘ pack₀) p ∂(volume.prod volume)) = _
  rw [lintegral_prod _ (hf.comp hp.measurable).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_nonzero (n := n)] with x hx
  let g (v : Fin n → E (n+1)) := f (pack₀ (x,v))
  have hg : Measurable g := (hf.comp hp.measurable).comp (measurable_const.prodMk measurable_id)
  have hV := fibres x (h x hx)
  change (∫⁻ v, g v) = _
  rw [← hV.lintegral_comp hg]
  exact lintegral_prod _ (hg.comp hV.measurable).aemeasurable

theorem lintegral_join (f : Frame (n+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ A, f A) = ∫⁻ x : E (n+1), ∫⁻ u : Fin n → ℝ, ∫⁻ B : Frame n,
      f (HaarChart.join x u B) :=
  lintegral_of_fibre fibre_volumePreserving f hf

private theorem lintegral_tuple (f : Frame (n+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ A, f A) =
      ∫⁻ p : E (n+1) × (Fin n → ℝ) × Frame n, f (HaarChart.join p.1 p.2.1 p.2.2)
        ∂(volume.prod (volume.prod volume)) := by
  rw [lintegral_join f hf]
  symm
  refine (lintegral_prod _ (hf.comp (measurable_join n)).aemeasurable).trans ?_
  apply lintegral_congr
  intro x
  exact lintegral_prod _ ((hf.comp (measurable_join n)).comp
    (measurable_const.prodMk measurable_id)).aemeasurable

/-- Tonelli in the order needed to separate the transverse determinant. -/
theorem lintegral_join_rev (f : Frame (n+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ A, f A) = ∫⁻ B : Frame n, ∫⁻ u : Fin n → ℝ, ∫⁻ x : E (n+1),
      f (HaarChart.join x u B) := by
  have h := hf.comp (measurable_join n)
  refine (lintegral_tuple f hf).trans ?_
  refine (lintegral_prod_symm _ h.aemeasurable).trans ?_
  exact lintegral_prod_symm _ h.lintegral_prod_left'.aemeasurable

end

end GrossCrossings.Directional.HaarProduct
