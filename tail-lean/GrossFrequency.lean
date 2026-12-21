import ResidueCount
import UniformFourier
import SignMean
import TailObservable

/-! Positive proportions for the actual normalized Gross prime-count model.
Only a quantitative Fourier approximation is left as input in this file. -/

noncomputable section
namespace GrossFrequency
open TailObservable ResidueCount UniformFourier Filter Set MeasureTheory

def conclusion (c δ : ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ U : ℝ, Real.log 21 ≤ U →
    δ*L < volume.real (Icc U (U+L) ∩ {u | c < Y u}) ∧
    δ*L < volume.real (Icc U (U+L) ∩ {u | c < -Y u})

theorem quantitative {γ V c δ : ℝ} (hV : 0 < V)
    (h : Approx Y b (Real.log 21) γ V)
    (hc : 0 < c) (hch : c < ‖b γ‖ / 2)
    (hd : 0 < δ) (hd' : δ < (‖b γ‖ / 2-c)^2 / V) :
    conclusion c δ :=
  SignMean.uniform_signs measurable_Y Y_sq_integrable
    (uniform_moments Y b (Real.log 21) γ V Y_integrable Y_sq_integrable hV.le h)
    hV hc hch hd hd'

theorem exists_positive {γ V : ℝ} (hγ : b γ ≠ 0) (hV : 0 < V)
    (h : Approx Y b (Real.log 21) γ V) :
    ∃ c > 0, ∃ δ > 0, conclusion c δ := by
  have hp := norm_pos_iff.mpr hγ
  let c := ‖b γ‖ / 4
  have hc : 0 < c := by unfold c; positivity
  have hch : c < ‖b γ‖ / 2 := by unfold c; linarith
  have hd : 0 < (‖b γ‖ / 2-c)^2 / V :=
    div_pos (pow_pos (sub_pos.mpr hch) _) hV
  exact ⟨c,hc,_,half_pos hd,quantitative hV h hc hch (half_pos hd) (half_lt_self hd)⟩

end GrossFrequency
end
#print axioms GrossFrequency.quantitative
#print axioms GrossFrequency.exists_positive
