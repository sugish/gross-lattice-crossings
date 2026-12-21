import WindowCore
import Variance
import Endpoint24

/-!
# Using the actual square sum in the two lower bounds
The character formula is the only extra input for the prime sums. The
square sum over real heights already converges without this formula.
-/
noncomputable section
namespace Quantitative
open Filter Asymptotics ResidueCount Variance
open UniformFourier GrossCrossings.Directional.Tail

theorem converges : Summable (fun t : ℝ => ‖b t‖^2) :=
  Variance.summable WindowCore.mass

theorem in_dyadic {γ : ℝ} (hγ : 0 < γ) (hb : b γ ≠ 0) :
    γ ∈ Height24.heights (γ/2) := by
  have h : γ ∈ Spectrum.F γ := Variance.mem (abs_of_pos hγ).le hb
  unfold Height24.heights
  rw [show 2*(γ/2) = γ by ring]
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, by linarith, le_rfl⟩

theorem sharpen {γ V' : ℝ} {Y : ℝ → ℝ}
    (h : Approx Y b (Real.log 21) γ V') :
    Approx Y b (Real.log 21) γ V := by
  intro η hη
  obtain ⟨s,hγ,hz,_,he⟩ := h η hη
  exact ⟨s,hγ,hz,converges.sum_le_tsum s (fun _ _ => sq_nonneg _),he⟩

theorem normalized {γ : ℝ} (hγ : 0 < γ) (hb : b γ ≠ 0)
    (h : ExplicitInput.PublishedBound) :
    Approx TailObservable.Y b (Real.log 21) γ V := by
  obtain ⟨C,hC,hm⟩ := VerifiedZeros.bins
  obtain ⟨V',_,ha⟩ := ExplicitInput.approximation (ExplicitInput.strict_of_inclusive h)
    hC (hm Spectrum.F) (half_pos hγ) (in_dyadic hγ hb)
  exact sharpen ha

theorem two_signs (h : ExplicitInput.PublishedBound) {γ c δ : ℝ}
    (hγ : 0 < γ) (hb : b γ ≠ 0) (hc : 0 < c) (hch : c < ‖b γ‖ / 2)
    (hd : 0 < δ) (hd' : δ < (‖b γ‖ / 2 - c)^2 / V) :
    GrossFrequency.conclusion c δ :=
  GrossFrequency.quantitative (Variance.pos WindowCore.mass hb)
    (normalized hγ hb h) hc hch hd hd'

theorem ordinary (h : ExplicitInput.PublishedBound) (a : ℕ)
    (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23) :
    (fun y => (piLT a y : ℝ) - AbelPrime.Li y / 8) =O[atTop]
      (fun y => Real.sqrt y * Real.log y) :=
  PrimeBounds.ordinary (ExplicitInput.strict_of_inclusive h) a ha

end Quantitative
end
#print axioms Quantitative.converges
#print axioms Quantitative.normalized
#print axioms Quantitative.two_signs
#print axioms Quantitative.ordinary
