import PIBridge
import PIClosed

/-!
# Prime-count consequences with the primitive explicit formula supplied

The scale is the logarithm u of a real cutoff. The observable is the
strict prime-count model for the limiting lower tail, including its
bounded adjustment. Identification with the limiting law is separate.
-/
noncomputable section
namespace PrimeWindows
open Filter Asymptotics ResidueCount Variance FromPI PrimeTransfer
open GrossCrossings.Directional.Tail

theorem matched : Matched := matched_of explicitFormula_closed

theorem weighted (a : ℕ) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23) :
    psiDev a =O[atTop] (fun y => Real.sqrt y * Real.log y ^ 2) := by
  obtain ⟨C,hC,ho⟩ := VerifiedZeros.bins
  have hb := Spectrum.bin hC (ho Spectrum.F) (a : ZMod 24) 1 (by decide) (by decide)
  exact PsiGrowth.psi a (LogGrowth.signal_bound hb) (row_limit matched a 1 ha le_rfl)

theorem strict_counts (a : ℕ) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23) :
    (fun y => (piLT a y : ℝ) - AbelPrime.Li y / 8) =O[atTop]
      (fun y => Real.sqrt y * Real.log y) :=
  FromPI.ordinary matched a ha

theorem approximation {γ : ℝ} (hγ : 0 < γ) (hb : b γ ≠ 0) :
    UniformFourier.Approx TailObservable.Y b (Real.log 21) γ V :=
  FromPI.normalized matched hγ hb

theorem quantitative {γ c δ : ℝ}
    (hγ : 0 < γ) (hb : b γ ≠ 0) (hc : 0 < c) (hch : c < ‖b γ‖ / 2)
    (hd : 0 < δ) (hd' : δ < (‖b γ‖ / 2 - c)^2 / V) :
    GrossFrequency.conclusion c δ :=
  GrossFrequency.quantitative GrossConclusion.square_sum.2
    (approximation hγ hb) hc hch hd hd'

theorem witness :
    ∃ γ > (0:ℝ), b γ ≠ 0 ∧
      GrossFrequency.conclusion (‖b γ‖ / 4) ((‖b γ‖ / 4)^2 / V / 2) := by
  obtain ⟨γ,hγ,hb,_⟩ := VerifiedZeros.high 0
  have hp := norm_pos_iff.mpr hb
  have hV := GrossConclusion.square_sum.2
  refine ⟨γ, hγ, hb, quantitative hγ hb (by positivity) (by linarith) (by positivity) ?_⟩
  rw [show ‖b γ‖ / 2 - ‖b γ‖ / 4 = ‖b γ‖ / 4 by ring]
  exact half_lt_self (by positivity)

open Set MeasureTheory TailObservable in
theorem both :
    ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ U : ℝ, Real.log 21 ≤ U →
      δ*L < volume.real (Icc U (U+L) ∩ {u | c < Y u}) ∧
      δ*L < volume.real (Icc U (U+L) ∩ {u | c < -Y u}) := by
  obtain ⟨γ,_,hb,h⟩ := witness
  have hp := norm_pos_iff.mpr hb
  have hV := GrossConclusion.square_sum.2
  exact ⟨‖b γ‖ / 4, by positivity,
    (‖b γ‖/4)^2 / V / 2, by positivity, h⟩

end PrimeWindows
end
#print axioms PrimeWindows.strict_counts
#print axioms PrimeWindows.quantitative
#print axioms PrimeWindows.both
