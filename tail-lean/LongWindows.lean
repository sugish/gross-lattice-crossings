import Spectrum
import GrossFrequency
import RowLimit

/-!
# Uniform two-sided frequencies for the strict prime-count model
The approximation input for each row is pointwise, at a moving common
height. No uniformity in a window start, moment, or LI hypothesis enters.
-/
noncomputable section
namespace LongWindows
open Spectrum TailObservable UniformFourier MovingSeries Filter Topology ResidueCount

def part (a d : ℕ) := CoeffBin.part (a : ZMod 24) d
def Row (a d : ℕ) : Prop :=
  Tendsto (fun u => (LogSubstitution.f a d u : ℂ) - signal F (part a d) u) atTop (𝓝 0)

theorem identity (t : ℝ) :
    b t = part 13 3 t + part 17 1 t + part 19 5 t + part 23 25 t := by
  simp only [b, GrossSeries24.four, part, CoeffBin.part, Nat.cast_ofNat]

theorem approx {C T γ : ℝ} (hc : 0 ≤ C) (h : CoeffBin.orderBound F C)
    (hT : 0 < T) (ht : γ ∈ Height24.heights T)
    (h₁ : Row 13 3) (h₂ : Row 17 1) (h₃ : Row 19 5) (h₄ : Row 23 25) :
    ∃ V > (0:ℝ), Approx Y b (Real.log 21) γ V := by
  have H (a d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 25) : GlueSeries.BinBound F (part a d) :=
    Spectrum.bin hc h _ _ hd hd'
  have A := H 13 3 (by decide) (by decide)
  have B := H 17 1 (by decide) (by decide)
  have J := H 19 5 (by decide) (by decide)
  have D := H 23 25 (by decide) (by decide)
  obtain ⟨V,hV,hV'⟩ := GlueSeries.sum_approx trunc (fun r _ => Spectrum.zero r)
    (γ := γ) ⟨2*T, by positivity, Spectrum.mem hT ht⟩ identity A B J D
  have pA := A.bounded trunc
  have pB := B.bounded trunc
  have pJ := J.bounded trunc
  have pD := D.bounded trunc
  have hr := WeightedExpansion.transfer
    (RowLimit.of_approx (a := 13) (d := 3) (by decide) pA h₁)
    (RowLimit.of_approx (a := 17) (d := 1) (by decide) pB h₂)
    (RowLimit.of_approx (a := 19) (d := 5) (by decide) pJ h₃)
    (RowLimit.of_approx (a := 23) (d := 25) (by decide) pD h₄)
  exact ⟨V,hV,transfer_four hV' hr Y_integrable Y_sq_integrable pA pB pJ pD⟩

end LongWindows
end
#print axioms LongWindows.approx
