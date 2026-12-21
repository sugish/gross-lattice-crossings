import LongWindows
import Average24
import ErrorDecay
import AlignZeros
import ScaleSignal

/-!
# The character formula implies all four moving approximations
All four scales use the same height exp u. The error limit is obtained
before taking a mean. A jump at a prime power is included in the bound.
-/
noncomputable section
namespace ExplicitInput
open GrossTail24 Filter Topology LongWindows Multiplicity24

theorem split_ave (a : ℕ) (x T : ℝ) :
    ave a (fun χ => err χ x T) = ave a (fun χ => twist χ x - pole χ x) +
      ave a (fun χ => ∑ t ∈ Spectrum.F T, term χ x (point t)) := by
  simp_rw [err, align]
  simp only [ave, mul_add, Finset.sum_add_distrib]

theorem row (h : Lemma4) (a d : ℕ) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23)
    (hd : 1 ≤ d) : LongWindows.Row a d := by
  refine (decay h a d hd).congr' ?_
  filter_upwards with u
  rw [split_ave, ave_main a ha, LongWindows.part, ← ave_zero a d hd]
  simp only [LogSubstitution.f, Complex.ofReal_mul]
  ring

theorem approximation (h : Lemma4) {C T γ : ℝ} (hc : 0 ≤ C)
    (hm : CoeffBin.orderBound Spectrum.F C) (hT : 0 < T) (ht : γ ∈ Height24.heights T) :
    ∃ V > (0:ℝ), UniformFourier.Approx TailObservable.Y ResidueCount.b (Real.log 21) γ V :=
  LongWindows.approx hc hm hT ht
    (row h _ _ (by decide) (by decide)) (row h _ _ (by decide) (by decide))
    (row h _ _ (by decide) (by decide)) (row h _ _ (by decide) (by decide))

end ExplicitInput
end
#print axioms ExplicitInput.row
#print axioms ExplicitInput.approximation
