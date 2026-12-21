import LawClosed
import PrimeWindows

/-!
# Oscillation for the limiting law of the Gross lattice statistic

The centering uses the same interval integral as the prime-count theorem.
Only closed probabilities of the limiting law occur in the observable.
The order of the two limits in cut_density is essential.
-/
noncomputable section
namespace LowerLaw
open Filter Topology MeasureTheory Set
open GrossCrossings.Directional.Tail

def latticeError (μ : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  -Real.log ((μ : Measure ℝ).real (Iic (slope x))) / Real.log 2 - 9 -
    (TailObservable.li (3*x)/8 + TailObservable.li x/8 +
      TailObservable.li (5*x)/8 + TailObservable.li (25*x)/8)

def latticeSignal (μ : ProbabilityMeasure ℝ) (u : ℝ) : ℝ :=
  u * Real.exp (-u/2) * latticeError μ (Real.exp u)

theorem signal_eq {μ : ProbabilityMeasure ℝ} (hw : Tendsto (primeLaw statistic) atTop (𝓝 μ))
    {u : ℝ} (hu : Real.log 21 ≤ u) : latticeSignal μ u = TailObservable.Y u := by
  have hx : 20 < Real.exp u := lt_of_lt_of_le (by norm_num : (20:ℝ) < 21)
    ((Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 21)).mp hu)
  unfold latticeSignal latticeError TailObservable.Y TailObservable.E
  rw [exact_cdf hw hx]

/-- The same two constants work for all windows, independently of the start. -/
theorem oscillation :
    ∃ μ : ProbabilityMeasure ℝ, Tendsto (primeLaw statistic) atTop (𝓝 μ) ∧
      ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ U : ℝ, Real.log 21 ≤ U →
        δ*L < volume.real (Icc U (U+L) ∩ {u | c < latticeSignal μ u}) ∧
        δ*L < volume.real (Icc U (U+L) ∩ {u | c < -latticeSignal μ u}) := by
  obtain ⟨μ,hw⟩ := gross_weak
  obtain ⟨c,hc,δ,hδ,h⟩ := PrimeWindows.both
  refine ⟨μ,hw,c,hc,δ,hδ,?_⟩
  filter_upwards [h] with L hL
  intro U hU
  have he (P : ℝ → Prop) :
      Icc U (U+L) ∩ {u | P (latticeSignal μ u)} =
        Icc U (U+L) ∩ {u | P (TailObservable.Y u)} := by
    ext u
    change (u ∈ Icc U (U+L) ∧ P (latticeSignal μ u)) ↔ u ∈ Icc U (U+L) ∧ P (TailObservable.Y u)
    exact and_congr_right fun hu => by rw [signal_eq hw (hU.trans hu.1)]
  rw [he (fun y => c < y),he (fun y => c < -y)]
  exact hL U hU

end LowerLaw
end
#print axioms LowerLaw.signal_eq
#print axioms LowerLaw.oscillation
