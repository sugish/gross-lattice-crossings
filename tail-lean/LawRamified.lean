import LawResults
import LawProximity
import LawGridM

/-!
# A realization by all maximal orders in a single ramified algebra for each prime

The family is chosen once for all real arguments. Accounts of an
arbitrary prescribed family still require the separate classification
hypothesis in maximal_identified.
-/
noncomputable section
namespace LowerLaw
open Filter Topology MeasureTheory Set
open GrossCrossings.GrossModel GrossCrossings.Directional
open GrossCrossings.Directional.GrossBridge GrossCrossings.Directional.Tail

theorem best_weak {μ : ProbabilityMeasure ℝ} (hw : Tendsto (primeLaw statistic) atTop (𝓝 μ)) :
    Tendsto (primeLaw (primeRatio bestMaximum)) atTop (𝓝 μ) :=
  law_of_proximity best_close_gross hw

/-- A single choice of family works for the weak law, the entire closed tail,
the atoms and both signs of the normalized fluctuation. -/
theorem ramified_law :
    ∃ (A : ℕ → Subalgebra ℚ H) (μ : ProbabilityMeasure ℝ),
      (∀ p : ℕ, p.Prime → 1468408 ≤ p →
        RamifiedModel p (A p) ∧ ExactMaximum (A p) (maximalMaximum (A p)) ∧
        p < 6 * maximalMaximum (A p)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop, p.Prime →
        |primeRatio (fun q => maximalMaximum (A q)) p - statistic p| ≤ ε) ∧
      Tendsto (primeLaw statistic) atTop (𝓝 μ) ∧
      Tendsto (primeLaw (primeRatio (fun p => maximalMaximum (A p)))) atTop (𝓝 μ) ∧
      (∀ x : ℝ, 0 < x → (μ : Measure ℝ).real (Iic (slope x)) = rowFraction x) ∧
      (∀ x : ℝ, 20 < x →
        (μ : Measure ℝ).real (Iic (slope x)) =
          (1/2:ℝ)^(9 + (piLT 13 (3*x)+piLT 17 x+piLT 19 (5*x)+piLT 23 (25*x))) *
            (1+(1/2:ℝ)^(piLT 17 (25*x/7)-piLT 17 x))) ∧
      (∀ x : ℝ, 20 < x →
        (0 < (μ : Measure ℝ).real {slope x} ↔ ∃ i q, Good i q ∧ point i q = x)) ∧
      (∀ i q, Good i q → 20 < point i q →
        (μ : Measure ℝ).real {slope (point i q)} = dropAt i (point i q)) ∧
      ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ U : ℝ, Real.log 21 ≤ U →
        δ*L < volume.real (Icc U (U+L) ∩ {u | c < latticeSignal μ u}) ∧
        δ*L < volume.real (Icc U (U+L) ∩ {u | c < -latticeSignal μ u}) := by
  obtain ⟨μ,hw,hboth⟩ := oscillation
  have hc := fun (x : ℝ) (hx : 20 < x) => exact_cdf hw hx
  exact ⟨bestAlgebra,μ,fun _ => best_ramification,best_close_gross,hw,best_weak hw,
    fun _ hx => gross_cdf hw hx,
    fun x hx => (hc x hx).trans (mass_formula x),fun _ hx => atom_pos_iff μ hc hx,
    fun _ _ hq hx => atom_at_point μ hc hq hx,hboth⟩

end LowerLaw
end

#print axioms LowerLaw.best_weak
#print axioms LowerLaw.ramified_law
