import LawActual
import LawAtoms
import LawTransport

/-!
# The same closed probability for order types, including its atoms
-/
noncomputable section
namespace LowerLaw
open Filter Topology MeasureTheory Set
open GrossCrossings.GrossModel GrossCrossings.Directional
open GrossCrossings.Directional.GrossBridge GrossCrossings.Directional.Tail

theorem type_identified :
    ∃ μ : ProbabilityMeasure ℝ, Tendsto (primeLaw (primeRatio typeMaximum)) atTop (𝓝 μ) ∧
      ∀ x : ℝ, 20 < x → (μ : Measure ℝ).real (Iic (slope x)) = mass x := by
  obtain ⟨μ,hw⟩ := gross_weak
  exact ⟨μ,type_weak_of_gross hw,fun _ hx => exact_cdf hw hx⟩

theorem maximal_identified (A : ℕ → Subalgebra ℚ H)
    (hc : ∀ᶠ p in throughPrimes, RationalClass p (A p)) :
    ∃ μ : ProbabilityMeasure ℝ,
      Tendsto (primeLaw (primeRatio (fun p => maximalMaximum (A p)))) atTop (𝓝 μ) ∧
      ∀ x : ℝ, 20 < x → (μ : Measure ℝ).real (Iic (slope x)) = mass x := by
  obtain ⟨μ,hw⟩ := gross_weak
  exact ⟨μ,maximal_weak_of_gross A hc hw,fun _ hx => exact_cdf hw hx⟩

theorem atoms :
    ∃ μ : ProbabilityMeasure ℝ, Tendsto (primeLaw statistic) atTop (𝓝 μ) ∧
      (∀ x : ℝ, 20 < x →
        (0 < (μ : Measure ℝ).real {slope x} ↔ ∃ i q, Good i q ∧ point i q = x)) ∧
      ∀ i q, Good i q → 20 < point i q →
        (μ : Measure ℝ).real {slope (point i q)} = dropAt i (point i q) := by
  obtain ⟨μ,hw⟩ := gross_weak
  have h := fun (x : ℝ) (hx : 20 < x) => exact_cdf hw hx
  exact ⟨μ,hw,fun _ hx => atom_pos_iff μ h hx,fun _ _ hq hx => atom_at_point μ h hq hx⟩

end LowerLaw
end

#print axioms LowerLaw.type_identified
#print axioms LowerLaw.maximal_identified
#print axioms LowerLaw.atoms
