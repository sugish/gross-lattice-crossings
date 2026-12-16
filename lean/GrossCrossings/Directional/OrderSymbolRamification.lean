import GrossCrossings.Directional.OrderSymbolDivision
import GrossCrossings.Directional.OrderSymbolLocal

/-!
# The ramification set of a single rational symbol

The same two parameters work over the reals and at all finite places,
including 2. This is a statement about the displayed symbol over each
field. It does not require a formalization of the global classification.
-/

namespace GrossCrossings.Directional.GrossBridge

open GrossModel OrderSubring

/-- The symbol with parameters -a and -b is division at the real place
and at the finite place p, and split at every other finite place. -/
def SymbolRamification (p a b : ℕ) : Prop :=
  (∀ x : QuaternionAlgebra ℝ (-(a : ℝ)) 0 (-(b : ℝ)), x ≠ 0 → IsUnit x) ∧
  (¬ Nonempty (QuaternionAlgebra ℝ (-(a : ℝ)) 0 (-(b : ℝ)) ≃ₐ[ℝ]
    Matrix (Fin 2) (Fin 2) ℝ)) ∧
  ∀ (l : ℕ) [Fact l.Prime],
    ((∀ x : QuaternionAlgebra ℚ_[l] (-(a : ℚ_[l])) 0 (-(b : ℚ_[l])),
      x ≠ 0 → IsUnit x) ↔ l = p) ∧
    (Nonempty (QuaternionAlgebra ℚ_[l] (-(a : ℚ_[l])) 0 (-(b : ℚ_[l])) ≃ₐ[ℚ_[l]]
      Matrix (Fin 2) (Fin 2) ℚ_[l]) ↔ l ≠ p)

/-- Every trace-basis order in the indicated range gives a rational
symbol whose local ramification is exactly prescribed. -/
theorem order_symbol_ramification {p : ℕ} [Fact p.Prime] (hs : 138240 ≤ p)
    {S : Subring H} (O : TraceBasis p S) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      Nonempty (QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) ≃ₐ[ℚ]
        Algebra.adjoin ℚ (S : Set H)) ∧ SymbolRamification p a b := by
  obtain ⟨a,b,ha,hb,e,_,_,_,_,_,_,_,hreal,hfin⟩ := order_symbol_local hs O
  refine ⟨a,b,ha,hb,⟨e⟩,?_,?_,?_⟩
  · exact not_not.mp (mt (symbol_not_division_iff ℝ a b).mp hreal)
  · exact mt (symbol_split_iff ℝ ha hb).mp hreal
  · intro l hl
    constructor
    · exact not_iff_not.mp ((symbol_not_division_iff ℚ_[l] a b).trans (hfin l))
    · exact (symbol_split_iff ℚ_[l] ha hb).trans (hfin l)

end GrossCrossings.Directional.GrossBridge
