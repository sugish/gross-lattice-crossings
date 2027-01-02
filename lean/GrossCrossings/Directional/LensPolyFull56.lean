import GrossCrossings.Directional.LensPolyBridge56
import GrossCrossings.Directional.LensPolyLower56
import GrossCrossings.Directional.LensPolySmall56
import GrossCrossings.Directional.LensPolyZero56
import GrossCrossings.Directional.LensSquareFull55

/-!
# The exact range for the integral identity and the total power substitution

The inner variable X records x-exponents at a specified homogeneous degree.
The outer variable records the power index. Both reductions use the
same integral polynomials as the mixed identity.
-/

namespace GrossCrossings.Directional.LensPoly56
open Polynomial LensStop53 LensTwoCarriesGeneral47

variable {p Q k A : ℕ}

/-- Compare every coefficient of the outer variable after both truncations. -/
def TotalEquation (p Q k : ℕ) (F : Polynomial ℤ) : Prop :=
  ∀ a : ℕ, Agrees Q (k-1+(p-1)*a) ((total p Q k F).coeff a) ((target p k F).coeff a)

def Pass (p Q k : ℕ) : Prop :=
  ∃ F G : Polynomial ℤ, Agrees Q k (C (p:ℤ)*(X*F+G)) ((X+1)^k) ∧
    TotalEquation p Q k F ∧ TotalEquation p Q k G

theorem total_iff (hp : p.Prime) (F : Polynomial ℤ) :
    TotalEquation p Q k F ↔ Equations p Q k F := by
  constructor
  · intro h a _
    simpa only [total_coeff p Q k a F hp.pos, target_coeff] using h a
  · intro h a
    by_cases ha : 1 ≤ a
    · rw [total_coeff p Q k a F hp.pos, target_coeff]
      exact h a ha
    · rw [show a = 0 by omega]
      exact degree_zero p Q k F hp.pos

/-- Below Q both existential problems are impossible by their integral terms.
Only at and above Q do we identify individual rows. -/
theorem pass_iff (hp : p.Prime) (ho : Odd p) :
    Pass p Q k ↔ System p Q k := by
  by_cases hk : Q ≤ k
  · rw [← bridge hp ho hk]
    simp only [Pass, total_iff hp]
  · have hlt := Nat.lt_of_not_ge hk
    exact ⟨fun ⟨F,G,h,_,_⟩ => (below hp hlt F G h).elim,
      fun h => (system_below hp hlt h).elim⟩

theorem classification (hp : p.Prime) (h3 : 3 ≤ p) (A k : ℕ) :
    Pass p (p^A) k ↔ p^A ≤ k ∧ (A ≤ 2 ∨ K p A < k) := by
  rw [pass_iff hp (hp.odd_of_ne_two (by omega))]
  by_cases hk : p^A ≤ k
  · by_cases ha : 3 ≤ A
    · simp [hk, show ¬ A ≤ 2 by omega, LensAdvance54.solvable_iff hp h3 ha hk]
    · simp [hk, show A ≤ 2 by omega, LensSquare55.small hp (by omega : A ≤ 2) hk]
  · simp [hk, system_below hp (Nat.lt_of_not_ge hk)]

theorem five (k : ℕ) : Pass 5 125 k ↔ 222 ≤ k := by
  have h : Pass 5 125 k ↔ 125 ≤ k ∧ (3 ≤ 2 ∨ 221 < k) :=
    classification (p := 5) (by decide) (by decide) 3 k
  rw [h]
  omega

#print axioms total_iff
#print axioms pass_iff
#print axioms classification
#print axioms five

end GrossCrossings.Directional.LensPoly56
