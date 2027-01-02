import GrossCrossings.Directional.LensMVEquiv57
import GrossCrossings.Directional.LensMVFirst58
import GrossCrossings.Directional.LensMVSecond58
import GrossCrossings.Directional.LensMVForget57
import GrossCrossings.Directional.LensMVExample58

/-!
# Separating classes by the absolute image and the two reductions

The two extra integer endpoints are needed only in the first degree.
No primality is required for this assertion about the presentation.
-/

namespace GrossCrossings.Directional.LensMV58

open LensMV57 LensPoly56 Polynomial

variable {p Q k : ℕ} {U V : Pair}

theorem criterion (hp : 0 < p) (hQ : 0 < Q) (hk : Q ≤ k) :
    Related p Q k U V ↔
      Agrees Q k (C (p:ℤ)*(X*U.1+U.2)) (C (p:ℤ)*(X*V.1+V.2)) ∧
      Same p Q k U.1 V.1 ∧ Same p Q k U.2 V.2 ∧ Edge Q k U V := by
  constructor
  · intro h
    exact ⟨forget h hk,(reduced h).1,(reduced h).2,edge hQ h⟩
  · rintro ⟨h,hf,hg,e⟩
    exact ⟨_,recovered_source p Q k U V,first_eq hk e hf,second_eq hp hk e hf hg h⟩

theorem equality (hp : 0 < p) (hQ : 0 < Q) (hk : Q ≤ k) :
    Quotient.mk (relations p Q k) U = Quotient.mk (relations p Q k) V ↔
      Agrees Q k (C (p:ℤ)*(X*U.1+U.2)) (C (p:ℤ)*(X*V.1+V.2)) ∧
      Same p Q k U.1 V.1 ∧ Same p Q k U.2 V.2 ∧ Edge Q k U V := by
  rw [← criterion hp hQ hk]
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    apply Quotient.sound
    exact h

theorem interior (hp : 0 < p) (hQ : 0 < Q) (hk : Q < k) :
    Quotient.mk (relations p Q k) U = Quotient.mk (relations p Q k) V ↔
      Agrees Q k (C (p:ℤ)*(X*U.1+U.2)) (C (p:ℤ)*(X*V.1+V.2)) ∧
      Same p Q k U.1 V.1 ∧ Same p Q k U.2 V.2 := by
  rw [equality hp hQ hk.le]
  simp [Edge, hk.ne']

#print axioms criterion
#print axioms equality
#print axioms interior

end GrossCrossings.Directional.LensMV58
