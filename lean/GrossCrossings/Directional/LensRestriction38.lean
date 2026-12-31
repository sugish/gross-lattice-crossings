import GrossCrossings.Directional.LensZero38
import GrossCrossings.Directional.LensPoleClass38
import GrossCrossings.Directional.LensCellular37

/-! From two prescribed values of the cellular product on the union of
coordinate faces to the unboundedness statement for reduced TC.
The construction of the cellular operations is still an input. -/

namespace GrossCrossings.Directional.LensRestriction38

open LensSphere31 LensCellular37 LensPoleClass38 LensZero38 LensSkeleton36 LensProfile31

variable {p q n r b d w : ℕ} [NeZero p]

/-- The homotopy is needed only on the zero locus of the first r
coefficients of the product of the conjugated and ordinary polynomials. -/
theorem patch (he : north n (stable p q r) = south n (stable p q r)) :
    Nonempty (LensResidual37.Patch p q n r) := by
  obtain ⟨V,H,hV,hH,eV,eH,h₀,h₁,hg⟩ := LensPoleClass38.path (closed q r) (stable p q r) he
  exact ⟨⟨region q r, closed q r, stable p q r,
    LensResidualVector38.v r, LensResidualVector38.continuous_v q r,
    LensResidualVector38.equiv r, fun z hz => by rw [zero_set]; exact hz,
    V, H, hV, hH, eV, eH, h₀, h₁, hg⟩⟩

/-- A concrete test for the pole classes on a finite union of coordinate
products. No class over the full sphere product appears in the test. -/
theorem difference (hk : q+2 ≤ n+r)
    (he : north n (stable p q r) = south n (stable p q r)) :
    LensData31.Difference p q (n+r) := by
  obtain ⟨D⟩ := patch he
  exact D.difference hk

/-- The target monoid is identified with the path components of the actual
section space on the entire union of faces, equipped with the compact-open
topology. In the intended model evaluate the product directly on that
union. No choice of unrelated paths on separate faces suffices. -/
structure Calculation (p b d w q : ℕ) [NeZero p] extends Terms p b d w where
  identify : B ≃ Classes p q ((2*p^d-1)*p^b) (region q (p^b-b*(p-1)))
    (stable p q (p^b-b*(p-1)))
  unit : identify 0 = south ((2*p^d-1)*p^b) (stable p q (p^b-b*(p-1)))
  value : identify (Ψ (List.replicate (2*p^d-1) Z)) =
    north ((2*p^d-1)*p^b) (stable p q (p^b-b*(p-1)))

theorem Calculation.equal (D : Calculation p b d w q) (hp : p.Prime) (hw : w ≤ d) :
    north ((2*p^d-1)*p^b) (stable p q (p^b-b*(p-1))) =
      south ((2*p^d-1)*p^b) (stable p q (p^b-b*(p-1))) := by
  rw [← D.value, D.toTerms.zero hp hw, D.unit]

def Calculation.model (D : Calculation p b d w q) : Model p b d w q where
  toTerms := D.toTerms
  comparison h := patch (D.value.symm.trans ((congrArg D.identify h).trans D.unit))

/-- The outstanding realization problem. The frame is supplied by
LensSkeleton36.block, separately from the missing cellular construction. -/
def OnFaces (p : ℕ) [NeZero p] : Prop :=
  ∀ j : ℕ, let b := stride p j
           let C := b*(p-1)
           let q := p^(2*C+b)
           LensRectFrame36.ScalarFrame p (size p j) (p^b) →
           Nonempty (Calculation p b (2*C) (2*C-2) q)

theorem unbounded (hp : p.Prime) (ho : Odd p) (h : OnFaces p) (N M : ℕ) :
    ∃ a : ℕ, 1 ≤ a ∧ N < p^a ∧ T p (p^a-1) + M < T p (p^a) := by
  apply LensCellular37.unbounded hp ho _ N M
  intro j b C q hframe
  obtain ⟨D⟩ := h j hframe
  exact ⟨D.model⟩

#print axioms patch
#print axioms difference
#print axioms Calculation.equal
#print axioms unbounded

end GrossCrossings.Directional.LensRestriction38
