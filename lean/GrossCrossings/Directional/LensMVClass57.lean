import GrossCrossings.Directional.LensMVEquiv57
import GrossCrossings.Directional.LensMVForget57
import GrossCrossings.Directional.LensMVFull57
import GrossCrossings.Directional.LensPolyFull56

/-!
# The equations on the quotient of the two polynomial summands

This is the algebraic quotient by the incoming map, including truncations.
Identifying this quotient with the relative cohomology group and obtaining
a class from a section are separate topological steps.
-/

namespace GrossCrossings.Directional.LensMV57

open Polynomial LensPoly56 LensTwoCarriesGeneral47

variable {p Q k A : ℕ}

abbrev Classes (p Q k : ℕ) := Quotient (relations p Q k)

def Test (p Q k : ℕ) (U : Pair) : Prop :=
  Agrees Q k (C (p:ℤ)*(X*U.1+U.2)) ((X+1)^k) ∧
    TotalEquation p Q k U.1 ∧ TotalEquation p Q k U.2

theorem test_iff (hp : p.Prime) (ho : Odd p) (hk : Q ≤ k)
    {U V : Pair} (h : Related p Q k U V) : Test p Q k U ↔ Test p Q k V := by
  obtain ⟨h₁,h₂⟩ := reduced h
  simp only [Test, total_iff hp, mixed_iff h hk, equations_same h₁ ho hk, equations_same h₂ ho hk]

/-- The full test is independent of the choice of representative. -/
def OnClass (hp : p.Prime) (ho : Odd p) (hk : Q ≤ k) : Classes p Q k → Prop :=
  Quotient.lift (Test p Q k) (fun _ _ h => propext (test_iff hp ho hk h))

theorem class_iff (hp : p.Prime) (ho : Odd p) (hk : Q ≤ k) :
    (∃ u : Classes p Q k, OnClass hp ho hk u) ↔ Pass p Q k := by
  constructor
  · rintro ⟨u,hu⟩
    induction u using Quotient.inductionOn with
    | _ U => exact ⟨U.1, U.2, hu⟩
  · rintro ⟨F,G,h⟩
    exact ⟨Quotient.mk (relations p Q k) (F,G), h⟩

theorem class_range (hp : p.Prime) (h3 : 3 ≤ p) (hk : p^A ≤ k) :
    (∃ u : Classes p (p^A) k, OnClass hp (hp.odd_of_ne_two (by omega)) hk u) ↔
      A ≤ 2 ∨ K p A < k := by
  rw [class_iff, classification hp h3, and_iff_right hk]

/-- The precise geometric input for the deduction below. -/
def SectionClass [NeZero p] (hp : p.Prime) (ho : Odd p) (hk : Q ≤ k) : Prop :=
  LensSection36.HasSection p Q k → ∃ u : Classes p Q k, OnClass hp ho hk u

theorem to_section_lift [NeZero p] (hp : p.Prime) (ho : Odd p) (hk : Q ≤ k)
    (h : SectionClass hp ho hk) : LensRelative52.SectionLift p Q k := by
  intro hs
  exact ((pass_iff hp ho).mp ((class_iff hp ho hk).mp (h hs))).selected hp

theorem five (h : SectionClass (p := 5) (Q := 125) (k := 221)
    (by decide) (by decide) (by decide)) :
    (442 : ℕ∞) ≤ LensProfile31.T 5 124 ∧
      LensProfile31.T 5 125 ≤ LensProfile31.T 5 124 + 59 :=
  LensRelative52.five (to_section_lift _ _ _ h)

#print axioms test_iff
#print axioms class_range
#print axioms to_section_lift
#print axioms five

end GrossCrossings.Directional.LensMV57
