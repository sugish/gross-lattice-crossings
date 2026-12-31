import GrossCrossings.Directional.LensProfile31
import GrossCrossings.Directional.LensVanish31

/-!
# Topological inputs, isolated from the filtered ring calculation

A difference map is an actual continuous map of spheres. The remaining
construction of a filtered Euler model from spectra is an explicit hypothesis.
The localization, restriction and Euler-to-section comparison are not axioms.
-/
namespace GrossCrossings.Directional.LensData31
open LensSphere31 LensTransfer31

def Difference (p n k : ℕ) [NeZero p] : Prop :=
  ∃ B : S n × S n → S k, Continuous B ∧
    ∀ (a b : C p) x y, B (a • x, b • y) = (a⁻¹*b) • B (x,y)

/-- Ring data for the balanced single-step argument.
Y includes the sign of the second pure Euler class. -/
structure Layer (p a b c : ℕ) [NeZero p] where
  R : Type
  A : Type
  [rr : CommRing R]
  [ra : CommRing A]
  φ : R →+* A
  F : ℕ → Ideal R
  X : R
  Y : R
  E : R
  t : R
  descending : Antitone F
  multiply : Multiplicative F
  cutoff : F (2*c-1) = ⊥
  rank : t ∈ F 1
  invariant : Jump F t (2*(p-1))
  transfer : (p:R) * X = t*X
  error : E ∈ F 2
  first : φ X ^ (p^(a-b)) = 0
  second : φ Y ^ (p^(a-b)) = 0
  section_of_vanishing :
    2*p^a-c = p^b * (2*p^(a-b)-1) + (p^b-c) →
    2*(2*p^a-c) ≥ (2*c-2)+3 →
    φ (X+Y+E) ^ (2*p^(a-b)-1) = 0 →
    Difference p (p^a) (2*p^a-c)

variable {p a b c : ℕ} [NeZero p]

theorem Layer.difference (D : Layer p a b c) (hp : p.Prime) (ho : 3 ≤ p)
    (ha : 1 ≤ a) (hb : 2*b ≤ a) (hc : 0 < c) (hC : c ≤ 1+b*(p-1)) :
    Difference p (p^a) (2*p^a-c) := by
  let := D.rr
  let := D.ra
  obtain ⟨_,_,_,hd,hstable⟩ := LensGrowth31.dimensions_of_le ho ha hb hC
  apply D.section_of_vanishing hd hstable
  exact LensVanish31.euler_power D.φ hp ho hb hc hC D.descending D.multiply
    D.cutoff D.rank D.invariant D.transfer D.error D.first D.second

def Layers (p : ℕ) [NeZero p] : Prop :=
  ∀ a : ℕ, 1 ≤ a → Nonempty (Layer p a (a/2) (1+(a/2)*(p-1)))

#print axioms Layer.difference
end GrossCrossings.Directional.LensData31
