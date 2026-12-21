import GrossCrossings.Directional.RamifiedLimit

/-!
# Maximal orders in a prescribed ramified algebra

Global uniqueness of the rational symbols is an explicit hypothesis.
The local calculation for every trace basis then gives the abstract
classification needed for the cutoff and its spectrum. The prescribed
algebra need not come with a reference order.
-/

open Filter
namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderSubring

/-- The global classification input, restricted to positive integral
parameters and the ramification set consisting of p and infinity. -/
def GlobalSymbolUniqueness : Prop :=
  ∀ (p a b c d : ℕ), p.Prime → 0 < a → 0 < b → 0 < c → 0 < d →
    SymbolRamification p a b → SymbolRamification p c d →
    Nonempty (QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) ≃ₐ[ℚ]
      QuaternionAlgebra ℚ (-(c : ℚ)) 0 (-(d : ℚ)))

namespace GlobalSymbolUniqueness

variable (hu : GlobalSymbolUniqueness)
include hu

section
variable {p : ℕ} {A B : Subalgebra ℚ H}

/-- Change presentations on both sides of the symbol isomorphism. -/
theorem equiv (hp : p.Prime) (hA : RamifiedModel p A) (hB : RamifiedModel p B) :
    Nonempty (A ≃ₐ[ℚ] B) := by
  obtain ⟨a,b,ha,hb,⟨e⟩,hr⟩ := hA
  obtain ⟨c,d,hc,hd,⟨f⟩,hs⟩ := hB
  obtain ⟨g⟩ := hu p a b c d hp ha hb hc hd hr hs
  exact ⟨(e.symm.trans g).trans f⟩

/-- The smaller threshold suffices for the local calculation. -/
theorem rationalClass (hp : p.Prime) (hs : 138240 ≤ p) (hA : RamifiedModel p A) :
    RationalClass p A := by
  rintro S ⟨O⟩
  let : Fact p.Prime := ⟨hp⟩
  exact hu.equiv hp (order_symbol_ramification hs O) hA

theorem maximal_eq_matrix (hp : p.Prime) (hs : 1468408 ≤ p) (hA : RamifiedModel p A) :
    maximalMaximum A = matrixMaximum p :=
  GrossBridge.maximal_eq_matrix hp hs (hu.rationalClass hp (by omega) hA)

/-- The cutoff covers every ordered pair and is attained by a pair
of maximal orders of the prescribed algebra. -/
theorem exactMaximum (hp : p.Prime) (hs : 1468408 ≤ p) (hA : RamifiedModel p A) :
    ExactMaximum A (maximalMaximum A) := by
  have hc := hu.rationalClass hp (by omega) hA
  obtain ⟨S,⟨O⟩,he⟩ := maximal_model hp hs hc
  exact ⟨maximal_cover_model hp hs O he,maximal_attained hp hs hc⟩

theorem bounds (hp : p.Prime) (hs : 1468408 ≤ p) (hA : RamifiedModel p A) :
    p < 6 * maximalMaximum A ∧ 23 * maximalMaximum A ≤ 8*p+121 := by
  rw [hu.maximal_eq_matrix hp hs hA, ← type_eq_matrix hp.pos]
  exact type_bounds hp hs

end

section
variable (A : ℕ → Subalgebra ℚ H)
    (hA : ∀ᶠ p in throughPrimes, RamifiedModel p (A p))
include hA

/-- The family may be prescribed arbitrarily away from the prime tail. -/
theorem rationalClass_eventually :
    ∀ᶠ p in throughPrimes, RationalClass p (A p) := by
  have hp : ∀ᶠ p in throughPrimes, Nat.Prime p ∧ 138240 ≤ p := by
    rw [throughPrimes, eventually_inf_principal, eventually_atTop]
    exact ⟨138240, fun _ hs h => ⟨h,hs⟩⟩
  filter_upwards [hp,hA] with p h hr
  exact hu.rationalClass h.1 h.2 hr

theorem maximal_eventually :
    ∀ᶠ p in throughPrimes, maximalMaximum (A p) = matrixMaximum p :=
  GrossBridge.maximal_eventually A (hu.rationalClass_eventually A hA)

theorem maximal_spectrum : SpectrumStatement (fun p => maximalMaximum (A p)) :=
  GrossBridge.maximal_spectrum A (hu.rationalClass_eventually A hA)

theorem maximal_liminf :
    liminf (primeRatio (fun p => maximalMaximum (A p))) throughPrimes = 1/6 :=
  (hu.maximal_spectrum A hA).1

theorem maximal_limsup :
    limsup (primeRatio (fun p => maximalMaximum (A p))) throughPrimes = 8/23 :=
  GrossBridge.maximal_limsup A (hu.rationalClass_eventually A hA)

theorem maximal_correction :
    limsup (fun p : ℕ => 23*(maximalMaximum (A p) : ℤ)-8*(p:ℤ)) throughPrimes = 121 :=
  GrossBridge.maximal_correction A (hu.rationalClass_eventually A hA)

end

end GlobalSymbolUniqueness
end GrossCrossings.Directional.GrossBridge
