import SameRamification
import GrossCrossings.Directional.PrescribedModel

/-!
# All prescribed ramified models

Both the local input for trace bases and global classification are
checked by Lean in this build. No choice of a reference order is needed.
-/

open Filter
namespace GrossCrossings.Directional.GrossBridge
open GrossModel

theorem global_symbol_uniqueness : GlobalSymbolUniqueness := by
  intro p a b c d _ ha hb hc hd hab hcd
  apply same_ramification ha hb hc hd
  intro ℓ hℓ
  exact ((hab.2.2 ℓ).1).trans ((hcd.2.2 ℓ).1).symm

theorem prescribed_equiv {p : ℕ} {A B : Subalgebra ℚ H}
    (hp : p.Prime) (hA : RamifiedModel p A) (hB : RamifiedModel p B) :
    Nonempty (A ≃ₐ[ℚ] B) :=
  global_symbol_uniqueness.equiv hp hA hB

theorem prescribed_class {p : ℕ} {A : Subalgebra ℚ H}
    (hp : p.Prime) (hs : 138240 ≤ p) (hA : RamifiedModel p A) :
    RationalClass p A :=
  global_symbol_uniqueness.rationalClass hp hs hA

/-- The bound is attained inside this very algebra. -/
theorem prescribed_maximum {p : ℕ} {A : Subalgebra ℚ H}
    (hp : p.Prime) (hs : 1468408 ≤ p) (hA : RamifiedModel p A) :
    ExactMaximum A (maximalMaximum A) ∧ maximalMaximum A = matrixMaximum p ∧
    p < 6 * maximalMaximum A ∧ 23 * maximalMaximum A ≤ 8*p+121 :=
  ⟨global_symbol_uniqueness.exactMaximum hp hs hA,
   global_symbol_uniqueness.maximal_eq_matrix hp hs hA,
   global_symbol_uniqueness.bounds hp hs hA⟩

variable (A : ℕ → Subalgebra ℚ H)
    (hA : ∀ᶠ p in throughPrimes, RamifiedModel p (A p))
include hA

theorem prescribed_eventually : ∀ᶠ p in throughPrimes, RationalClass p (A p) :=
  global_symbol_uniqueness.rationalClass_eventually A hA

theorem prescribed_limits :
    (∀ᶠ p in throughPrimes, maximalMaximum (A p) = matrixMaximum p) ∧
    SpectrumStatement (fun p => maximalMaximum (A p)) ∧
    liminf (primeRatio (fun p => maximalMaximum (A p))) throughPrimes = 1/6 ∧
    limsup (primeRatio (fun p => maximalMaximum (A p))) throughPrimes = 8/23 ∧
    limsup (fun p : ℕ => 23*(maximalMaximum (A p) : ℤ)-8*(p:ℤ)) throughPrimes = 121 :=
  ⟨global_symbol_uniqueness.maximal_eventually A hA,
   global_symbol_uniqueness.maximal_spectrum A hA,
   global_symbol_uniqueness.maximal_liminf A hA,
   global_symbol_uniqueness.maximal_limsup A hA,
   global_symbol_uniqueness.maximal_correction A hA⟩

end GrossCrossings.Directional.GrossBridge
