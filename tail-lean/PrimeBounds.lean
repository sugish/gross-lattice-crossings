import VerifiedLocal
import FromExplicit
import LogGrowth
import PsiGrowth

/-!
# Ordinary strict counts under the classical truncated explicit formula
Local zero counts are theorems in VerifiedLocal. The argument does not
assume an estimate for primes, a Fourier approximation, or LI.
-/
noncomputable section
namespace PrimeBounds
open Filter Asymptotics PrimeTransfer ExplicitInput GrossCrossings.Directional.Tail

theorem weighted (h : Lemma4) (a : ℕ)
    (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23) :
    psiDev a =O[atTop] (fun y => Real.sqrt y * Real.log y ^ 2) := by
  obtain ⟨C,hC,ho⟩ := VerifiedZeros.bins
  have hb := Spectrum.bin hC (ho Spectrum.F) (a : ZMod 24) 1 (by decide) (by decide)
  exact PsiGrowth.psi a (LogGrowth.signal_bound hb) (ExplicitInput.row h a 1 ha le_rfl)

theorem ordinary (h : Lemma4) (a : ℕ)
    (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23) :
    (fun y => (piLT a y : ℝ) - AbelPrime.Li y / 8) =O[atTop]
      (fun y => Real.sqrt y * Real.log y) :=
  prime_isBigO a ha (weighted h a ha)

end PrimeBounds
end
#print axioms PrimeBounds.weighted
#print axioms PrimeBounds.ordinary
