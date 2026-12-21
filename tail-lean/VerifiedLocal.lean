import Survival
import Zeta23.ThmE.LocalCountChi
import Zeta23.RvM.LocalCount

/-! Close the local inputs for all conductors, including conductor one. -/
noncomputable section
namespace VerifiedZeros
open GrossTail24 LocalMultiplicity DirichletCharacter Height24

theorem zeta_local : LocalBound riemannZeta :=
  Zeta23.RvM.zeta_local_zero_count

theorem chi_local (χ : Char24) (hq : 1 < χ.conductor) :
    LocalBound (@LFunction χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter) := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact Zeta23.ThmE.localCountChi hq χ.primitiveCharacter_isPrimitive

theorem bins : ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ℝ → Finset ℝ, CoeffBin.orderBound F C :=
  BinFromLocal.orderBound zeta_local chi_local

theorem level_count (χ : Char24) (T : ℝ) :
    Count χ T = (@Zeta23.ThmE.NcountL χ.conductor ⟨χ.conductor_ne_zero⟩
      χ.primitiveCharacter T (2*T) : ℝ) := countPrimitive χ T

theorem zeta_count (χ : Char24) (hc : χ.conductor = 1) (T : ℝ) :
    Count χ T = (Zeta23.Ncount T (2*T) : ℝ) := countZeta χ hc T

end VerifiedZeros
end
#print axioms VerifiedZeros.bins
#print axioms VerifiedZeros.level_count
#print axioms VerifiedZeros.zeta_count
