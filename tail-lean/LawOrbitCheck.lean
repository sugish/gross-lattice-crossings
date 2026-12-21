import LawOrbitRows
import OrbitData

/-!
# Checking the short-axis square-class certificate

The kernel checks the lookup at every reduced residue, including the
selected multiplier and compatibility modulo the common divisor with
24. It separately checks every threshold on each representative.
The represented scores themselves remain a separate input.
-/

namespace LowerLaw.OrbitData

set_option maxHeartbeats 40000000
set_option maxRecDepth 18000

theorem hcover : ∀ d ∈ List.range 300, 3 ≤ d → OrbitCover d (lookup d) (reps d) := by
  decide +kernel

theorem hrows : ∀ d ∈ List.range 300, 3 ≤ d → OrbitRows d (reps d) := by
  decide +kernel

theorem checked (score : ℤ → ℤ → ℕ)
    (hsquare : ∀ {r s d a : ℤ}, 3 ≤ d → d < 300 → IsCoprime a d →
      s ≡ a^2*r [ZMOD d] → score d r = score d s)
    (hscore : ∀ d ∈ List.range 300, 3 ≤ d → ∀ z ∈ reps d, score d z.1 = z.2) :
    FiniteRows score :=
  finiteRows_of_orbits score lookup reps hsquare hcover hrows hscore

end LowerLaw.OrbitData

#print axioms LowerLaw.OrbitData.hcover
#print axioms LowerLaw.OrbitData.hrows
#print axioms LowerLaw.OrbitData.checked
