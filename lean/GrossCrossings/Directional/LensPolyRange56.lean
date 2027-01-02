import GrossCrossings.Directional.LensPolyBase56

/-! # Reversing the surviving coefficient interval

The positive degree shift excludes a spurious index when the truncated
width is zero. The surviving positions are paired by n = Q-1-i.
-/

namespace GrossCrossings.Directional.LensPoly56

open Polynomial LensRelative52

theorem range_iff {R : Type} [Semiring R] (Q k m : ℕ) (hk : Q ≤ k) (hm : 0 < m)
    (F G : Polynomial R) :
    Agrees Q (k-1+m) F G ↔
      ∀ i, i+m ≤ width Q k → F.coeff (Q-1-i) = G.coeff (Q-1-i) := by
  unfold Agrees width
  constructor
  · intro h i hi
    exact h (Q-1-i) (by omega) (by omega) (by omega)
  · intro h n hn hd _
    have he := h (Q-1-n) (by omega)
    rwa [show Q-1-(Q-1-n) = n by omega] at he

#print axioms range_iff

end GrossCrossings.Directional.LensPoly56
