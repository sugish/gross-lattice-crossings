import GrossCrossings.Directional.LensMVPower57
import GrossCrossings.Directional.LensMVTimes57
import GrossCrossings.Directional.LensPolyBridge56

/-! # Independence of the reduced-power equations from the representative -/

namespace GrossCrossings.Directional.LensMV57

open Polynomial LensPoly56

/-- Only the coefficients surviving both truncations are required on either
side of a reduced-power equation. No equality outside that window is used. -/
theorem equations_same {p Q k : ℕ} {F G : Polynomial ℤ}
    (h : Same p Q k F G) (ho : Odd p) (hk : Q ≤ k) :
    Equations p Q k F ↔ Equations p Q k G := by
  unfold Equations Agrees
  refine forall_congr' fun a => forall_congr' fun _ => forall_congr' fun n =>
    forall_congr' fun hn => forall_congr' fun hd => forall_congr' fun hm => ?_
  rw [coeff_C_mul, coeff_C_mul, same_power h ho hk a n hn hd hm, same_times h hk a n hn hd hm]

#print axioms equations_same

end GrossCrossings.Directional.LensMV57
