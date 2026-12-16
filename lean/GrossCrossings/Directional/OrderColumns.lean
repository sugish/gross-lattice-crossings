import GrossCrossings.OrderPresentation
import GrossCrossings.Directional.AxisWitnessBridge

/-! Candidate integral basis from an oriented triple of pure quaternions. -/

namespace GrossCrossings.Directional.GrossBridge
open GrossModel

noncomputable def generators (M : Mat) (u v w : H) : Four → H :=
  ![1, (1/2:ℝ) • ((↑(M 1 2 : ℝ) : H) + u),
    (1/2:ℝ) • ((↑(M 2 0 : ℝ) : H) + v), (1/2:ℝ) • ((↑(M 0 1 : ℝ) : H) + w)]

end GrossCrossings.Directional.GrossBridge
