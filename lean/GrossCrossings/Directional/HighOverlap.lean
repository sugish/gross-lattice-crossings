import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Exponent losses at the intersections with common Poisson frequencies

The exponents x, y, g represent the interval lengths and the conductor.
The arithmetic bounds leading to the two expressions below are inputs.
The combined estimate allows a fixed 0.001 loss in the lower bound on y
to account for the constant at the end of the range.
-/

namespace GrossCrossings.Directional.HighOverlap
noncomputable section

def crt (x y z g : ℝ) : ℝ :=
  49 / 1000 + 125 / 1000000 + 1 / 10000 - g / 2 +
    (max 0 (z - x) + max 0 (z - y)) / 2

def packets (x y w g : ℝ) : ℝ :=
  49 / 1000 + 125 / 1000000 - g / 2 +
    (max 0 (w - x / 2) + max 0 (w - y / 2)) / 2

theorem crt_margin {x y z g : ℝ}
    (hx : 125275 / 1000000 ≤ x) (hzy : z ≤ y)
    (hy : y ≤ 374475 / 1000000) (hg : 3745 / 10000 ≤ g) :
    crt x y z g ≤ -(13425 / 1000000) := by
  have h₁ : max 0 (z - x) ≤ 2492 / 10000 :=
    max_le (by linarith) (by linarith)
  have h₂ : max 0 (z - y) ≤ 0 := max_le le_rfl (by linarith)
  unfold crt
  linarith

theorem packet_margin {x y w g ε : ℝ}
    (hx : 125275 / 1000000 ≤ x) (he : 0 ≤ ε)
    (hy : 249875 / 1000000 - ε ≤ y)
    (hw : w ≤ 1664 / 10000) (hg : 3745 / 10000 ≤ g) :
    packets x y w g ≤ -(655125 / 10000000) + ε / 4 := by
  have h₁ : max 0 (w - x / 2) ≤ 1037625 / 10000000 :=
    max_le (by linarith) (by linarith)
  have h₂ : max 0 (w - y / 2) ≤ 414625 / 10000000 + ε / 2 :=
    max_le (by linarith) (by linarith)
  unfold packets
  linarith

theorem both {x y z w g : ℝ}
    (hx : 125275 / 1000000 ≤ x)
    (hlo : 249875 / 1000000 - 1 / 1000 ≤ y)
    (hhi : y ≤ 374475 / 1000000) (hzy : z ≤ y)
    (hw : w ≤ 1664 / 10000) (hg : 3745 / 10000 ≤ g) :
    max (crt x y z g) (packets x y w g) ≤ -(13 / 1000) := by
  have h₁ := crt_margin hx hzy hhi hg
  have h₂ := packet_margin (ε := 1 / 1000) hx (by linarith) hlo hw hg
  exact max_le (by linarith) (by linarith)

end
end GrossCrossings.Directional.HighOverlap
