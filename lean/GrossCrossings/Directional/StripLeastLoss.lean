import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arithmetic of the triple loss

The simplex moments and the signed-sum transfer are paper inputs.
The error E in the transfer is an absolute loss in prime mass.
For positive B, the bound M ≥ -B/100000 holds eventually if M = o(B).
-/

namespace GrossCrossings.Directional.StripLeastLoss
noncomputable section

def mean (θ : ℝ) : ℝ :=
  let h := 3 * θ - 1
  θ ^ 3 - h * θ ^ 2 + h ^ 2 * θ / 4 - h ^ 3 / 60

def loss (θ : ℝ) : ℝ :=
  (3 * θ - 1) ^ 2 / 6 * (27 + (1 - 27 * mean θ) / ((1 - 2 * θ) * θ ^ 2))

theorem reciprocal {m z : ℝ} (hm : 0 < m) (hl : m ≤ z) (hu : z ≤ 1 / 27) :
    1 / z ≤ 27 + (1 - 27 * z) / m := by
  have hz := hm.trans_le hl
  calc
    1 / z = 27 + (1 - 27 * z) / z := by field_simp; ring
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left (by linarith) hm hl) _

theorem loss_376 :
    mean (47 / 125) = 1071281 / 29296875 ∧
    loss (47 / 125) = 1199201408 / 16049765625 ∧
    loss (47 / 125) < 7472 / 100000 := by
  norm_num [loss, mean]

theorem loss_3759 :
    mean (3759 / 10000) = 548529469063 / 15000000000000 ∧
    loss (3759 / 10000) = 460230191651812711 / 6188975478000000000 ∧
    loss (3759 / 10000) < 7437 / 100000 := by
  norm_num [loss, mean]

/-- Both tests in the table, and an extra loss of one ten-thousandth. -/
theorem transfer_376 {A B M S E I : ℝ} (hb : 0 < B) (hi : 2 * I ≤ loss (47 / 125))
    (ha : (1 - 2 * I) * B + M + S - E ≤ A) (hm : -(1 / 100000) * B ≤ M) :
    (-(920 / 1000) * B ≤ S → E ≤ B / 10000 → 5 / 1000 * B ≤ A) ∧
    (-(925 / 1000) * B ≤ S → E ≤ B / 50000 → 25 / 100000 * B ≤ A) ∧
    (-(925 / 1000) * B ≤ S → E ≤ B / 10000 → 17 / 100000 * B ≤ A) := by
  have h := mul_lt_mul_of_pos_right (hi.trans_lt loss_376.2.2) hb
  refine ⟨?_, ?_, ?_⟩ <;> intro hs he <;> linarith

theorem transfer_3759 {A B M S E I : ℝ} (hb : 0 < B) (hi : 2 * I ≤ loss (3759 / 10000))
    (ha : (1 - 2 * I) * B + M + S - E ≤ A) (hm : -(1 / 100000) * B ≤ M)
    (hs : -(925 / 1000) * B ≤ S) (he : E ≤ B / 10000) :
    52 / 100000 * B ≤ A := by
  have h := mul_lt_mul_of_pos_right (hi.trans_lt loss_3759.2.2) hb
  linarith

end
end GrossCrossings.Directional.StripLeastLoss
