import GrossCrossings.Directional.CrossDual
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Parseval for gap frequencies with bounded multiplicity

The fibre bound includes zero. Distinct indices of the same residue
remain distinct in the weighted sum on the right.
-/

open Finset

namespace GrossCrossings.Directional.GapParseval

variable {d : ℕ} [NeZero d] {ι : Type*}

/-- The unnormalized transform on the full grid, with arbitrary complex weights. -/
theorem bounded_multiplicity (S : Finset ι) (f : ι → ZMod d) (w : ι → ℂ)
    {M : ℕ} (hM : ∀ t, (S.filter fun x => f x = t).card ≤ M) :
    (∑ j : ZMod d, ‖∑ x ∈ S, w x * ZMod.stdAddChar (j * f x)‖ ^ 2) ≤
      (d : ℝ) * M * ∑ x ∈ S, ‖w x‖ ^ 2 := by
  let a (t : ZMod d) := ∑ x ∈ S with f x = t, w x
  have group (j : ZMod d) :
      (∑ x ∈ S, w x * ZMod.stdAddChar (j * f x)) =
        CrossDual.packet univ id a j := by
    unfold CrossDual.packet
    rw [← sum_fiberwise S f (fun x => w x * ZMod.stdAddChar (j * f x))]
    refine sum_congr rfl fun t _ => ?_
    dsimp only [id, a]
    rw [sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [(mem_filter.mp hx).2]
  simp_rw [group]
  rw [CrossDual.packet_parseval univ id a Function.injective_id, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ t : ZMod d, (M : ℝ) * ∑ x ∈ S with f x = t, ‖w x‖ ^ 2 := by
      refine sum_le_sum fun t _ => ?_
      let F := S.filter fun x => f x = t
      have cs : (∑ x ∈ F, ‖w x‖) ^ 2 ≤ (F.card : ℝ) * ∑ x ∈ F, ‖w x‖ ^ 2 := by
        simpa using sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ)) (fun x => ‖w x‖)
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le F w) 2).trans
        (cs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM t))
          (sum_nonneg fun _ _ => sq_nonneg _)))
    _ = _ := by rw [← mul_sum, sum_fiberwise]

end GrossCrossings.Directional.GapParseval
