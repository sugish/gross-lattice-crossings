import GrossCrossings.Directional.CrossDual
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Parseval with a bound on the mass of each gap fibre

The mass can vary within a fibre. Every residue, including zero, is
subject to the same mass bound. Positivity is needed only on the support.
-/

open Finset

namespace GrossCrossings.Directional.GapParseval

variable {d : ℕ} [NeZero d] {ι : Type*}

/-- Weighted Cauchy on one finite fibre, allowing arbitrary complex coefficients. -/
theorem fibre_energy (F : Finset ι) (w : ι → ℂ) (v : ι → ℝ)
    (hv : ∀ x ∈ F, 0 < v x) {M : ℝ} (hM : ∑ x ∈ F, v x ≤ M) :
    ‖∑ x ∈ F, w x‖ ^ 2 ≤ M * ∑ x ∈ F, ‖w x‖ ^ 2 / v x := by
  have hn : ∀ x ∈ F, 0 ≤ ‖w x‖ ^ 2 / v x :=
    fun x hx => div_nonneg (sq_nonneg _) (hv x hx).le
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le F w) 2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hM (sum_nonneg hn))
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x hx => (hv x hx).le) hn ?_
  intro x hx
  rw [mul_div_cancel₀ _ (hv x hx).ne']

/-- Full unnormalized transform with bounded fibre mass. With unit masses
the bound uses only the maximum number of indices of any residue. -/
theorem bounded_mass (S : Finset ι) (f : ι → ZMod d) (w : ι → ℂ) (v : ι → ℝ)
    (hv : ∀ x ∈ S, 0 < v x) {M : ℝ}
    (hM : ∀ t, (∑ x ∈ S with f x = t, v x) ≤ M) :
    (∑ j : ZMod d, ‖∑ x ∈ S, w x * ZMod.stdAddChar (j * f x)‖ ^ 2) ≤
      (d : ℝ) * M * ∑ x ∈ S, ‖w x‖ ^ 2 / v x := by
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
    _ ≤ ∑ t : ZMod d, M * ∑ x ∈ S with f x = t, ‖w x‖ ^ 2 / v x := by
      refine sum_le_sum fun t _ => ?_
      exact fibre_energy _ w v (fun x hx => hv x (mem_filter.mp hx).1) (hM t)
    _ = _ := by rw [← mul_sum, sum_fiberwise]

end GrossCrossings.Directional.GapParseval
