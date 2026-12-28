import GrossCrossings.Directional.CrossDual

/-!
# Fourth moments over all additive frequencies

The index set retains multiplicity when two indices have the same image.
The two pairs in a collision are ordered, as are the entries in each pair.
-/

open Finset

namespace GrossCrossings.Directional.FourthOrthogonality

variable {d : ℕ} [NeZero d] {ι : Type*}

/-- Apply the second moment identity to the sum of the phases on an ordered pair. -/
theorem fourth (A : Finset ι) (f : ι → ZMod d) :
    (∑ j : ZMod d, ‖∑ x ∈ A, ZMod.stdAddChar (j * f x)‖ ^ 4) =
      (d : ℝ) * (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun p =>
        f p.1.1 + f p.1.2 = f p.2.1 + f p.2.2).card := by
  let F (p : ι × ι) := f p.1 + f p.2
  calc
    _ = ∑ j : ZMod d, ‖∑ p ∈ A ×ˢ A, ZMod.stdAddChar (j * F p)‖ ^ 2 := by
      refine sum_congr rfl fun j _ => ?_
      have h : (∑ p ∈ A ×ˢ A, ZMod.stdAddChar (j * F p)) =
          (∑ x ∈ A, ZMod.stdAddChar (j * f x)) ^ 2 := by
        rw [Finset.sum_product, sq, Finset.sum_mul]
        simp only [F, mul_add, AddChar.map_add_eq_mul, Finset.mul_sum]
      rw [h, norm_pow, ← pow_mul]
    _ = _ := by
      rw [CrossDual.packet_collisions]
      simp only [F, ← Finset.sum_boole, Finset.sum_product]

/-- The quadratic phase at any multiplier, including zero and zero divisors. -/
theorem square_fourth (A : Finset ι) (u : ι → ZMod d) (m : ZMod d) :
    (∑ j : ZMod d, ‖∑ x ∈ A, ZMod.stdAddChar (j * m * u x ^ 2)‖ ^ 4) =
      (d : ℝ) * (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun p =>
        m * (u p.1.1 ^ 2 + u p.1.2 ^ 2 - u p.2.1 ^ 2 - u p.2.2 ^ 2) = 0).card := by
  simpa only [mul_assoc, mul_sub, mul_add, sub_sub, sub_eq_zero] using
    fourth A (fun x => m * u x ^ 2)

end GrossCrossings.Directional.FourthOrthogonality
