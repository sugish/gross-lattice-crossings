import GrossCrossings.Directional.DiagonalSlice

/-!
# Collision bound at all denominators, including proper divisors
-/

namespace GrossCrossings.Directional.Diagonal
open Finset

private theorem product_bound {d r q X Y U : ℕ} (hd : 0 < d) (hU : 0 < U)
    (he : r*q = d)
    (hx : X*r ≤ U^2 + 3*U*r) (hy : Y*q ≤ U^2 + 3*U*q) :
    X*Y*d ≤ U^4 + 15*U^3*d := by
  have hr : r ≤ d := Nat.le_of_dvd hd ⟨q,he.symm⟩
  have hq : q ≤ d := Nat.le_of_dvd hd ⟨r,he.symm.trans (Nat.mul_comm ..)⟩
  calc
    _ = (X*r)*(Y*q) := by rw [← he]; ring
    _ ≤ (U^2 + 3*U*r)*(U^2 + 3*U*q) := Nat.mul_le_mul hx hy
    _ ≤ _ := by
      have h := Nat.mul_le_mul_left (U^2*d) hU
      have h' : U^2*(r*q) = U^2*d := by rw [he]
      linarith only [h,h',Nat.mul_le_mul_left (U^3) hr,Nat.mul_le_mul_left (U^3) hq]

theorem divisor_collision {D d U : ℕ} {V W : Finset Vec} {A : Vec}
    {f g : ℤ} {e : Vec} (hd : d ∈ D.divisors) (hb : InBox W A U) (hU : 0 < U)
    (hu : IsCoprime (D:ℤ) (linear f g e))
    (hW : ∀ v ∈ V, ∀ w ∈ V, v-w ∈ W ∧ v+w ∈ W) :
    (collisions V (linear f g) d).card * d ≤ d.divisors.card * (U^4 + 15*U^3*d) := by
  have hd' := Nat.pos_of_mem_divisors hd
  apply (Nat.mul_le_mul_right d (collision_bound hd' V W (linear f g) hW)).trans
  rw [sum_mul]
  have hrd (r : ℕ) (hr : r ∣ d) : r ∈ D.divisors :=
    Nat.mem_divisors.mpr ⟨hr.trans (Nat.mem_divisors.mp hd).1,(Nat.mem_divisors.mp hd).2⟩
  calc
    _ ≤ ∑ _r ∈ d.divisors, (U^4 + 15*U^3*d) := by
      apply sum_le_sum
      intro r hr
      have hr' := (Nat.mem_divisors.mp hr).1
      exact product_bound hd' hU (Nat.mul_div_cancel' hr')
        (kernel_scaled hb hU hu (hrd _ hr')) (kernel_scaled hb hU hu (hrd _ (Nat.div_dvd_of_dvd hr')))
    _ = _ := by rw [sum_const,smul_eq_mul]

end GrossCrossings.Directional.Diagonal
