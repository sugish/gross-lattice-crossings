import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Group.Subgroup.Defs

namespace GrossCrossings.Directional.LensPrimary37

/-- The prime-power map is additive on finite sums of elements killed by
`p`, even if the ambient ring has characteristic zero. -/
theorem sum_pow {p : ℕ} {R : Type*} [CommRing R] {ι : Type*}
    (hp : p.Prime) (b : ℕ) (s : Finset ι) (x : ι → R)
    (hx : ∀ i ∈ s, (p : R) * x i = 0) :
    (∑ i ∈ s, x i) ^ (p ^ b) = ∑ i ∈ s, x i ^ (p ^ b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_pos hp.pos b).ne']
  | @insert i s hi ih =>
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (x i) (∑ j ∈ s, x j) b
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hr, hx i (Finset.mem_insert_self _ _),
      zero_mul, zero_mul, add_zero, ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))]

/-- Only the reduction of the displayed classes and the additive kernel
condition are needed to place the error in the subgroup. -/
theorem raised_sum {p b : ℕ} {A : Type*} [AddCommGroup A] {R : Type*} [CommRing R]
    {ι : Type*} (hp : p.Prime) (f : A →+ R) (F : AddSubgroup A)
    (ker : ∀ v, f v = 0 → v ∈ F) (s : Finset ι) (X : ι → A) (Z : A) (x : ι → R)
    (hx : ∀ i ∈ s, (p : R) * x i = 0) (hX : ∀ i ∈ s, f (X i) = x i ^ (p ^ b))
    (hZ : f Z = (∑ i ∈ s, x i) ^ (p ^ b)) :
    Z - ∑ i ∈ s, X i ∈ F := by
  apply ker
  rw [map_sub, map_sum, hZ, sum_pow hp b s x hx, Finset.sum_congr rfl hX, sub_self]

theorem raised {p b : ℕ} {A : Type} [AddCommGroup A] {R : Type} [CommRing R]
    (hp : p.Prime) (f : A →+ R) (F : AddSubgroup A) (ker : ∀ v, f v = 0 → v ∈ F)
    (X Y Z : A) (x y : R) (hx : (p : R) * x = 0) (hy : (p : R) * y = 0)
    (hX : f X = x ^ (p ^ b)) (hY : f Y = y ^ (p ^ b)) (hZ : f Z = (x + y) ^ (p ^ b)) :
    Z - X - Y ∈ F := by
  rw [sub_sub]
  simpa using raised_sum (b := b) hp f F ker {true, false}
    (fun i => if i then X else Y) Z (fun i => if i then x else y)
    (by intro i _; cases i <;> simp [hx, hy])
    (by intro i _; cases i <;> simp [hX, hY]) (by simpa using hZ)

#print axioms raised_sum
#print axioms raised

end GrossCrossings.Directional.LensPrimary37
