import GrossCrossings.Directional.LensStop53

/-!
# Recovering the signed first and sparse Cartan equations

The coefficient of a monomial in the test polynomial has no alternating
sign. Passing to the integer lists used in the obstruction introduces a
sign. It cancels with the sign on the right of each Cartan equation. On
the left the shift is even, so every contributing coefficient has the
same sign. We only use the second exponent formula for rows in range.
-/

namespace GrossCrossings.Directional.LensStop53

open Finset LensRelative52 LensContradiction47 LensCartan47 LensLucas47

variable {p Q P s : ℕ}

private theorem reduce_signed (p C P s i : ℕ) :
    red p (signed C P s) i =
      (-1 : ZMod p)^i * (C : ZMod p) * (row P s i : ZMod p) := by
  simp [red, signed]

private theorem scale_right (p C P s i m : ℕ) :
    (∑ j ∈ range (m+1), (-1 : ZMod p)^j * red p (signed C P s) (i+j) *
      (m.choose j : ZMod p)) =
    ((-1 : ZMod p)^i * (C : ZMod p)) *
      ∑ j ∈ range (m+1), (row P s (i+j) : ZMod p) * (m.choose j : ZMod p) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsign : (-1 : ZMod p)^j * (-1 : ZMod p)^(i+j) = (-1 : ZMod p)^i := by
    rw [Nat.add_comm i j, pow_add, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_mul]
  simp only [reduce_signed, ← mul_assoc, hsign]

private theorem scale_first (hQ : 2*P ≤ Q) (h3 : 3 ≤ p)
    (he : (-1 : ZMod p)^(p-1) = 1) (C i : ℕ) (hi : i+(p-1) ≤ 2*P-2-s) :
    red p (signed C P s) i * ((Q-1-(2*P-2-s)+i : ℕ) : ZMod p) +
      red p (signed C P s) (i+(p-1)) * ((Q-1-(p-1)-i : ℕ) : ZMod p) =
    ((-1 : ZMod p)^i * (C : ZMod p)) * left p Q P s 1 i := by
  have hy : Q-P+s+1+i-P = Q-1-(2*P-2-s)+i := by omega
  have hx : Q-1-(i+(p-1)) = Q-1-(p-1)-i := by omega
  unfold left
  rw [sum_range_succ, sum_range_one]
  simp only [reduce_signed, Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
    Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, mul_one, hy, hx]
  rw [pow_add, he, mul_one, mul_add]
  simp only [mul_assoc]

private theorem scale_sparse (hQ : 2*P ≤ Q) (h3 : 3 ≤ p)
    (he : (-1 : ZMod p)^(p-1) = 1) (C : ℕ) (hi : p*(p-1) ≤ 2*P-2-s) :
    (∑ j ∈ range (p+1), red p (signed C P s) ((p-1)*j) *
      ((Q-1-(p-1)*j).choose j : ZMod p) *
      ((Q-1-(2*P-2-s)+(p-1)*j).choose (p-j) : ZMod p)) =
    (C : ZMod p) * left p Q P s p 0 := by
  have hpos : 0 < p*(p-1) := Nat.mul_pos (by omega) (by omega)
  rw [left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hy : Q-P+s+1+(p-1)*j-P = Q-1-(2*P-2-s)+(p-1)*j := by omega
  simp only [reduce_signed, Nat.zero_add, Nat.add_zero, hy, pow_mul, he, one_pow,
    one_mul, mul_assoc]

/-- Vanishing of the unsigned coefficient sums implies both Cartan rows
for every integral scaling constant in the stopping-point construction. -/
theorem rows (hp : p.Prime) (h3 : 3 ≤ p) (hQ : 2*P ≤ Q)
    (hv : Vanish p Q P s) (C : ℕ) :
    Rows p Q (2*(Q-P)+s+1) (signed C P s) := by
  have hw : width Q (2*(Q-P)+s+1) = 2*P-2-s := by unfold width; omega
  have he : (-1 : ZMod p)^(p-1) = 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    rw [show p-1 = 2*k by omega, pow_mul]
    simp
  unfold Rows
  rw [hw]
  constructor
  · intro i hi
    obtain ⟨hl,hr⟩ := hv 1 i (by decide) (by simpa only [Nat.mul_one] using hi)
    simp only [right, Nat.mul_one] at hr
    unfold P1Raw w
    rw [scale_first hQ h3 he C i hi, hl, scale_right, hr, mul_zero, mul_zero]
  · intro hi
    obtain ⟨hl,hr⟩ := hv p 0 hp.pos
      (by simpa only [Nat.zero_add, Nat.mul_comm (p-1) p] using hi)
    simp only [right, Nat.zero_add, Nat.mul_comm (p-1) p] at hr
    have h := scale_right p C P s 0 (p*(p-1))
    simp only [Nat.zero_add, pow_zero, one_mul, hr, mul_zero] at h
    unfold PpRaw w
    rw [scale_sparse hQ h3 he C hi, hl, h, mul_zero, mul_zero]

#print axioms rows

end GrossCrossings.Directional.LensStop53
