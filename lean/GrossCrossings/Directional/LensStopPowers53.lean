import GrossCrossings.Directional.LensStop53

/-! # All positive reduced powers at the stopping point

The two coefficient sums vanish separately, before multiplying the second
sum by the scalar choose(K,a). This supplies every allowed coefficient,
not just the first power and the extremal coefficient of the p-th power.
As in Rows, the coefficient of index i is (-1)^i times the stored integer.
-/

namespace GrossCrossings.Directional.LensStop53

open Finset LensRelative52 LensContradiction47 LensCartan47 LensLucas47

/-- The left and right coefficient sums in every surviving row of every
positive power. With odd p the stride p-1 is even, so only the second
sum acquires alternating signs after removing the common row sign. -/
def Powers (p Q K : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ a i : ℕ, 1 ≤ a → i+(p-1)*a ≤ width Q K →
    (∑ j ∈ range (a+1), red p f (i+(p-1)*j) *
      ((Q-1-(i+(p-1)*j)).choose j : ZMod p) *
      ((Q-1-width Q K+i+(p-1)*j).choose (a-j) : ZMod p)) = 0 ∧
    (∑ j ∈ range ((p-1)*a+1), (-1 : ZMod p)^j * red p f (i+j) *
      (((p-1)*a).choose j : ZMod p)) = 0

variable {p Q K P s : ℕ} {f g : ℕ → ℤ}

/-- An integral correction invisible modulo p preserves the entire system. -/
theorem Powers.congr (hf : Powers p Q K f) (he : red p g = red p f) : Powers p Q K g := by
  unfold Powers
  rw [he]
  exact hf

/-- Specialization to the two tests used in the obstruction. -/
theorem Powers.rows (hf : Powers p Q K f) : Rows p Q K f := by
  constructor
  · intro i hi
    obtain ⟨hl,hr⟩ := hf 1 i (by decide) (by simpa only [Nat.mul_one] using hi)
    rw [sum_range_succ, sum_range_one] at hl
    simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero, Nat.sub_self,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, mul_one] at hl
    rw [show Q-1-(i+(p-1)) = Q-1-(p-1)-i by omega] at hl
    rw [Nat.mul_one] at hr
    unfold P1Raw w
    rw [hl, hr, mul_zero]
  · intro hi
    by_cases hp : 1 ≤ p
    · obtain ⟨hl,hr⟩ := hf p 0 hp (by simpa only [Nat.zero_add, Nat.mul_comm (p-1) p] using hi)
      simp only [Nat.zero_add, Nat.add_zero] at hl
      simp only [Nat.zero_add, Nat.mul_comm (p-1) p] at hr
      unfold PpRaw w
      rw [hl, hr, mul_zero]
    · have hz : p = 0 := by omega
      subst p
      simp [PpRaw, w]

private theorem scaled (p C P s i : ℕ) : red p (signed C P s) i =
    (-1 : ZMod p)^i * (C : ZMod p) * (row P s i : ZMod p) := by
  simp [red, signed]

/-- Converting the unsigned vanishing sums to signed integral lists. -/
theorem powers (hp : p.Prime) (h3 : 3 ≤ p) (hQ : 2*P ≤ Q)
    (hv : Vanish p Q P s) (C : ℕ) :
    Powers p Q (2*(Q-P)+s+1) (signed C P s) := by
  have hw : width Q (2*(Q-P)+s+1) = 2*P-2-s := by unfold width; omega
  have he : (-1 : ZMod p)^(p-1) = 1 := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    rw [show p-1 = 2*k by omega, pow_mul]
    simp
  unfold Powers
  rw [hw]
  intro a i ha hi
  have hw' : p-1 ≤ (p-1)*a := Nat.le_mul_of_pos_right _ ha
  obtain ⟨hl,hr⟩ := hv a i ha hi
  constructor
  · trans ((-1 : ZMod p)^i * (C : ZMod p)) * left p Q P s a i
    · rw [left, Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have hy : Q-P+s+1+i+(p-1)*j-P = Q-1-(2*P-2-s)+i+(p-1)*j := by omega
      rw [scaled, pow_add, pow_mul, he, one_pow, mul_one, hy]
      simp only [mul_assoc]
    · rw [hl, mul_zero]
  · trans ((-1 : ZMod p)^i * (C : ZMod p)) * right p P s a i
    · rw [right, Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have hs : (-1 : ZMod p)^j * (-1 : ZMod p)^(i+j) = (-1 : ZMod p)^i := by
        rw [Nat.add_comm i j, pow_add, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
          one_pow, one_mul]
      simp only [scaled, ← mul_assoc, hs]
    · rw [hr, mul_zero]

#print axioms Powers.congr
#print axioms Powers.rows
#print axioms powers

end GrossCrossings.Directional.LensStop53
