import GrossCrossings.Directional.LensAdvanceSelected54

/-!
# Reflection of the first binomial coefficient at a square

Lucas reduces a lower index below p to the units digit. Pascal's rule
then reflects a coefficient across the end of that digit without division.
-/
namespace GrossCrossings.Directional.LensSquare55

private theorem units {p j : ℕ} (hp : p.Prime) (hj : j < p) (n : ℕ) :
    (n.choose j : ZMod p) = ((n%p).choose j : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := j)
  rw [Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, Nat.choose_zero_right, mul_one] at h
  rw [ZMod.natCast_eq_natCast_iff]
  exact h

private theorem reflect_choose {p : ℕ} (hp : p.Prime) (r : ℕ) (hr : r < p)
    (j : ℕ) (hj : j < p) :
    ((p-1-r+j).choose j : ZMod p) = (-1 : ZMod p)^j * (r.choose j : ZMod p) := by
  induction r generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.sub_zero, show p-1+j.succ = p+j by omega, units hp hj, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : j < p), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self j),
        Nat.choose_eq_zero_of_lt (Nat.succ_pos j), Nat.cast_zero, mul_zero]
  | succ r ih =>
    cases j with
    | zero => simp
    | succ j =>
      have h := ih (by omega) _ hj
      rw [Nat.add_succ, Nat.choose_succ_succ', Nat.cast_add, ih (by omega) j (by omega),
        add_comm] at h
      rw [show p-1-r.succ+j.succ = p-1-r+j by omega, Nat.choose_succ_succ', Nat.cast_add,
        eq_sub_iff_add_eq.mpr h, pow_succ]
      ring

/-- The first Cartan binomial depends on the units digit of i.
The input inequality guarantees that the top argument does not truncate. -/
theorem first {p : ℕ} (hp : p.Prime) (i j : ℕ) (hj : j < p)
    (hi : i+(p-1)*j ≤ p^2-1) :
    ((p^2-1-(i+(p-1)*j)).choose j : ZMod p) =
      (-1 : ZMod p)^j * ((i%p).choose j : ZMod p) := by
  have hr := Nat.mod_lt i hp.pos
  have h : p^2-1-(i+(p-1)*j) ≡ p-1-i%p+j [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sub hi,
      Nat.cast_sub (show 1 ≤ p^2 from pow_pos hp.pos 2), Nat.cast_add, Nat.cast_add,
      Nat.cast_sub (show i%p ≤ p-1 by omega), Nat.cast_mul,
      Nat.cast_sub (show 1 ≤ p from hp.pos), Nat.cast_pow, Nat.cast_one,
      ZMod.natCast_self, ZMod.natCast_mod]
    ring
  rw [← reflect_choose hp (i%p) hr j hj, units hp hj, units hp hj (p-1-i%p+j)]
  rw [show (p^2-1-(i+(p-1)*j))%p = (p-1-i%p+j)%p from h]

#print axioms first

end GrossCrossings.Directional.LensSquare55
