import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases

namespace GrossCrossings.FiniteConic

open Polynomial

/-- A nondegenerate diagonal binary form over a prime field represents one. -/
theorem exists_nonzero (q : ℕ) [hq : Fact q.Prime] (a b : ZMod q)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y : ZMod q, a*x^2 + b*y^2 = 1 ∧ (x ≠ 0 ∨ y ≠ 0) := by
  rcases hq.out.eq_two_or_odd with rfl | hodd
  · have h : a = 1 := by fin_cases a <;> first | rfl | exact (ha rfl).elim
    exact ⟨1, 0, by simp [h], Or.inl one_ne_zero⟩
  let f : (ZMod q)[X] := C a * X^2
  let g : (ZMod q)[X] := C b * X^2 - 1
  have hf : f.degree = 2 := degree_C_mul_X_pow 2 ha
  have hg : g.degree = 2 := by
    change (C b * X^2 - 1).degree = 2
    calc
      _ = (C b * X^2).degree := degree_sub_eq_left_of_degree_lt
        (by rw [degree_C_mul_X_pow 2 hb, degree_one]; decide)
      _ = _ := degree_C_mul_X_pow 2 hb
  obtain ⟨x,y,hxy⟩ := FiniteField.exists_root_sum_quadratic hf hg (by rw [ZMod.card,hodd])
  have he : a*x^2 + b*y^2 = 1 := by
    apply sub_eq_zero.mp
    simpa [f, g, add_sub_assoc] using hxy
  refine ⟨x,y,he, ?_⟩
  by_cases hx : x = 0
  · right; intro hy; simp [hx,hy] at he
  · exact Or.inl hx

/-- In odd characteristic at least one partial derivative at the solution
is a unit, so this point supplies a nonsingular seed for Hensel lifting. -/
theorem exists_smooth (q : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) (a b : ZMod q)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y : ZMod q, a*x^2 + b*y^2 = 1 ∧ (2*a*x ≠ 0 ∨ 2*b*y ≠ 0) := by
  obtain ⟨x,y,he,hxy⟩ := exists_nonzero q a b ha hb
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    exact hq2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hq.out.ne_one)
  exact ⟨x,y,he,hxy.imp (mul_ne_zero (mul_ne_zero htwo ha)) (mul_ne_zero (mul_ne_zero htwo hb))⟩

end GrossCrossings.FiniteConic
