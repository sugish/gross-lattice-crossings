import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The multiplicity parity in the twice-differenced quadratic character.
No estimate for a complete exponential sum is assumed or asserted. -/
namespace GrossCrossings.Directional.GapParity

variable {p : ℕ} [Fact p.Prime]

private theorem constant_orbit {K : Type*} (f : ZMod p → K)
    (a : ZMod p) (ha : a ≠ 0) (hf : ∀ x, f (x + a) = f x) (x : ZMod p) :
    f x = f 0 := by
  have h (n : ℕ) : f (n • a) = f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, hf, ih]
  have hx := h (x / a).val
  rwa [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ ha] at hx

/-- A nonconstant parity function cannot have a vanishing mixed second difference. -/
theorem difference (hp : Odd p) (f : ZMod p → ZMod 2)
    (h : ∃ x, f x ≠ f 0) (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x, (f (x+a+b) - f (x+a)) - (f (x+b) - f x) ≠ 0 := by
  by_contra! hn
  let g (x : ZMod p) := f (x+b) - f x
  have hg (x : ZMod p) : g x = g 0 :=
    constant_orbit g a ha (fun t => sub_eq_zero.mp (hn t)) x
  have hsum : (∑ x, g x) = 0 := by
    simp only [g, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight b) f)
  have hp' : (p : ZMod 2) = 1 := by
    obtain ⟨k, rfl⟩ := hp
    push_cast
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
  have hg0 : g 0 = 0 := by
    rw [Finset.sum_congr rfl (fun i _ => hg i), Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, hp', one_mul] at hsum
    exact hsum
  obtain ⟨x,hx⟩ := h
  exact hx (constant_orbit f b hb (fun t => sub_eq_zero.mp ((hg t).trans hg0)) x)

/-- At the translates of a nonzero simple root in any extension field,
the parity pattern of the four translates of a quadratic is nonzero. -/
theorem quadratic {K : Type*} [Field K] [DecidableEq K] (hp : Odd p)
    (ι : ZMod p →+* K) (z : K) (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    let f := fun x : ZMod p => if (z + ι x)^2 = z^2 then (1 : ZMod 2) else 0
    ∃ x, (f (x+a+b) - f (x+a)) - (f (x+b) - f x) ≠ 0 := by
  classical
  intro f
  apply difference hp f _ a b ha hb
  by_cases h : (z + 1)^2 = z^2
  · have h' : (z - 1)^2 ≠ z^2 := by
      intro he
      have hz : (2 : K) = 0 := by linear_combination h + he
      have hp0 : (p : K) = 0 := by
        simpa only [map_natCast, map_zero] using congrArg ι (ZMod.natCast_self p)
      obtain ⟨k, hk⟩ := hp
      rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_two, hz,
        zero_mul, zero_add, Nat.cast_one] at hp0
      exact one_ne_zero hp0
    exact ⟨-1, by simp [f, ← sub_eq_add_neg, h']⟩
  exact ⟨1, by simp [f,h]⟩

end GrossCrossings.Directional.GapParity
