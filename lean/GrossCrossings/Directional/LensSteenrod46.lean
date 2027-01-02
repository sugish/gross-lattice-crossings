import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # An inconsistent system over the field with five elements

The variables are coefficients of homogeneous degree-220 polynomials
over the quotient by x^125 and y^125. These are only the algebraic tests.
Deriving them from the existence of an axial map is a separate step.
-/

namespace GrossCrossings.Directional.LensSteenrod46

open Finset

/-- Contribution from input x-exponent i-k to output x-exponent i.
For the reduced power, k/4 choices on the first factor and j-k/4 choices
on the second shift x-exponents by k and y-exponents by 4j-k. -/
def coeff (j i k : ℕ) : ZMod 5 :=
  (if k % 4 = 0 then
    (((i-k).choose (k/4) * (220-(i-k)).choose (j-k/4) : ℕ) : ZMod 5) else 0)
  - (((221).choose j * (4*j).choose k : ℕ) : ZMod 5)

/-- The coefficient of x^i in the degree-(220+4j) difference between
the reduced power and multiplication by choose(221,j)(x+y)^(4j). -/
def row (j i : ℕ) (a : ℕ → ZMod 5) : ZMod 5 :=
  ∑ k ∈ range (4*j+1), coeff j i k * a (i-k)

/-- Coefficients after dividing the mixed binomial terms by 5 over the integers. -/
def rhs (i : ℕ) : ZMod 5 := ((Nat.choose 221 i / 5 : ℕ) : ZMod 5)

private def red (n : ℕ) : ZMod 5 := ((n%5 : ℕ) : ZMod 5)

private lemma red_eq (n : ℕ) : red n = (n : ZMod 5) :=
  ZMod.natCast_mod n 5

private lemma reduced (j i k : ℕ) : coeff j i k =
    red ((if k % 4 = 0 then (i-k).choose (k/4) * (220-(i-k)).choose (j-k/4) else 0)
          + 4 * ((221).choose j * (4*j).choose k)) := by
  rw [red_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, show (4 : ZMod 5) = -1 by decide]
  unfold coeff
  split <;> simp [sub_eq_add_neg]

private lemma r102 : rhs 102 = 0 := by
  rw [rhs, ← red_eq]
  norm_num [red, Nat.choose_eq_descFactorial_div_factorial]

private lemma r106 : rhs 106 = 1 := by
  rw [rhs, ← red_eq]
  norm_num [red, Nat.choose_eq_descFactorial_div_factorial]

private lemma c105 (a : ℕ → ZMod 5) :
    row 1 105 a = a 102 - a 103 + a 104 - a 105 := by
  unfold row
  simp only [sum_range_succ, sum_range_zero, reduced]
  norm_num [red, Nat.choose_eq_descFactorial_div_factorial]
  rw [show (4 : ZMod 5) = -1 by decide]
  ring

private lemma c106 (a : ℕ → ZMod 5) :
    row 1 106 a = a 102 + a 103 - a 104 + a 105 - 2 * a 106 := by
  unfold row
  simp only [sum_range_succ, sum_range_zero, reduced]
  norm_num [red, Nat.choose_eq_descFactorial_div_factorial]
  rw [show (4 : ZMod 5) = -1 by decide, show (3 : ZMod 5) = -2 by decide]
  ring

private lemma c109 (a : ℕ → ZMod 5) :
    row 1 109 a = -a 105 + a 106 - a 107 + a 108 := by
  unfold row
  simp only [sum_range_succ, sum_range_zero, reduced]
  norm_num [red, Nat.choose_eq_descFactorial_div_factorial]
  rw [show (4 : ZMod 5) = -1 by decide]
  ring

private lemma c110 (a : ℕ → ZMod 5) :
    row 1 110 a = a 107 - a 108 + a 109 - a 110 := by
  unfold row
  simp only [sum_range_succ, sum_range_zero, reduced]
  norm_num [red, Nat.choose_eq_descFactorial_div_factorial]
  rw [show (4 : ZMod 5) = -1 by decide]
  ring

private lemma c113 (a : ℕ → ZMod 5) :
    row 1 113 a = -2 * a 109 + a 110 - a 111 + a 112 + a 113 := by
  unfold row
  simp only [sum_range_succ, sum_range_zero, reduced]
  norm_num [red, Nat.choose_eq_descFactorial_div_factorial]
  rw [show (4 : ZMod 5) = -1 by decide, show (3 : ZMod 5) = -2 by decide]
  ring

private lemma c114 (a : ℕ → ZMod 5) :
    row 1 114 a = -a 110 + a 111 - a 112 + a 113 := by
  unfold row
  simp only [sum_range_succ, sum_range_zero, reduced]
  norm_num [red, Nat.choose_eq_descFactorial_div_factorial]
  rw [show (4 : ZMod 5) = -1 by decide]
  ring

private lemma c115 (a : ℕ → ZMod 5) :
    row 1 115 a = a 112 - a 113 + a 114 - a 115 := by
  unfold row
  simp only [sum_range_succ, sum_range_zero, reduced]
  norm_num [red, Nat.choose_eq_descFactorial_div_factorial]
  rw [show (4 : ZMod 5) = -1 by decide]
  ring

private lemma c116 (a : ℕ → ZMod 5) :
    row 1 116 a = a 112 + a 113 - a 114 + a 115 - 2 * a 116 := by
  unfold row
  simp only [sum_range_succ, sum_range_zero, reduced]
  norm_num [red, Nat.choose_eq_descFactorial_div_factorial]
  rw [show (4 : ZMod 5) = -1 by decide, show (3 : ZMod 5) = -2 by decide]
  ring

set_option maxHeartbeats 800000 in
private lemma c121 (a : ℕ → ZMod 5) :
    row 5 121 a = a 101 - a 106 + a 111 - a 116 := by
  unfold row
  simp only [sum_range_succ, sum_range_zero, reduced]
  norm_num [red, Nat.choose_eq_descFactorial_div_factorial]
  rw [show (4 : ZMod 5) = -1 by decide]
  ring

/-- The degree-221 mixed binomial condition after division by five. -/
def Mixed (a b : ℕ → ZMod 5) : Prop :=
  ∀ i : ℕ, 97 ≤ i → i ≤ 124 → a (i-1) + b i = rhs i

/-- All coefficients surviving truncation in degree 220+4j. -/
def Test (j : ℕ) (a : ℕ → ZMod 5) : Prop :=
  ∀ i : ℕ, 96 + 4*j ≤ i → i ≤ 124 → row j i a = 0

private lemma two_cancel {x y : ZMod 5} (h : 2 * x = 2 * y) : x = y :=
  by
    have h' := congrArg (fun z : ZMod 5 => 3*z) h
    simpa only [← mul_assoc, show (3 : ZMod 5) * 2 = 1 by decide, one_mul] using h'

theorem a_equal {a : ℕ → ZMod 5} (h : Test 1 a) (h5 : Test 5 a) :
    a 101 = a 105 := by
  have h09 := h 109 (by decide) (by decide)
  have h10 := h 110 (by decide) (by decide)
  have h13 := h 113 (by decide) (by decide)
  have h14 := h 114 (by decide) (by decide)
  have h15 := h 115 (by decide) (by decide)
  have h16 := h 116 (by decide) (by decide)
  have h21 := h5 121 (by decide) (by decide)
  rw [c109] at h09
  rw [c110] at h10
  rw [c113] at h13
  rw [c114] at h14
  rw [c115] at h15
  rw [c116] at h16
  rw [c121] at h21
  have k : a 113 = a 109 := by
    apply two_cancel
    linear_combination h13 + h14
  have l : a 112 = a 116 := by
    apply two_cancel
    linear_combination h15 + h16
  linear_combination h09 + h10 + h21 - h14 + k - l

theorem b_equal {b : ℕ → ZMod 5} (h : Test 1 b) : b 102 = b 106 := by
  have h05 := h 105 (by decide) (by decide)
  have h06 := h 106 (by decide) (by decide)
  rw [c105] at h05
  rw [c106] at h06
  apply two_cancel
  linear_combination h05 + h06

/-- Only seven rows for the first polynomial and two for the second are used.
The two mixed equations at exponents 102 and 106 force zero to equal one. -/
theorem impossible {a b : ℕ → ZMod 5} (he : Mixed a b) (ha : Test 1 a)
    (hb : Test 1 b) (ha5 : Test 5 a) : False := by
  have h0 := he 102 (by decide) (by decide)
  have h1 := he 106 (by decide) (by decide)
  change a 101 + b 102 = _ at h0
  rw [a_equal ha ha5, b_equal hb, r102] at h0
  change a 105 + b 106 = _ at h1
  rw [r106] at h1
  exact (show (0 : ZMod 5) ≠ 1 by decide) (h0.symm.trans h1)

#print axioms impossible

end GrossCrossings.Directional.LensSteenrod46
