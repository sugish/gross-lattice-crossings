import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The divisibility and exponent steps in the signed-gap comparison

The two linear congruences, uniqueness in u, the determinant-free
divisor, the cost of content, and the exponent inequalities are proved
here. The moment bounds and the short Salié hypothesis are external.
-/

namespace GrossCrossings.Directional.CrossSignedNorm

variable {a b u v x y D d : ℤ}

/-- The two congruences hold without assuming either diagonal is a unit.
This is the rank-one step in (C9). -/
theorem linear_congruences (hs : Squarefree D) (hd : d ∣ D)
    (hD : D = a*b - u^2) (hm : d ∣ b*x^2 - 2*u*x*y + a*y^2) :
    d ∣ a*y - u*x ∧ d ∣ b*x - u*y := by
  have hsq : Squarefree d := Squarefree.squarefree_of_dvd hd hs
  constructor
  · apply (hsq.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    rw [show (a*y-u*x)^2 = a*(b*x^2-2*u*x*y+a*y^2) - D*x^2 by rw [hD]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hm _) (dvd_mul_of_dvd_left hd _)
  · apply (hsq.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    rw [show (b*x-u*y)^2 = b*(b*x^2-2*u*x*y+a*y^2) - D*y^2 by rw [hD]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hm _) (dvd_mul_of_dvd_left hd _)

/-- The possible divisors for fixed a,b,x,y do not depend on u. -/
theorem fixed_divisor (hu : d ∣ a*y-u*x) (hv : d ∣ b*x-u*y) :
    d ∣ a*y^2-b*x^2 := by
  rw [show a*y^2-b*x^2 = (a*y-u*x)*y - (b*x-u*y)*x by ring]
  exact dvd_sub (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hv _)

/-- For a primitive vector the linear tests specify at most one class. -/
theorem one_residue (h : IsCoprime x y)
    (hu : d ∣ a*y-u*x) (hv : d ∣ b*x-u*y)
    (hu' : d ∣ a*y-v*x) (hv' : d ∣ b*x-v*y) :
    u ≡ v [ZMOD d] := by
  obtain ⟨i, j, hij⟩ := h
  rw [Int.modEq_iff_dvd]
  rw [show v-u = i*((a*y-u*x)-(a*y-v*x)) + j*((b*x-u*y)-(b*x-v*y)) by
    linarith only [congrArg (fun z => (v-u)*z) hij]]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_sub hu hu') _)
    (dvd_mul_of_dvd_right (dvd_sub hv hv') _)

/-- A content l costs just l inside a gcd with a squarefree determinant. -/
theorem remove_square {l n : ℤ} (hs : Squarefree D) (hd : d ∣ D)
    (hm : d ∣ l^2*n) : d ∣ l*n := by
  have hsq : Squarefree d := Squarefree.squarefree_of_dvd hd hs
  apply (hsq.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
  rw [show (l*n)^2 = (l^2*n)*n by ring]
  exact dvd_mul_of_dvd_left hm _

/-- The transition range for (C9), (C11), (C12), and (C14).
No cancellation hypothesis is asserted by this arithmetic statement. -/
def admissible (β σ : ℝ) : Prop :=
  0 < σ ∧ σ < min β (min (1-β) (min (2-3*β) (3-5*β))) / 100

theorem exponent_exists {α : ℝ} (ha : 0 < α) (hb : α < 1/5) :
    ∃ σ, admissible (3*α) σ := by
  let m := min (3*α) (min (1-3*α) (min (2-3*(3*α)) (3-5*(3*α))))
  have h : 0 < m := by
    unfold m
    simp only [lt_min_iff]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨m/200, ?_⟩
  change 0 < m/200 ∧ m/200 < m/100
  constructor <;> linarith only [h]

theorem negative_exponents {β σ γ : ℝ} (ha : admissible β σ) (hg : 0 < γ) :
    1 + 2*σ + β < 2 ∧
    3*β/4 + σ/2 < 1/2 ∧
    -1/2 + 3*β/4 + 3*σ/2 < 0 ∧
    6*σ - 3/2 + 5*β/2 < 0 ∧
    -γ < 0 ∧ -1 + β < 0 ∧
    3*σ - 3 + 7*β/2 < 0 ∧
    4*σ - 5/2 + 3*β < 0 := by
  rw [admissible, lt_div_iff₀ (by norm_num : (0 : ℝ) < 100),
    lt_min_iff, lt_min_iff, lt_min_iff] at ha
  obtain ⟨h, h₁, h₂, h₃, h₄⟩ := ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem common_factor_saving {a : ℝ} (ha : 10/21 < a) :
    -1 + 3*(4/7) - 3*a/2 < 0 := by linarith

end GrossCrossings.Directional.CrossSignedNorm
