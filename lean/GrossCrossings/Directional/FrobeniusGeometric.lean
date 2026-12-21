import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A finite geometric sum at a residue frequency

The centered representative lies in (-q/2,q/2]. Jordan's sine inequality
bounds the chord below by four times its distance to the nearest integer
after division by q. The undivided estimate also covers frequency zero.
-/

open Finset
open scoped Real

namespace GrossCrossings.Directional.FrobeniusGeometric

variable {q : ℕ} [NeZero q]

/-- Chord estimate with the exact centered residue, including ties for even q. -/
theorem chord (u : ZMod q) :
    4 * (|(u.valMinAbs : ℝ)| / (q : ℝ)) ≤ ‖ZMod.stdAddChar u - 1‖ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hI := u.valMinAbs_mem_Ioc
  have hi : |u.valMinAbs| * 2 ≤ (q : ℤ) := by
    rw [← abs_of_pos (show (0 : ℤ) < 2 by decide), ← abs_mul]
    exact abs_le.mpr ⟨hI.1.le, hI.2⟩
  have hu : |(u.valMinAbs : ℝ)| * 2 ≤ (q : ℝ) := by exact_mod_cast hi
  let x : ℝ := π * u.valMinAbs / q
  have hx : |x| = π * |(u.valMinAbs : ℝ)| / q := by
    rw [show x = _ from rfl, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hq]
  have hhalf : |x| ≤ π / 2 := by
    rw [hx, div_le_div_iff₀ hq (by positivity : (0 : ℝ) < 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left hu Real.pi_pos.le
  have he : ZMod.stdAddChar u = Complex.exp (Complex.I * ↑(2 * x)) := by
    conv_lhs => rw [← ZMod.coe_valMinAbs u, ZMod.stdAddChar_coe]
    congr 1
    dsimp [x]
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ x (two_ne_zero' ℝ),
    Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
  calc
    _ = 2 * (2 / π * |x|) := by rw [hx]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hhalf) (by positivity)

/-- Multiplying through avoids assumptions on either the width or the frequency. -/
theorem arc_mul_le (N : ℕ) (u : ZMod q) :
    ‖∑ x : Fin N, ZMod.stdAddChar (u * (x.val : ZMod q))‖ *
      (2 * (|(u.valMinAbs : ℝ)| / (q : ℝ))) ≤ 1 := by
  let z := ZMod.stdAddChar u
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have hs : (∑ x : Fin N, ZMod.stdAddChar (u * (x.val : ZMod q))) =
      ∑ j ∈ range N, z ^ j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => z ^ j)]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  rw [hs]
  have hg : ‖∑ j ∈ range N, z ^ j‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    apply (norm_sub_le _ _).trans
    rw [norm_pow, hz, one_pow, norm_one]
    exact le_of_eq one_add_one_eq_two
  have bound := mul_le_mul_of_nonneg_left (chord u) (norm_nonneg (∑ j ∈ range N, z ^ j))
  change _ ≤ ‖∑ j ∈ range N, z ^ j‖ * ‖z - 1‖ at bound
  linarith only [bound, hg]

/-- The usual reciprocal-distance estimate for a nonzero residue. -/
theorem arc_le (N : ℕ) {u : ZMod q} (hu : u ≠ 0) :
    ‖∑ x : Fin N, ZMod.stdAddChar (u * (x.val : ZMod q))‖ ≤
      1 / (2 * (|(u.valMinAbs : ℝ)| / (q : ℝ))) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hne : (u.valMinAbs : ℝ) ≠ 0 := by exact_mod_cast mt u.valMinAbs_eq_zero.mp hu
  exact (le_div_iff₀ (by positivity)).mpr (arc_mul_le N u)

/-- This form applies on a shell whose scaled radius is at least R. -/
theorem arc_le_of_scaled (N : ℕ) (u : ZMod q) {R : ℝ} (hR : 0 < R)
    (hs : R ≤ (N : ℝ) * (|(u.valMinAbs : ℝ)| / (q : ℝ))) :
    ‖∑ x : Fin N, ZMod.stdAddChar (u * (x.val : ZMod q))‖ ≤ (N : ℝ) / (2 * R) := by
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * R)).mpr
  have h := mul_le_mul_of_nonneg_left hs
    (norm_nonneg (∑ x : Fin N, ZMod.stdAddChar (u * (x.val : ZMod q))))
  have hg := mul_le_mul_of_nonneg_right (arc_mul_le N u) (Nat.cast_nonneg (α := ℝ) N)
  linarith only [h, hg]

end GrossCrossings.Directional.FrobeniusGeometric
