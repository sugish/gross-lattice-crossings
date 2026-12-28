import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real parts of interactions in finitely many cells

An elementary two-coordinate argument replaces a subdivision into
angular sectors. The coefficients may include the center phase.
-/

noncomputable section
namespace GrossCrossings.Directional.EnergyColors

open Finset
open scoped ComplexConjugate

variable {ι κ : Type*}

private def X (z : ℂ) : ℝ := z.re ^ 2 / ‖z‖
private def Y (z : ℂ) : ℝ := z.im ^ 2 / ‖z‖
private def Z (z : ℂ) : ℝ := z.re * z.im / ‖z‖

private theorem trace (z : ℂ) : X z + Y z = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz, X, Y]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  unfold X Y
  rw [← add_div, div_eq_iff hn.ne', ← sq, Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem projection (z w : ℂ) :
    X z * X w + Y z * Y w + 2 * (Z z * Z w) ≤ |(z * conj w).re| := by
  have he : X z * X w + Y z * Y w + 2 * (Z z * Z w) =
      |(z * conj w).re|^2 / (‖z‖ * ‖w‖) := by
    unfold X Y Z
    rw [sq_abs, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [he]
  by_cases hd : ‖z‖ * ‖w‖ = 0
  · rw [hd, div_zero]
    exact abs_nonneg _
  have hp : 0 < ‖z‖ * ‖w‖ :=
    lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hd)
  rw [div_le_iff₀ hp, sq]
  exact mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans_eq (by rw [Complex.norm_mul, Complex.norm_conj]))
    (abs_nonneg _)

private theorem sum_sq (S : Finset ι) (v : ι → ℝ) :
    (∑ i ∈ S, v i)^2 = ∑ i ∈ S, ∑ j ∈ S, v i * v j := by
  rw [sq, sum_mul]
  simp_rw [mul_sum]

/-- Within one cell the sum of absolute real parts, including the
diagonal, is at least half the square of the total mass. -/
theorem one_cell (S : Finset ι) (z : ι → ℂ) :
    (∑ i ∈ S, ‖z i‖)^2 ≤ 2 * ∑ i ∈ S, ∑ j ∈ S, |(z i * conj (z j)).re| := by
  have hs : (∑ i ∈ S, ‖z i‖) = (∑ i ∈ S, X (z i)) + ∑ i ∈ S, Y (z i) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (trace _).symm
  calc
    _ ≤ 2 * ((∑ i ∈ S, X (z i))^2 + (∑ i ∈ S, Y (z i))^2 +
        2 * (∑ i ∈ S, Z (z i))^2) := by
      rw [hs]
      linarith only [sq_nonneg ((∑ i ∈ S, X (z i)) - ∑ i ∈ S, Y (z i)),
        sq_nonneg (∑ i ∈ S, Z (z i))]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [sum_sq, sum_sq, sum_sq, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun j _ => projection _ _

/-- The signed sum in a cell is nonnegative, so the positive part
captures at least half the absolute sum. The diagonal is included. -/
theorem one_cell_pos (S : Finset ι) (z : ι → ℂ) :
    (∑ i ∈ S, ‖z i‖)^2 ≤ 4 * ∑ i ∈ S, ∑ j ∈ S, max (z i * conj (z j)).re 0 := by
  have he : (∑ i ∈ S, ∑ j ∈ S, (z i * conj (z j)).re) =
      (∑ i ∈ S, (z i).re)^2 + (∑ i ∈ S, (z i).im)^2 := by
    rw [sum_sq, sum_sq, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by simp [Complex.mul_re]
  have hn := add_nonneg (sq_nonneg (∑ i ∈ S, (z i).re)) (sq_nonneg (∑ i ∈ S, (z i).im))
  rw [← he] at hn
  have hp (x : ℝ) : |x| + x ≤ 2 * max x 0 := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, max_eq_left hx, two_mul]
    · rw [abs_of_nonpos hx, max_eq_right hx, neg_add_cancel, mul_zero]
  have hh : (∑ i ∈ S, ∑ j ∈ S, (|(z i * conj (z j)).re| + (z i * conj (z j)).re)) ≤
      ∑ i ∈ S, ∑ j ∈ S, 2 * max (z i * conj (z j)).re 0 :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => hp _
  simp_rw [sum_add_distrib, ← mul_sum] at hh
  linarith only [one_cell S z, hn, hh]

private theorem cells_of_bound [Fintype κ] [DecidableEq κ] (S : Finset ι) (box : ι → κ)
    (z : ι → ℂ) (c : ℝ) (hc₀ : 0 ≤ c) (f F : ι → ι → ℝ)
    (hf : ∀ A : Finset ι, (∑ i ∈ A, ‖z i‖)^2 ≤ c * ∑ i ∈ A, ∑ j ∈ A, f i j)
    (hn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ F i j)
    (hb : ∀ i ∈ S, ∀ j ∈ S, box j = box i → f i j ≤ F i j) :
    (∑ i ∈ S, ‖z i‖)^2 ≤
      c * (Fintype.card κ : ℝ) * ∑ i ∈ S, ∑ j ∈ S, F i j := by
  let A (b : κ) := S.filter fun i => box i = b
  let mass (b : κ) := ∑ i ∈ A b, ‖z i‖
  have hc : (∑ b, mass b)^2 ≤ (Fintype.card κ : ℝ) * ∑ b, (mass b)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset κ)
      (fun _ => (1 : ℝ)) mass
  have hm : (∑ b, mass b) = (∑ i ∈ S, ‖z i‖) :=
    sum_fiberwise S box (fun i => ‖z i‖)
  rw [hm] at hc
  apply hc.trans
  rw [mul_comm c, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← sum_fiberwise S box (fun i => ∑ j ∈ S, F i j), mul_sum]
  refine sum_le_sum fun b _ => (hf (A b)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hc₀
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hiS, hib⟩ := mem_filter.mp hi
  calc
    _ ≤ ∑ j ∈ A b, F i j := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hjS, hjb⟩ := mem_filter.mp hj
      exact hb i hiS j hjS (hjb.trans hib.symm)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun j hj _ => hn i hiS j hj)

/-- A symmetric majorant is unnecessary. It is enough to dominate
the absolute real product on ordered pairs within each cell. -/
theorem cells [Fintype κ] [DecidableEq κ] (S : Finset ι) (box : ι → κ)
    (z : ι → ℂ) (F : ι → ι → ℝ)
    (hn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ F i j)
    (hb : ∀ i ∈ S, ∀ j ∈ S, box j = box i → |(z i * conj (z j)).re| ≤ F i j) :
    (∑ i ∈ S, ‖z i‖)^2 ≤
      2 * (Fintype.card κ : ℝ) * ∑ i ∈ S, ∑ j ∈ S, F i j :=
  cells_of_bound S box z 2 (by norm_num) (fun i j => |(z i * conj (z j)).re|) F
    (fun A => one_cell A z) hn hb

private theorem weighted_of_bound [Fintype κ] [DecidableEq κ] (S : Finset ι) (box : ι → κ)
    (z : ι → ℂ) (c : ℝ) (hc₀ : 0 ≤ c) (f w : ι → ι → ℝ)
    (hf : ∀ A : Finset ι, (∑ i ∈ A, ‖z i‖)^2 ≤ c * ∑ i ∈ A, ∑ j ∈ A, f i j)
    (hf₀ : ∀ i j, 0 ≤ f i j) (hd : ∀ i, f i i = ‖z i‖^2)
    (hn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ w i j)
    (hb : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → box j = box i → 1 ≤ 2 * w i j) :
    (∑ i ∈ S, ‖z i‖)^2 ≤ c * (Fintype.card κ : ℝ) *
      ((∑ i ∈ S, ‖z i‖^2) + 2 * ∑ i ∈ S, ∑ j ∈ S, w i j * f i j) := by
  classical
  let F (i j : ι) := (if i = j then ‖z i‖^2 else 0) +
    2 * (w i j * f i j)
  have hm (i j : ι) (hi : i ∈ S) (hj : j ∈ S) :
      0 ≤ 2 * (w i j * f i j) :=
    mul_nonneg (by norm_num) (mul_nonneg (hn i hi j hj) (hf₀ _ _))
  have hp : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ F i j := by
    intro i hi j hj
    exact add_nonneg (by split <;> simp) (hm i j hi hj)
  have hh : ∀ i ∈ S, ∀ j ∈ S, box j = box i → f i j ≤ F i j := by
    intro i hi j hj he
    unfold F
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      exact (hd _).le.trans (le_add_of_nonneg_right (hm i i hi hi))
    rw [if_neg h, zero_add, ← mul_assoc]
    exact le_mul_of_one_le_left (hf₀ _ _) (hb i hi j hj h he)
  apply (cells_of_bound S box z c hc₀ f F hf hp hh).trans_eq
  congr 1
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  unfold F
  rw [sum_add_distrib, mul_sum]
  simp [hi]

/-- For a triangular cutoff take w zero on equal minors, with cells
of length at most half the cutoff. Off-diagonal pairs in the same
cell must then have distinct minors. -/
theorem weighted [Fintype κ] [DecidableEq κ] (S : Finset ι) (box : ι → κ)
    (z : ι → ℂ) (w : ι → ι → ℝ)
    (hn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ w i j)
    (hb : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → box j = box i → 1 ≤ 2 * w i j) :
    (∑ i ∈ S, ‖z i‖)^2 ≤ 2 * (Fintype.card κ : ℝ) *
      ((∑ i ∈ S, ‖z i‖^2) + 2 * ∑ i ∈ S, ∑ j ∈ S, w i j * |(z i * conj (z j)).re|) := by
  refine weighted_of_bound S box z 2 (by norm_num) (fun i j => |(z i * conj (z j)).re|) w
    (fun A => one_cell A z) (fun _ _ => abs_nonneg _) (fun i => ?_) hn hb
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
    abs_of_nonneg (sq_nonneg _)]

/-- A lower bound for the weighted sum of positive real parts alone,
after paying for the diagonal. -/
theorem weighted_pos [Fintype κ] [DecidableEq κ] (S : Finset ι) (box : ι → κ)
    (z : ι → ℂ) (w : ι → ι → ℝ)
    (hn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ w i j)
    (hb : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → box j = box i → 1 ≤ 2 * w i j) :
    (∑ i ∈ S, ‖z i‖)^2 ≤ 4 * (Fintype.card κ : ℝ) *
      ((∑ i ∈ S, ‖z i‖^2) + 2 * ∑ i ∈ S, ∑ j ∈ S, w i j * max (z i * conj (z j)).re 0) := by
  refine weighted_of_bound S box z 4 (by norm_num) (fun i j => max (z i * conj (z j)).re 0) w
    (fun A => one_cell_pos A z) (fun _ _ => le_max_right _ _) (fun i => ?_) hn hb
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
    max_eq_left (sq_nonneg _)]

/-- Interpolate the total magnitude from the second and fourth moments.
This formulation also covers the zero sequence. -/
theorem mass (S : Finset ι) (z : ι → ℂ) :
    (∑ i ∈ S, ‖z i‖^2)^3 ≤ (∑ i ∈ S, ‖z i‖)^2 * ∑ i ∈ S, ‖z i‖^4 := by
  have h₁ : (∑ i ∈ S, ‖z i‖^2)^2 ≤ (∑ i ∈ S, ‖z i‖) * ∑ i ∈ S, ‖z i‖^3 := by
    have hc := sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt ‖z i‖)
      (fun i => Real.sqrt ‖z i‖ * ‖z i‖)
    have hx (i : ι) : Real.sqrt ‖z i‖ * (Real.sqrt ‖z i‖ * ‖z i‖) = ‖z i‖^2 := by
      rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _), sq]
    have hy (i : ι) : (Real.sqrt ‖z i‖ * ‖z i‖)^2 = ‖z i‖^3 := by
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      ring
    simpa only [hx, hy, Real.sq_sqrt (norm_nonneg _)] using hc
  have h₂ : (∑ i ∈ S, ‖z i‖^3)^2 ≤ (∑ i ∈ S, ‖z i‖^2) * ∑ i ∈ S, ‖z i‖^4 := by
    have hc := sum_mul_sq_le_sq_mul_sq S (fun i => ‖z i‖) (fun i => ‖z i‖^2)
    have hx (i : ι) : ‖z i‖ * ‖z i‖^2 = ‖z i‖^3 := by ring
    simpa only [hx, ← pow_mul, show 2 * 2 = (4 : ℕ) by decide] using hc
  rcases (sum_nonneg (s := S) (fun i _ => sq_nonneg ‖z i‖)).eq_or_lt with hz | hp
  · rw [← hz, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => pow_nonneg (norm_nonneg _) 4)
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ((∑ i ∈ S, ‖z i‖^2)^2)^2 := by ring
    _ ≤ ((∑ i ∈ S, ‖z i‖) * ∑ i ∈ S, ‖z i‖^3)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ ≤ (∑ i ∈ S, ‖z i‖)^2 * ((∑ i ∈ S, ‖z i‖^2) * ∑ i ∈ S, ‖z i‖^4) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = _ := by ring

/-- The two finite steps combined without division by the fourth moment. -/
theorem moments [Fintype κ] [DecidableEq κ] (S : Finset ι) (box : ι → κ)
    (z : ι → ℂ) (w : ι → ι → ℝ)
    (hn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ w i j)
    (hb : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → box j = box i → 1 ≤ 2 * w i j) :
    (∑ i ∈ S, ‖z i‖^2)^3 ≤ 2 * (Fintype.card κ : ℝ) *
      ((∑ i ∈ S, ‖z i‖^2) + 2 * ∑ i ∈ S, ∑ j ∈ S, w i j * |(z i * conj (z j)).re|) *
      (∑ i ∈ S, ‖z i‖^4) :=
  (mass S z).trans (mul_le_mul_of_nonneg_right (weighted S box z w hn hb)
    (sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) 4))

/-- The positive part version of the two finite steps. -/
theorem moments_pos [Fintype κ] [DecidableEq κ] (S : Finset ι) (box : ι → κ)
    (z : ι → ℂ) (w : ι → ι → ℝ)
    (hn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ w i j)
    (hb : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → box j = box i → 1 ≤ 2 * w i j) :
    (∑ i ∈ S, ‖z i‖^2)^3 ≤ 4 * (Fintype.card κ : ℝ) *
      ((∑ i ∈ S, ‖z i‖^2) + 2 * ∑ i ∈ S, ∑ j ∈ S, w i j * max (z i * conj (z j)).re 0) *
      (∑ i ∈ S, ‖z i‖^4) :=
  (mass S z).trans (mul_le_mul_of_nonneg_right (weighted_pos S box z w hn hb)
    (sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) 4))

end GrossCrossings.Directional.EnergyColors
