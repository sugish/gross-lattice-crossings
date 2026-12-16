import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite asymmetric distances and empty windows

A finite nonempty set of points can be arbitrary. Strict inequalities
of the shifted distance correspond exactly to closed windows without
points, including zero-width windows. No distributional assumption is used.
-/

open Set
namespace GrossCrossings.Directional.Gap
noncomputable section

variable {S : Finset ℝ} (hS : S.Nonempty) {ρ : ℝ}

/-- Minimum cost to reach a point from y, with cost ρ per unit to the right. -/
def asymmetricDistance (ρ y : ℝ) : ℝ :=
  S.inf' hS (fun q => max (y - q) (ρ * (q - y)))

/-- A point exactly on either boundary prevents strict exceedance. -/
theorem distance_gt_iff_empty (hρ : 0 < ρ) (x t a : ℝ) :
    a < asymmetricDistance hS ρ (x + t) ↔
      Disjoint (S : Set ℝ) (Icc (x + t - a) (x + t + a / ρ)) := by
  rw [asymmetricDistance, Finset.lt_inf'_iff, Set.disjoint_left]
  refine forall_congr' fun q => forall_congr' fun _ => ?_
  rw [← not_le, max_le_iff, mem_Icc, ← sub_le_iff_le_add', le_div_iff₀ hρ, mul_comm]
  exact not_congr (and_congr_left' (by constructor <;> intro <;> linarith))

/-- Each nonempty closed interval is a window with the stated nonnegative cost. -/
theorem window_parameters (hρ : 0 < ρ) (x l r : ℝ) (hlr : l ≤ r) :
    let a := (r - l) / (1 + 1 / ρ)
    let t := l + a
    0 ≤ a ∧ Icc (x + t - a) (x + t + a / ρ) = Icc (x + l) (x + r) := by
  have hd : 0 < 1 + 1 / ρ := add_pos one_pos (one_div_pos.mpr hρ)
  have ha := div_mul_cancel₀ (r - l) hd.ne'
  rw [mul_add, mul_one, mul_one_div] at ha
  refine ⟨div_nonneg (sub_nonneg.mpr hlr) hd.le, ?_⟩
  congr 1 <;> linarith

/-- Joint exceedances avoid the union, even for overlapping windows. -/
theorem distances_gt_iff_empty_union {ι : Type*} (hρ : 0 < ρ)
    (I : Finset ι) (x : ℝ) (t a : ι → ℝ) :
    (∀ i ∈ I, a i < asymmetricDistance hS ρ (x + t i)) ↔
      Disjoint (S : Set ℝ) (⋃ i ∈ I, Icc (x + t i - a i) (x + t i + a i / ρ)) := by
  simp only [Set.disjoint_iUnion_right, distance_gt_iff_empty hS hρ]

/-- Recover the avoidance event of any finite family of closed intervals. -/
theorem empty_union_iff_distances_gt {ι : Type*} (hρ : 0 < ρ)
    (I : Finset ι) (x : ℝ) (l r : ι → ℝ) (hlr : ∀ i ∈ I, l i ≤ r i) :
    Disjoint (S : Set ℝ) (⋃ i ∈ I, Icc (x + l i) (x + r i)) ↔
      ∀ i ∈ I, (r i - l i) / (1 + 1 / ρ) <
        asymmetricDistance hS ρ (x + (l i + (r i - l i) / (1 + 1 / ρ))) := by
  simp only [Set.disjoint_iUnion_right, distance_gt_iff_empty hS hρ]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [(window_parameters hρ x (l i) (r i) (hlr i hi)).2]

/-- For ρ = 7/19 the normalized height 26/7 times the distance is
compared directly with each window length. -/
theorem prime_window_union {ι : Type*} (I : Finset ι) (x : ℝ) (l r : ι → ℝ)
    (hlr : ∀ i ∈ I, l i ≤ r i) :
    Disjoint (S : Set ℝ) (⋃ i ∈ I, Icc (x + l i) (x + r i)) ↔
      ∀ i ∈ I, r i - l i < 26 / 7 *
        asymmetricDistance hS (7 / 19) (x + (l i + 7 / 26 * (r i - l i))) := by
  rw [empty_union_iff_distances_gt hS (by norm_num : (0 : ℝ) < 7 / 19) I x l r hlr]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [show (r i - l i) / (1 + 1 / ((7 : ℝ) / 19)) = 7 / 26 * (r i - l i) by ring]
  constructor <;> intro h <;> linarith

end
end GrossCrossings.Directional.Gap
