import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projected covariance of the extra edges of K_{a,a+1}

We solve the normal equations with explicit coefficients, and compute
the residual Gram entry for every two edges, including identical,
adjacent and disjoint pairs. The input blocks are the scalar products
in Section 4 of the simultaneous thresholds note.
-/

namespace GrossCrossings.Directional.SimultaneousBipartite

noncomputable section
variable {a : ℕ}

def mark (f : Finset (Fin a)) (i : Fin a) : ℝ := if i ∈ f then 1 else 0

def cross (i : Fin a) (j : Fin (a+1)) (k : Fin a) (l : Fin (a+1)) : ℝ :=
  (((if i = k then (a:ℝ) else 0) - 1 +
      (if j = l then (a:ℝ)+1 else 0)) / (2*a)) ^ 2

def mixed (f : Finset (Fin a)) (i : Fin a) : ℝ := mark f i / 4

def extra (f g : Finset (Fin a)) : ℝ := (↑(f ∩ g).card : ℝ)^2 / 4

/-- The projection coefficient in front of each cross normal in row i. -/
def coeff (f : Finset (Fin a)) (i : Fin a) : ℝ :=
  (mark f i - 1/(a:ℝ)) / ((a:ℝ)+1)

theorem mark_sum (f : Finset (Fin a)) : (∑ i, mark f i) = (f.card : ℝ) := by
  simp [mark]

theorem mark_mul_sum (f g : Finset (Fin a)) :
    (∑ i, mark f i * mark g i) = (↑(f ∩ g).card : ℝ) := by
  rw [← mark_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ f <;> by_cases hj : i ∈ g <;> simp [mark, hi, hj]

private theorem row_aux (c : ℝ) (j : Fin (a+1)) :
    (∑ l : Fin (a+1), (c + (if j = l then (a:ℝ)+1 else 0))^2) =
      ((a:ℝ)+1) * (c^2 + 2*c + ((a:ℝ)+1)) := by
  have he (l : Fin (a+1)) :
      (c + (if j = l then (a:ℝ)+1 else 0))^2 =
      c^2 + if j = l then ((a:ℝ)+1) * (2*c + ((a:ℝ)+1)) else 0 := by
    split <;> ring
  simp_rw [he, Finset.sum_add_distrib]
  simp
  ring

theorem row (ha : 0 < a) (i : Fin a) (j : Fin (a+1)) (k : Fin a) :
    (∑ l : Fin (a+1), cross i j k l) =
      ((a:ℝ)+1)/4 * ((if i = k then 1 else 0) + 1/(a:ℝ)) := by
  simp only [cross, div_pow, ← Finset.sum_div]
  rw [row_aux]
  split <;> field_simp <;> ring

/-- Multiplying the full cross block by the repeated coefficient vector
gives exactly the mixed block, for every extra edge f. -/
theorem normal_equations (ha : 0 < a) {f : Finset (Fin a)} (hf : f.card = 2)
    (i : Fin a) (j : Fin (a+1)) :
    (∑ k : Fin a, ∑ l : Fin (a+1), cross i j k l * coeff f k) = mixed f i := by
  have hc : (∑ k, coeff f k) = 1 / ((a:ℝ)+1) := by
    rw [show (∑ k, coeff f k) = (∑ k, (mark f k - 1 / (a:ℝ))) / ((a:ℝ)+1) by
      simp only [coeff, Finset.sum_div]]
    rw [Finset.sum_sub_distrib, mark_sum, hf]
    simp
    field_simp
    ring
  simp_rw [← Finset.sum_mul, row ha, mul_assoc, add_mul]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hc]
  simp [ite_mul, mixed, coeff]
  field_simp
  ring

theorem projected_entry (ha : 0 < a) {f : Finset (Fin a)} (hf : f.card = 2)
    (g : Finset (Fin a)) :
    (∑ i : Fin a, ∑ _ : Fin (a+1), mixed f i * coeff g i) =
      ((↑(f ∩ g).card : ℝ) - 2 / (a:ℝ)) / 4 := by
  have he (i : Fin a) : (∑ _ : Fin (a+1), mixed f i * coeff g i) =
      (mark f i * mark g i - mark f i / (a:ℝ)) / 4 := by
    simp [mixed, coeff]
    field_simp
  simp_rw [he]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, mark_sum, mark_mul_sum, hf]
  norm_num

/-- The off-diagonal residual does not depend on whether f and g meet. -/
theorem residual (ha : 0 < a) {f g : Finset (Fin a)} (hf : f.card = 2) (hg : g.card = 2) :
    extra f g - (∑ i : Fin a, ∑ _ : Fin (a+1), mixed f i * coeff g i) =
      (if f = g then (1:ℝ)/2 else 0) + 1 / (2*(a:ℝ)) := by
  rw [projected_entry ha hf, extra]
  by_cases h : f = g
  · subst g
    simp [hf]
    field_simp
    ring
  have hsmall : (f ∩ g).card < 2 := by
    by_contra! hh
    have h1 : f ∩ g = f := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h2 : f ∩ g = g := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact h (h1.symm.trans h2)
  have hd : (f ∩ g).card = 0 ∨ (f ∩ g).card = 1 := by omega
  rw [if_neg h]
  rcases hd with hh | hh <;> rw [hh] <;> norm_num <;> field_simp <;> ring

end
end GrossCrossings.Directional.SimultaneousBipartite
