import GrossCrossings.Directional.WindowQR
import Mathlib.Probability.Distributions.Beta
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp

/-!
# The beta parameters of the orthogonal residuals

Column numbers start at zero. For a squared projection of a uniform
ball vector, the shape parameters are half the projected dimension
and one plus half the discarded dimension. This file evaluates these
parameters from the prefix ranks and identifies the product of their
normalizing constants with the recursively normalized simplex integral.
The distribution of a random projection is a separate input.
-/

open Module ProbabilityTheory Real Finset

namespace GrossCrossings.Directional.WindowBetaShape

noncomputable section

def first (n i : ℕ) : ℝ := ((n - i : ℕ) : ℝ) / 2

def second (i : ℕ) : ℝ := (i : ℝ) / 2 + 1

def shape (n : ℕ) : ℝ := ((n : ℝ) - 1) * ((n : ℝ) + 4) / 4 + 1

/-- The parameters use the dimensions of the two orthogonal summands.
Only the earlier columns are assumed independent. -/
theorem parameters {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : Fin n → E) (i : Fin n) (hdim : finrank ℝ E = n)
    (hi : LinearIndependent ℝ (fun j : Set.Iio i => f j)) :
    (finrank ℝ (WindowQR.prior f i)ᗮ : ℝ) / 2 = first n i ∧
    (finrank ℝ (WindowQR.prior f i) : ℝ) / 2 + 1 = second i := by
  have hd := WindowQR.residual_dimension f i hdim hi
  have h := (WindowQR.prior f i).finrank_add_finrank_orthogonal
  rw [hd, hdim] at h
  have hprev : finrank ℝ (WindowQR.prior f i) = i.val := by omega
  rw [hd, hprev]
  exact ⟨rfl, rfl⟩

theorem shape_succ (n : ℕ) : shape (n + 1) = second n + shape n := by
  unfold shape second
  push_cast
  ring

private theorem second_pos (i : ℕ) : 0 < second i := by
  unfold second
  positivity

private theorem shape_pos {n : ℕ} (hn : 0 < n) : 0 < shape n := by
  have h : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  unfold shape
  positivity

/-- The simplex normalizer, with one beta integral for each new factor
after the first. -/
def correction (n : ℕ) : ℝ :=
  ∏ k ∈ range (n - 1), 1 / beta (second (k + 1)) (shape (k + 1))

/-- Telescoping between consecutive prefix dimensions. -/
theorem correction_eq {n : ℕ} (hn : 0 < n) :
    correction n = Gamma (shape n) / ∏ j ∈ range n, Gamma (second j) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [correction, shape, second]
  | succ k h ih =>
    have hprev : correction (k + 1) = correction k * (1 / beta (second k) (shape k)) := by
      unfold correction
      rw [Nat.add_sub_cancel, show k = (k - 1) + 1 from (Nat.sub_add_cancel h).symm]
      rw [prod_range_succ]
      simp
    have hnon := (Gamma_pos_of_pos (shape_pos h)).ne'
    rw [hprev, ih, beta, shape_succ, prod_range_succ]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]
    field_simp

private theorem first_second {n i : ℕ} (hi : i < n) :
    first n i + second i = 1 + (n : ℝ) / 2 := by
  unfold first second
  rw [Nat.cast_sub hi.le]
  ring

private theorem first_gamma_prod (n : ℕ) :
    ∏ i ∈ range n, Gamma (first n i) =
    ∏ j ∈ range n, Gamma (((j : ℝ) + 1) / 2) := by
  rw [← prod_range_reflect (fun j => Gamma (((j : ℝ) + 1) / 2)) n]
  apply prod_congr rfl
  intro i hi
  have h := mem_range.mp hi
  unfold first
  rw [show n - i = (n - 1 - i) + 1 by omega, Nat.cast_add, Nat.cast_one]

/-- The beta product that multiplies the unnormalized factors. -/
theorem beta_product (n : ℕ) :
    (∏ i ∈ range n, 1 / beta (first n i) (second i)) =
      Gamma (1 + (n : ℝ) / 2) ^ n /
        ((∏ j ∈ range n, Gamma (((j : ℝ) + 1) / 2)) *
          ∏ j ∈ range n, Gamma (second j)) := by
  calc
    _ = ∏ i ∈ range n, Gamma (1 + (n : ℝ) / 2) /
          (Gamma (first n i) * Gamma (second i)) := by
      apply prod_congr rfl
      intro i hi
      rw [beta, first_second (mem_range.mp hi), one_div, inv_div]
    _ = _ := by
      rw [prod_div_distrib, prod_const, card_range, prod_mul_distrib, first_gamma_prod]

/-- Multiplying the endpoint coefficient by the simplex normalizer
recovers exactly the independent beta density normalizers. -/
theorem normalizer {n : ℕ} (hn : 0 < n) :
    Gamma (1 + (n : ℝ) / 2) ^ n /
      (Gamma (shape n) * ∏ j ∈ range n, Gamma (((j : ℝ) + 1) / 2)) *
      correction n =
      ∏ i ∈ range n, 1 / beta (first n i) (second i) := by
  have hnon := (Gamma_pos_of_pos (shape_pos hn)).ne'
  rw [correction_eq hn, beta_product]
  field_simp

/-- The resulting laws have positive parameters, including at the
first and last columns. -/
theorem beta_probability (n : ℕ) (i : Fin n) :
    MeasureTheory.IsProbabilityMeasure (betaMeasure (first n i) (second i)) := by
  refine isProbabilityMeasureBeta ?_ (second_pos i)
  unfold first
  have h : 0 < n - i.val := Nat.sub_pos_of_lt i.isLt
  positivity

/-- The same identity in actual prefix and projection dimensions. -/
theorem residual_normalizer {n : ℕ} (hn : 0 < n) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (f : Fin n → E)
    (hdim : finrank ℝ E = n) (hf : LinearIndependent ℝ f) :
    Gamma (1 + (n : ℝ) / 2) ^ n /
      (Gamma (shape n) * ∏ j ∈ range n, Gamma (((j : ℝ) + 1) / 2)) *
      correction n =
      ∏ i : Fin n, 1 / beta ((finrank ℝ (WindowQR.prior f i)ᗮ : ℝ) / 2)
        ((finrank ℝ (WindowQR.prior f i) : ℝ) / 2 + 1) := by
  rw [normalizer hn, ← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl ?_
  intro i _
  obtain ⟨ha, hb⟩ := parameters f i hdim (hf.comp _ Subtype.coe_injective)
  rw [ha, hb]

end

end GrossCrossings.Directional.WindowBetaShape
