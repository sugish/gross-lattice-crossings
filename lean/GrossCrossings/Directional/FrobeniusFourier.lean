import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A missing residue and the Fourier coefficients of a finite box

We use the standard additive character on ZMod q. A residue missing
from the image of any finite sample forces at least the mass at zero
frequency in the absolute sum at the other frequencies. For sums of
independent draws the coefficients factor exactly. All sums here are
finite and use counting measure.
-/

open Finset AddChar ZMod

namespace GrossCrossings.Directional.FrobeniusFourier

variable {q : ℕ} [NeZero q]

/-- Fourier inversion at a missing residue, before normalization. -/
theorem missing {Ω : Type*} [Fintype Ω] {X : Ω → ZMod q} {r : ZMod q}
    (hx : ∀ u, X u ≠ r) :
    (Fintype.card Ω : ℝ) ≤ ∑ t ∈ (univ : Finset (ZMod q)).erase 0,
      ‖∑ u, stdAddChar (X u * t)‖ := by
  let f : ZMod q → ℂ := fun t => ∑ u, stdAddChar ((X u - r) * t)
  have hz : ∑ t, f t = 0 := by
    unfold f
    rw [sum_comm]
    apply sum_eq_zero
    intro u _
    exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar q (sub_ne_zero.mpr (hx u)))
  have hz0 : f 0 = (Fintype.card Ω : ℂ) := by
    simp [f, map_zero_eq_one]
  have hnorm (t : ZMod q) : ‖f t‖ = ‖∑ u, stdAddChar (X u * t)‖ := by
    have hh : f t = (∑ u, stdAddChar (X u * t)) * stdAddChar (-r * t) := by
      simp only [f, sub_eq_add_neg, add_mul, map_add_eq_mul, sum_mul]
    rw [hh, norm_mul, AddChar.norm_apply, mul_one]
  have hv : ∑ t ∈ (univ : Finset (ZMod q)).erase 0, f t = -(Fintype.card Ω : ℂ) := by
    rw [← hz0, eq_neg_iff_add_eq_zero, sum_erase_add _ _ (mem_univ _)]
    exact hz
  have hb := norm_sum_le ((univ : Finset (ZMod q)).erase 0) f
  rw [hv, norm_neg, Complex.norm_natCast] at hb
  simp_rw [hnorm] at hb
  exact hb

variable {ι : Type*} [Fintype ι]

private theorem char_sum (f : ι → ZMod q) (t : ZMod q) :
    stdAddChar ((∑ i, f i) * t) = ∏ i, stdAddChar (f i * t) := by
  classical
  rw [sum_mul]
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp [map_zero_eq_one]
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, map_add_eq_mul, ih]

/-- Factorization for a product of arbitrary finite samples. -/
theorem factor [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (f : ∀ i, κ i → ZMod q) (t : ZMod q) :
    (∑ x : ∀ i, κ i, stdAddChar ((∑ i, f i (x i)) * t)) =
      ∏ i, ∑ y : κ i, stdAddChar (f i y * t) := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun x _ => char_sum (fun i => f i (x i)) t

/-- The Fourier contribution in one coordinate. -/
noncomputable def arc (N : ℕ) (u : ZMod q) : ℝ :=
  ‖∑ x : Fin N, stdAddChar (u * (x.val : ZMod q))‖

theorem arc_le (N : ℕ) (u : ZMod q) : arc N u ≤ N := by
  unfold arc
  refine (norm_sum_le _ _).trans ?_
  simp [AddChar.norm_apply]

def draw (h N : ℕ) (a : ZMod q) (x : Fin h → Fin N) : ZMod q :=
  a * (1 + ∑ j, ((x j).val : ZMod q))

theorem repeated (h N : ℕ) (a t : ZMod q) :
    ‖∑ x : Fin h → Fin N,
       stdAddChar (draw h N a x * t)‖ =
    arc N (a * t) ^ h := by
  unfold draw
  have he (x : Fin h → Fin N) :
      (a * (1 + ∑ j, ((x j).val : ZMod q))) * t =
      a * t + (∑ j, a * ((x j).val : ZMod q)) * t := by
    rw [mul_add, mul_one, mul_sum, add_mul]
  simp_rw [he, map_add_eq_mul]
  rw [← mul_sum, norm_mul, AddChar.norm_apply, one_mul]
  have hf := factor (κ := fun _ : Fin h => Fin N)
    (fun _ x => a * (x.val : ZMod q)) t
  rw [hf]
  simp [arc, mul_right_comm a _ t, norm_pow]

theorem missing_product [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (f : ∀ i, κ i → ZMod q) (r : ZMod q)
    (hx : ∀ x : ∀ i, κ i, (∑ i, f i (x i)) ≠ r) :
    (∏ i, (Fintype.card (κ i) : ℝ)) ≤ ∑ t ∈ (univ : Finset (ZMod q)).erase 0,
      ∏ i, ‖∑ y : κ i, stdAddChar (f i y * t)‖ := by
  have hh := missing (X := fun x : ∀ i, κ i => ∑ i, f i (x i)) hx
  rw [Fintype.card_pi, Nat.cast_prod] at hh
  apply hh.trans
  apply le_of_eq
  apply sum_congr rfl
  intro t _
  rw [factor f t, norm_prod]

private theorem normalized [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (f : ∀ i, κ i → ZMod q) (r : ZMod q)
    (hx : ∀ x : ∀ i, κ i, (∑ i, f i (x i)) ≠ r)
    (s : ι → ℝ) (g : ι → ZMod q → ℝ)
    (hs : ∀ i, (Fintype.card (κ i) : ℝ) = s i)
    (hg : ∀ i t, ‖∑ y : κ i, stdAddChar (f i y * t)‖ = g i t) :
    (∏ i, s i) ≤ ∑ t ∈ (univ : Finset (ZMod q)).erase 0, ∏ i, g i t := by
  have H := missing_product f r hx
  simp_rw [hs, hg] at H
  exact H

/-- A box of h independent draws per coordinate. -/
theorem box_bound [DecidableEq ι] (h : ℕ) (N : ι → ℕ) (a : ι → ℕ) (r : ZMod q)
    (hx : ∀ x : ∀ i, Fin h → Fin (N i),
      (∑ i, draw h (N i) (a i : ZMod q) (x i)) ≠ r) :
    (∏ i, (N i : ℝ) ^ h) ≤ ∑ t ∈ (univ : Finset (ZMod q)).erase 0,
      ∏ i, arc (N i) ((a i : ZMod q) * t) ^ h := by
  exact normalized (κ := fun i => Fin h → Fin (N i))
    (fun i => draw h (N i) (a i : ZMod q)) r hx
    (fun i => (N i : ℝ) ^ h) (fun i t => arc (N i) ((a i : ZMod q) * t) ^ h)
    (by intro i; simp) (fun i t => repeated h (N i) (a i : ZMod q) t)

end GrossCrossings.Directional.FrobeniusFourier
