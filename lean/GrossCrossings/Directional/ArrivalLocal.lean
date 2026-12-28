import GrossCrossings.Directional.ArrivalCRT
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The singular density for a symmetric ternary matrix

Split off the last row and column. Every nonzero leading block contributes
exactly q² singular completions, including the rank-one case. The zero
block contributes q³. Variables of the sieve box consist of the first
diagonal entry, two differences to it, and three off-diagonal entries.
-/

namespace GrossCrossings.Directional.Arrival

open Finset
noncomputable section

section Local
variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

/-- Determinant of the symmetric matrix with columns (a,w,u), (w,b,v),
(u,v,c). -/
def symDet {R : Type} [CommRing R] (a b w u v c : R) :=
  (a*b - w^2)*c - (a*v^2 + b*u^2 - 2*w*u*v)

def singular (a b w u v c : K) : ℝ := if symDet a b w u v c = 0 then 1 else 0

private theorem regular_block {a b w : K} (hu : a*b - w^2 ≠ 0) (u v : K) :
    ∑ c, singular a b w u v c = 1 := by
  have h (c : K) :
      symDet a b w u v c = 0 ↔ (a*v^2 + b*u^2 - 2*w*u*v)/(a*b - w^2) = c := by
    rw [symDet, sub_eq_zero, div_eq_iff hu, mul_comm c, eq_comm]
  simp [singular, h]

private theorem rank_one_block {a b w : K} (ha : a ≠ 0) (hab : a*b - w^2 = 0)
    (u : K) :
    (∑ v, ∑ c, singular a b w u v c) = (Fintype.card K : ℝ) := by
  have h (v c : K) : symDet a b w u v c = 0 ↔ w*u/a = v := by
    have he : a * symDet a b w u v c = -(v*a-w*u)^2 := by
      rw [symDet, hab]
      linear_combination -u^2 * hab
    rw [← mul_eq_zero_iff_left ha, he, neg_eq_zero, sq_eq_zero_iff, sub_eq_zero,
      div_eq_iff ha, eq_comm]
  simp [singular, h]

private theorem complete_block (a b w : K) :
    (∑ u, ∑ v, ∑ c, singular a b w u v c) =
      (Fintype.card K : ℝ)^2 +
        (if a = 0 ∧ b = 0 ∧ w = 0 then
          (Fintype.card K : ℝ)^3 - (Fintype.card K : ℝ)^2 else 0) := by
  by_cases h : a*b - w^2 = 0
  · by_cases ha : a = 0
    · by_cases hb : b = 0
      · subst a b
        have hw : w = 0 := by simpa using h
        subst w
        simp [singular, symDet]
        ring
      · have hs (u v c : K) : singular a b w u v c = singular b a w v u c := by
          unfold singular
          rw [show symDet a b w u v c = symDet b a w v u c by unfold symDet; ring]
        have h' : b*a - w^2 = 0 := by rw [mul_comm b]; exact h
        rw [sum_comm]
        simp_rw [hs, rank_one_block hb h']
        simp [hb, sq]
    · simp_rw [rank_one_block ha h]
      simp [ha, sq]
  · have h' : ¬(a = 0 ∧ b = 0 ∧ w = 0) := by
      rintro ⟨rfl, rfl, rfl⟩
      simp at h
    simp_rw [regular_block h]
    simp [h', sq]

private def coords (K : Type) [Field K] :
    (Fin 6 → K) ≃ K × K × K × K × K × K where
  toFun x := (x 0, x 1 + x 0, x 3, x 4, x 5, x 2 + x 0)
  invFun := fun (a,b,w,u,v,c) i =>
    if i = 0 then a else if i = 1 then b-a else if i = 2 then c-a else
    if i = 3 then w else if i = 4 then u else v
  left_inv x := by
    funext i
    fin_cases i <;> simp (config := { decide := true })
  right_inv := by
    rintro ⟨a,b,w,u,v,c⟩
    simp (config := { decide := true })

def detDiff {R : Type} [CommRing R] (x : Fin 6 → R) :=
  symDet (x 0) (x 1 + x 0) (x 3) (x 4) (x 5) (x 2 + x 0)

theorem singular_total (K : Type) [Field K] [DecidableEq K] [Fintype K] :
    (∑ x : Fin 6 → K, if detDiff x = 0 then (1:ℝ) else 0) =
       (Fintype.card K : ℝ)^5 + (Fintype.card K : ℝ)^3 - (Fintype.card K : ℝ)^2 := by
  let f : K × K × K × K × K × K → ℝ := fun (a,b,w,u,v,c) => singular a b w u v c
  change (∑ x, f (coords K x)) = _
  rw [(coords K).sum_comp f]
  simp only [Fintype.sum_prod_type, f, complete_block, sum_add_distrib]
  have h (r : ℝ) :
      (∑ x : K, ∑ y : K, ∑ z : K, if x = 0 ∧ y = 0 ∧ z = 0 then r else 0) = r := by
    rw [Finset.sum_eq_single_of_mem (0 : K) (mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem (0 : K) (mem_univ _)]
      · simp
      · intro y _ hy
        simp [hy]
    · intro x _ hx
      simp [hx]
  rw [h]
  simp
  ring

end Local

end
end GrossCrossings.Directional.Arrival
