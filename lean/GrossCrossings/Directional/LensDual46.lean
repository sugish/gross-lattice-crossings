import GrossCrossings.Directional.LensData46
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

/-! # Integral coordinates in the triangular relation basis

The inverse of the row basis can be evaluated using ordinary backward
differences of step p-1. The number of differences depends on the output
coordinate, and may vary from one row to the next.
-/

namespace GrossCrossings.Directional.LensDual46

open LensData46 Finset

variable {p d : ℕ}

abbrev Vec (d : ℕ) := Fin (d+1) → ℤ

/-- Truncated coefficients of z^j / (1-z^w)^c. -/
def row (w c : ℕ) (j : Fin (d+1)) : Vec d := fun i =>
  if j.val ≤ i.val ∧ w ∣ i.val-j.val then
    ((c+(i.val-j.val)/w-1).choose ((i.val-j.val)/w) : ℤ)
  else 0

def U (p : ℕ) (j : Fin (d+1)) : Vec d := row (p-1) (chi p j.val) j

def prev (i : Fin (d+1)) (w : ℕ) : Fin (d+1) := ⟨i.val-w, by omega⟩

def shift (w : ℕ) : Module.End ℤ (Vec d) where
  toFun f i := if w ≤ i.val then f (prev i w) else 0
  map_add' f g := by ext i; by_cases h : w ≤ i.val <;> simp [h]
  map_smul' a f := by ext i; by_cases h : w ≤ i.val <;> simp [h]

def diff (w : ℕ) : Module.End ℤ (Vec d) := 1 - shift w

def phi (p : ℕ) (i : Fin (d+1)) : Vec d →ₗ[ℤ] ℤ where
  toFun f := ((diff (p-1)) ^ t p i.val) f i
  map_add' f g := by rw [map_add]; rfl
  map_smul' a f := by rw [map_smul]; rfl

theorem diag (p : ℕ) (j : Fin (d+1)) : U p j j = 1 := by
  simp [U, row]

theorem tri (p : ℕ) (j i : Fin (d+1)) (h : i < j) : U p j i = 0 := by
  exact if_neg fun h' => (not_le_of_gt h) h'.1

private theorem diff_apply (w : ℕ) (f : Vec d) (i : Fin (d+1)) :
    diff w f i = f i - if w ≤ i.val then f (prev i w) else 0 := rfl

theorem shift_pow (w j : ℕ) (f : Vec d) (i : Fin (d+1)) (h : w*j ≤ i.val) :
    ((shift w)^j) f i = f (prev i (w*j)) := by
  induction j generalizing i with
  | zero =>
    rw [pow_zero, Module.End.one_apply]
    rfl
  | succ j ih =>
    rw [Nat.mul_succ] at h ⊢
    rw [pow_succ', Module.End.mul_apply]
    change (if w ≤ i.val then ((shift w)^j) f (prev i w) else 0) = _
    rw [if_pos (by omega), ih (prev i w) (by simp only [prev]; omega)]
    congr 1
    apply Fin.ext
    simp only [prev]
    omega

theorem t_le (p i : ℕ) : (p-1)*t p i ≤ i := by
  apply le_trans _ (Nat.mul_div_le i (p-1))
  exact Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))

private theorem neg_shift_pow (w j : ℕ) (f : Vec d) (i : Fin (d+1)) :
    ((-shift w)^j) f i = (-1:ℤ)^j * ((shift w)^j) f i := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ, pow_succ, Module.End.mul_apply, LinearMap.neg_apply, map_neg,
      Pi.neg_apply, ih, Module.End.mul_apply]
    ring

theorem phi_apply (_hp : 1 < p) (i : Fin (d+1)) (f : Vec d) :
    phi p i f = ∑ j ∈ range (t p i.val+1),
      (-1:ℤ)^j * ((t p i.val).choose j:ℤ) * f (prev i ((p-1)*j)) := by
  change ((diff (p-1))^t p i.val) f i = _
  rw [show diff (d := d) (p-1) = -shift (p-1) + 1 by
        unfold diff; rw [sub_eq_add_neg]; exact add_comm _ _,
      (Commute.one_right _).add_pow, LinearMap.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [one_pow, mul_one, Module.End.mul_apply, Module.End.natCast_apply,
    map_nsmul, Pi.smul_apply, nsmul_eq_mul, neg_shift_pow,
    shift_pow _ _ _ _ (le_trans (Nat.mul_le_mul_left _ hj') (t_le p i.val))]
  ring

#print axioms phi_apply

end GrossCrossings.Directional.LensDual46
