import GrossCrossings.Directional.LensChain32
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Abel

/-!
# Boundary cancellation for a pair of commuting cyclic actions

The point in bidegree (0,0) has an augmented boundary. Only its
difference under a rotation vanishes. This is why the two predecessor
equations below handle bidegree (0,0) separately.
-/

namespace GrossCrossings.Directional.LensGridBoundary32

open GrossCrossings.Directional.LensChain32

noncomputable section

variable {p : ℕ} [NeZero p] {X : Type*}

/-- The alternating difference and norm operators in the periodic cyclic resolution. -/
def T (g : X → X) (i : ℕ) (A : Ch p X) : Ch p X :=
  if i = 0 then 0
  else if i % 2 = 1 then push g A - A else ∑ r ∈ Finset.range p, push (g^[r]) A

/-- Prescribed boundary for the grid entry of bidegree (i,j). -/
def B (g h : X → X) (A : ℕ → ℕ → Ch p X) (i j : ℕ) : Ch p X :=
  T g i (A (i - 1) j) + (-1 : ZMod p) ^ i • T h j (A i (j - 1))

@[simp] theorem T_zero (g : X → X) (A : Ch p X) : T g 0 A = 0 := by
  simp [T]

theorem T_add (g : X → X) (i : ℕ) (A B : Ch p X) :
    T g i (A + B) = T g i A + T g i B := by
  unfold T
  split
  · exact (add_zero _).symm
  split
  · simp only [push_add]
    abel
  · simp only [push_add, Finset.sum_add_distrib]

theorem T_sub (g : X → X) (i : ℕ) (A B : Ch p X) :
    T g i (A - B) = T g i A - T g i B := by
  unfold T
  split
  · exact (sub_self _).symm
  split
  · simp only [push_sub]
    abel
  · simp only [push_sub, Finset.sum_sub_distrib]

@[simp] theorem T_apply_zero (g : X → X) (i : ℕ) : T (p := p) g i 0 = 0 := by
  have he := T_sub g i (0 : Ch p X) 0
  rw [sub_self, sub_self] at he
  exact he

private theorem push_scalar (g : X → X) (c : ZMod p) (A : Ch p X) :
    push g (c • A) = c • push g A := by
  ext
  rfl

theorem T_smul (g : X → X) (i : ℕ) (c : ZMod p) (A : Ch p X) :
    T g i (c • A) = c • T g i A := by
  unfold T
  split
  · exact (smul_zero _).symm
  split
  · simp only [push_scalar, smul_sub]
  · simp only [push_scalar, Finset.smul_sum]

private theorem push_range_sum (g : X → X) (f : ℕ → Ch p X) (n : ℕ) :
    push g (∑ r ∈ Finset.range n, f r) = ∑ r ∈ Finset.range n, push g (f r) := by
  apply LinearMap.ext
  intro c
  simp only [push_apply, LinearMap.sum_apply]

theorem T_range_sum (g : X → X) (i : ℕ) (f : ℕ → Ch p X) (n : ℕ) :
    T g i (∑ r ∈ Finset.range n, f r) = ∑ r ∈ Finset.range n, T g i (f r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, T_add, ih, Finset.sum_range_succ]

private theorem push_T {g h : X → X} (hc : Function.Commute g h) (j : ℕ) (A : Ch p X) :
    push g (T h j A) = T h j (push g A) := by
  unfold T
  split
  · ext
    rfl
  split
  · rw [push_sub, push_comm hc]
  · rw [push_range_sum]
    exact Finset.sum_congr rfl fun r _ => push_comm (hc.iterate_right r) A

theorem T_comm {g h : X → X} (hc : Function.Commute g h) (i j : ℕ) (A : Ch p X) :
    T g i (T h j A) = T h j (T g i A) := by
  by_cases hi : i = 0
  · rw [hi, T_zero, T_zero, T_apply_zero]
  by_cases ho : i % 2 = 1
  · have he (C : Ch p X) : T g i C = push g C - C := by simp [T, hi, ho]
    rw [he, he, T_sub, push_T hc]
  · have he (C : Ch p X) : T g i C = ∑ r ∈ Finset.range p, push (g^[r]) C := by
      simp [T, hi, ho]
    rw [he, he, T_range_sum]
    exact Finset.sum_congr rfl fun r _ => push_T (hc.iterate_left r) j A

private theorem telescope {g : X → X} (hg : ∀ x, (g^[p]) x = x) (A : Ch p X) :
    (∑ r ∈ Finset.range p, (push (g^[r+1]) A - push (g^[r]) A)) = 0 := by
  rw [Finset.sum_range_sub (fun r => push (g^[r]) A) p, show g^[p] = id from funext hg,
    Function.iterate_zero, sub_self]

theorem T_prev {g : X → X} (hg : ∀ x, (g^[p]) x = x) (i : ℕ) (A : Ch p X) :
    T g i (T g (i - 1) A) = 0 := by
  by_cases hi : i = 0
  · rw [hi, T_zero]
  by_cases h1 : i = 1
  · rw [h1, Nat.sub_self, T_zero, T_apply_zero]
  have hprev : i - 1 ≠ 0 := by omega
  by_cases ho : i % 2 = 1
  · have hp : (i - 1) % 2 ≠ 1 := by omega
    simp only [T, if_neg hi, if_neg hprev, if_pos ho, if_neg hp, push_range_sum,
      ← Finset.sum_sub_distrib, push_push, ← Function.iterate_succ']
    exact telescope hg A
  · have hp : (i - 1) % 2 = 1 := by omega
    simp only [T, if_neg hi, if_neg hprev, if_neg ho, if_pos hp, push_sub, push_push,
      ← Function.iterate_succ]
    exact telescope hg A

private theorem bd_scalar (c : ZMod p) (A : Ch p X) :
    bd (c • A) = c • bd A := by
  ext
  rfl

theorem bd_T (g : X → X) (i : ℕ) (A : Ch p X) :
    bd (T g i A) = T g i (bd A) := by
  unfold T
  split
  · ext
    rfl
  split
  · rw [bd_sub, bd_push]
  · apply LinearMap.ext
    intro c
    simp only [bd_apply, LinearMap.sum_apply, push_apply]
    exact Finset.sum_congr rfl fun r _ =>
      DFunLike.congr_fun (bd_push (g^[r]) A) c

/-- The edge difference kills the augmentation of a single point. -/
theorem T_one_bd_pt (g : X → X) (x : X) :
    T (p := p) g 1 (bd (pt x)) = 0 := by
  have hp : push g (pt (p := p) x) = pt (g x) := by
    ext
    simp
  change push g (bd (pt (p := p) x)) - bd (pt x) = 0
  rw [← bd_push, hp, bd_pt (g x) x, sub_self]

/-- All predecessor identities imply that the current prescribed boundary is a cycle. -/
theorem bd_B {g h : X → X} {A : ℕ → ℕ → Ch p X} {i j : ℕ} {x0 : X}
    (hg : ∀ x, (g^[p]) x = x) (hh : ∀ x, (h^[p]) x = x)
    (hc : Function.Commute g h) (hbase : A 0 0 = pt x0)
    (hb : ∀ a b, a ≤ i → b ≤ j → 0 < a + b → a + b < i + j →
      bd (A a b) = B g h A a b) :
    bd (B g h A i j) = 0 := by
  have b0 : B g h A 0 0 = 0 := by simp [B]
  have hg' : T g i (bd (A (i - 1) j)) = T g i (B g h A (i - 1) j) := by
    by_cases hi : i = 0
    · rw [hi, T_zero, T_zero]
    by_cases hz : i - 1 + j = 0
    · have he : i = 1 := by omega
      have hj : j = 0 := by omega
      rw [he, hj, Nat.sub_self, hbase, T_one_bd_pt, b0, T_apply_zero]
    rw [hb (i-1) j (by omega) le_rfl (by omega) (by omega)]
  have hh' : T h j (bd (A i (j - 1))) = T h j (B g h A i (j - 1)) := by
    by_cases hj : j = 0
    · rw [hj, T_zero, T_zero]
    by_cases hz : i + (j - 1) = 0
    · have he : j = 1 := by omega
      have hi : i = 0 := by omega
      rw [he, hi, Nat.sub_self, hbase, T_one_bd_pt, b0, T_apply_zero]
    rw [hb i (j-1) le_rfl (by omega) (by omega) (by omega)]
  rw [B, bd_add, bd_scalar, bd_T, bd_T, hg', hh', B, B,
    T_add, T_add, T_smul, T_smul, T_prev hg, T_prev hh,
    zero_add, smul_zero, add_zero, T_comm hc]
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.succ_sub_one, pow_succ, mul_neg_one, ← add_smul, add_neg_cancel, zero_smul]

end
end GrossCrossings.Directional.LensGridBoundary32
