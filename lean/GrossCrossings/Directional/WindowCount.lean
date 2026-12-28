import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Multiplicity of oriented bases on a fixed set of independent lines

Permute the columns and independently choose the positive (true) or negative
(false) sign in each position. For positive dimension, reversing a single sign
pairs the two orientations. The counts here concern signed permutations.
Identifying these with the short bases requires a separate geometric argument.
-/

namespace GrossCrossings.Directional.WindowCount

noncomputable section

variable {n : ℕ}

/-- The permutation sends each new position to the original column index. -/
abbrev Choices (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Bool)

/-- Determinant ratio of the ordered signed columns to the original basis. -/
def orientation (p : Equiv.Perm (Fin n)) (s : Fin n → Bool) : ℝ :=
  ((Equiv.Perm.sign p : ℤ) : ℝ) * ∏ j, if s j then (1 : ℝ) else -1

theorem orientation_cases (p : Equiv.Perm (Fin n)) (s : Fin n → Bool) :
    orientation p s = 1 ∨ orientation p s = -1 := by
  have hs : (∏ j, if s j then (1 : ℝ) else -1) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun j _ => by split <;> norm_num
  have hp : (((Equiv.Perm.sign p : ℤ) : ℝ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]
  have h : (orientation p s - 1) * (orientation p s - -1) = 0 := by
    have he : (orientation p s) ^ 2 = 1 := by rw [orientation, mul_pow, hp, hs, one_mul]
    nlinarith
  simpa only [sub_eq_zero] using mul_eq_zero.mp h

def flipSign (i : Fin n) (s : Fin n → Bool) : Fin n → Bool :=
  fun j => if j = i then !(s j) else s j

theorem flip_twice (i : Fin n) (s : Fin n → Bool) : flipSign i (flipSign i s) = s := by
  funext j
  by_cases h : j = i <;> simp [flipSign, h]

theorem flip_orientation (i : Fin n) (p : Equiv.Perm (Fin n)) (s : Fin n → Bool) :
    orientation p (flipSign i s) = -orientation p s := by
  have hf (j : Fin n) : (if flipSign i s j then (1 : ℝ) else -1) =
      (if j = i then (-1 : ℝ) else 1) * (if s j then (1 : ℝ) else -1) := by
    by_cases h : j = i
    · subst j
      cases hs : s i <;> simp [flipSign, hs]
    · simp [flipSign, h]
  unfold orientation
  simp_rw [hf]
  rw [Finset.prod_mul_distrib]
  simp

/-- A fixed-point-free sign change in any designated position. -/
def flip (i : Fin n) : Choices n ≃ Choices n where
  toFun u := (u.1, flipSign i u.2)
  invFun u := (u.1, flipSign i u.2)
  left_inv u := by simp [flip_twice]
  right_inv u := by simp [flip_twice]

theorem balanced (i : Fin n) :
    Fintype.card {u : Choices n // orientation u.1 u.2 = 1} =
      Fintype.card {u : Choices n // orientation u.1 u.2 = -1} := by
  refine Fintype.card_congr (Equiv.subtypeEquiv (flip i) ?_)
  intro u
  change orientation u.1 u.2 = 1 ↔ orientation u.1 (flipSign i u.2) = -1
  rw [flip_orientation, neg_inj]

theorem total (n : ℕ) : Fintype.card (Choices n) = 2 ^ n * n.factorial := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, mul_comm]

theorem positive (n : ℕ) (hn : 0 < n) :
    Fintype.card {u : Choices n // orientation u.1 u.2 = 1} = 2 ^ (n - 1) * n.factorial := by
  have hc : Fintype.card {u : Choices n // ¬orientation u.1 u.2 = 1} =
      Fintype.card {u : Choices n // orientation u.1 u.2 = -1} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight ?_)
    intro u
    rcases orientation_cases u.1 u.2 with h | h <;> norm_num [h]
  have h := Fintype.card_congr (Equiv.sumCompl (fun u : Choices n => orientation u.1 u.2 = 1))
  rw [Fintype.card_sum, hc, ← balanced ⟨0, hn⟩, total] at h
  have hpow : 2 ^ n * n.factorial = 2 * (2 ^ (n - 1) * n.factorial) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
  rw [hpow] at h
  omega

theorem negative (n : ℕ) (hn : 0 < n) :
    Fintype.card {u : Choices n // orientation u.1 u.2 = -1} = 2 ^ (n - 1) * n.factorial := by
  rw [← balanced ⟨0, hn⟩, positive n hn]

end

end GrossCrossings.Directional.WindowCount
