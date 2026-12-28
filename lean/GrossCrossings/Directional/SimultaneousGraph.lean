import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two stars with a common extra direction

At the critical form of the two-by-m complete bipartite graph, classify
*all* integer vectors of squared length at most one. We clear the
denominator m+1. A sign is retained in this file.
-/

namespace GrossCrossings.Directional.SimultaneousGraph

variable {m : ℕ}

/-- Numerator of the squared length. The distinguished coordinate is a. -/
def energy (a : ℤ) (v : Fin m → ℤ) : ℤ :=
  (2 * a + ∑ i, v i) ^ 2 + (m : ℤ) * ∑ i, v i ^ 2

/-- A signed branch of one of the two stars, with no other nonzero leaf. -/
def Branch (a : ℤ) (v : Fin m → ℤ) : Prop :=
  ∃ i, (∀ j, j ≠ i → v j = 0) ∧
    ((v i = 1 ∧ (a = 0 ∨ a = -1)) ∨ (v i = -1 ∧ (a = 0 ∨ a = 1)))

private theorem leaf_budget (hm : 3 ≤ m) {a : ℤ} {v : Fin m → ℤ}
    (h : energy a v ≤ m + (1 : ℤ)) : (∑ i, v i ^ 2) ≤ 1 := by
  have hm' : 3 ≤ (m : ℤ) := by exact_mod_cast hm
  unfold energy at h
  by_contra! h'
  have hh : 2 ≤ ∑ i, v i ^ 2 := by omega
  nlinarith only [sq_nonneg (2 * a + ∑ i, v i), h, hm',
    mul_le_mul_of_nonneg_left hh (show (0:ℤ) ≤ m by omega)]

private theorem one_leaf {v : Fin m → ℤ} (hv : (∑ i, v i ^ 2) ≤ 1)
    {i : Fin m} (hi : v i ≠ 0) :
    v i ^ 2 = 1 ∧ ∀ j, j ≠ i → v j = 0 := by
  have pos : 0 < v i ^ 2 := sq_pos_of_ne_zero hi
  have hl : v i ^ 2 ≤ ∑ k, v k ^ 2 :=
    Finset.single_le_sum (f := fun k => v k ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  refine ⟨by omega, fun j hji => ?_⟩
  have hpair : v i ^ 2 + v j ^ 2 ≤ ∑ k, v k ^ 2 := by
    calc
      _ = ∑ k ∈ ({i, j} : Finset _), v k ^ 2 := by simp [hji.symm]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
  by_contra hj
  have : 0 < v j ^ 2 := sq_pos_of_ne_zero hj
  omega

private theorem reduce_energy (a : ℤ) (v : Fin m → ℤ) (i : Fin m)
    (hi : ∀ j, j ≠ i → v j = 0) :
    energy a v = (2 * a + v i) ^ 2 + (m : ℤ) * v i ^ 2 := by
  have h1 : ∑ j, v j = v i :=
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ h => hi j h)
  have h2 : ∑ j, v j ^ 2 = v i ^ 2 :=
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ h => by simp [hi j h])
  rw [energy, h1, h2]

theorem branch_contact {a : ℤ} {v : Fin m → ℤ} (h : Branch a v) :
    energy a v = m + (1 : ℤ) := by
  obtain ⟨i, hi, hs⟩ := h
  rw [reduce_energy a v i hi]
  rcases hs with ⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩ <;> rw [h] <;> ring

/-- All short vectors for every m ≥ 3, including axial multiples and zero. -/
theorem short_iff (hm : 3 ≤ m) (a : ℤ) (v : Fin m → ℤ) :
    energy a v ≤ m + (1 : ℤ) ↔
      ((∀ j, v j = 0) ∧ (2 * a) ^ 2 ≤ m + (1 : ℤ)) ∨ Branch a v := by
  constructor
  · intro h
    by_cases hz : ∀ j, v j = 0
    · exact Or.inl ⟨hz, by simpa [energy, hz] using h⟩
    push Not at hz
    obtain ⟨i, hi⟩ := hz
    obtain ⟨hs, hrest⟩ := one_leaf (leaf_budget hm h) hi
    rw [reduce_energy a v i hrest, hs, mul_one] at h
    have h1 : v i = 1 ∨ v i = -1 := by
      have : (v i - 1) * (v i + 1) = 0 := by nlinarith only [hs]
      rcases mul_eq_zero.mp this with h' | h' <;> omega
    have h2 : -1 ≤ 2 * a + v i ∧ 2 * a + v i ≤ 1 := by
      constructor <;> nlinarith [h]
    exact Or.inr ⟨i, hrest, by omega⟩
  · rintro (⟨hz, h⟩ | hb)
    · simpa [energy, hz] using h
    · exact (branch_contact hb).le

/-- In dimensions four and five the only permitted axial coefficients are 0, ±1. -/
theorem short_four_five (hm : m = 3 ∨ m = 4) (a : ℤ) (v : Fin m → ℤ) :
    energy a v ≤ m + (1 : ℤ) ↔
      ((∀ j, v j = 0) ∧ (a = 0 ∨ a = 1 ∨ a = -1)) ∨ Branch a v := by
  have hsq : (2 * a) ^ 2 ≤ m + (1 : ℤ) ↔ a = 0 ∨ a = 1 ∨ a = -1 := by
    constructor
    · intro h
      have hu : (m : ℤ) ≤ 4 := by omega
      by_contra hn
      have : a ≤ -2 ∨ 2 ≤ a := by omega
      rcases this with h' | h' <;> nlinarith
    · rintro (rfl | rfl | rfl) <;> norm_num <;> omega
  rw [short_iff (by omega), hsq]

theorem extra_four :
    energy 1 (fun _ : Fin 3 => 0) = 4 := by norm_num [energy]

theorem extra_five :
    energy 1 (fun _ : Fin 4 => 0) = 4 ∧
    energy 1 (fun _ : Fin 4 => 0) < 5 := by norm_num [energy]

/-- The two signed subset coefficients, and the resulting net coefficients. -/
def signedPair (m : ℕ) : ℤ × ℤ :=
  ((-1) ^ m - (-2) ^ m, (-2) ^ m)

theorem net_four : (signedPair 3).1 * 2 + (signedPair 3).2 = (3 : ℤ) * 2 := by
  norm_num [signedPair]

theorem net_five : (signedPair 4).1 + (signedPair 4).2 = 1 := by
  norm_num [signedPair]

end GrossCrossings.Directional.SimultaneousGraph
