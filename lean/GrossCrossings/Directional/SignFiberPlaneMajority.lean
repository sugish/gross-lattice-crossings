import GrossCrossings.Directional.SignFiberCRT
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Majority forces all inputs into a common span of short periods

We use the full sign cube, before identifying a sign and its negative.
The ambient space and the quotient map are arbitrary. No probabilistic
assumptions are used in this part of the argument.
-/

namespace GrossCrossings.Directional.SignFiberPlaneMajority

open Finset SignFiberCRT SignQuadruples

variable {ι G V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Change a single coordinate. -/
def toggle (i : ι) (σ : ι → Bool) : ι → Bool :=
  fun j => if j = i then !(σ j) else σ j

omit [Fintype ι] in
theorem toggle_twice (i : ι) : Function.Involutive (toggle i) := by
  intro σ
  funext j
  by_cases h : j = i <;> simp [toggle, h]

/-- A strict majority contains an edge in every direction. -/
theorem majority_edge (S : Finset (ι → Bool)) (hS : 2 ^ Fintype.card ι < 2 * S.card)
    (i : ι) : ∃ σ ∈ S, toggle i σ ∈ S := by
  have ht := card_image_of_injective S (toggle_twice i).injective
  have hu := card_union_add_card_inter S (S.image (toggle i))
  have hb := card_le_univ (S ∪ S.image (toggle i))
  rw [Fintype.card_fun, Fintype.card_bool] at hb
  have hi : 0 < (S ∩ S.image (toggle i)).card := by omega
  obtain ⟨τ, hτ⟩ := card_pos.mp hi
  obtain ⟨σ, hσ, rfl⟩ := mem_image.mp (mem_inter.mp hτ).2
  exact ⟨σ, hσ, (mem_inter.mp hτ).1⟩

theorem vertical_sub_toggle (t : G) (x : ι → G) (σ : ι → Bool) (i : ι) :
    vertical t x σ - vertical t x (toggle i σ) =
      if σ i then (2 : ℕ) • x i else -((2 : ℕ) • x i) := by
  rw [vertical, vertical, add_sub_add_left_eq_sub, ← sum_sub_distrib,
    sum_eq_single_of_mem i (mem_univ _)]
  · cases he : σ i <;> simp [toggle, sign, he, two_nsmul, sub_eq_add_neg]
  · intro j _ hj
    simp [toggle, hj]

omit [NormedSpace ℝ V] in
/-- The common translation cancels, so it need not be killed by two. -/
theorem doubled_lift (π : V →+ G) (t : G) (x : ι → G) {u : ℝ}
    (S : Finset (ι → Bool)) (hS : 2 ^ Fintype.card ι < 2 * S.card)
    (hhit : ∀ σ ∈ S, ∃ v : V, π v = vertical t x σ ∧ ‖v‖ ≤ u)
    (i : ι) : ∃ w : V, π w = (2 : ℕ) • x i ∧ ‖w‖ ≤ 2 * u := by
  obtain ⟨σ, hσ, hτ⟩ := majority_edge S hS i
  obtain ⟨v, hv, hv'⟩ := hhit σ hσ
  obtain ⟨v', hw, hw'⟩ := hhit _ hτ
  have h : π (v - v') = if σ i then (2 : ℕ) • x i else -((2 : ℕ) • x i) := by
    rw [map_sub, hv, hw, vertical_sub_toggle]
  have hnorm : ‖v - v'‖ ≤ 2 * u := by linarith only [norm_sub_le v v', hv', hw']
  split at h
  · exact ⟨_, h, hnorm⟩
  · exact ⟨-(v - v'), by rw [map_neg, h, neg_neg], by rw [norm_neg]; exact hnorm⟩

/-- Linear span of the periods of norm at most R. -/
def shortSpan (π : V →+ G) (R : ℝ) : Submodule ℝ V :=
  Submodule.span ℝ {v | π v = 0 ∧ ‖v‖ ≤ R}

/-- Each input of odd order has a representative in the same short span.
In dimension three, if the period lattice is unimodular and 2Pu < 1,
the determinant bound makes this a proper subspace. -/
theorem majority_span (π : V →+ G) (t : G) (x : ι → G) {u : ℝ}
    (S : Finset (ι → Bool)) (hS : 2 ^ Fintype.card ι < 2 * S.card)
    (hhit : ∀ σ ∈ S, ∃ v : V, π v = vertical t x σ ∧ ‖v‖ ≤ u)
    (p : ι → ℕ) (P : ℕ) (hP : ∀ i, p i ≤ P)
    (ho : ∀ i, Odd (p i)) (hx : ∀ i, p i • x i = 0) (i : ι) :
    ∃ v ∈ shortSpan π (2 * P * u), π v = x i := by
  obtain ⟨w, hw, hw'⟩ := doubled_lift π t x S hS hhit i
  have hk : π (p i • w) = 0 := by
    rw [map_nsmul, hw, smul_comm, hx, smul_zero]
  have hb : ‖p i • w‖ ≤ 2 * P * u := by
    refine norm_nsmul_le.trans ?_
    rw [show 2 * (P : ℝ) * u = P * (2 * u) by ring]
    exact mul_le_mul (Nat.cast_le.mpr (hP i)) hw' (norm_nonneg _) (by positivity)
  obtain ⟨n, hn⟩ := ho i
  have hp : (p i : ℝ) ≠ 0 := by exact_mod_cast (show p i ≠ 0 by omega)
  have hm : (p i : ℝ) • w ∈ shortSpan π (2 * P * u) := by
    rw [Nat.cast_smul_eq_nsmul]
    exact Submodule.subset_span ⟨hk, hb⟩
  have hw'' : w ∈ shortSpan π (2 * P * u) := by
    simpa only [inv_smul_smul₀ hp] using (shortSpan π (2 * P * u)).smul_mem (p i : ℝ)⁻¹ hm
  refine ⟨-(n • w), (shortSpan π _).neg_mem ((shortSpan π _).toAddSubmonoid.nsmul_mem hw'' n), ?_⟩
  rw [map_neg, map_nsmul, hw, ← mul_smul, Nat.mul_comm]
  have hz := hx i
  rw [hn, add_smul, one_smul] at hz
  exact neg_eq_iff_add_eq_zero.mpr hz

end GrossCrossings.Directional.SignFiberPlaneMajority
