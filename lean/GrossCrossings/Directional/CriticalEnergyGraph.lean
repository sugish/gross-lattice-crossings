import GrossCrossings.Directional.CriticalEnergyTransfer
import Mathlib.Tactic.Linarith

/-!
# Mass of the signed permutation graphs

A union of graphs counts a pair only once, even at a point with a
nontrivial stabilizer. The support may be an arbitrary finite box cut.
-/

namespace GrossCrossings.Directional.CriticalEnergy

open Finset

theorem signedGraph_refl (r : Label) : signedGraph r r := by
  exact ⟨false, false, false, by simp [change, sign]⟩

theorem signedGraph_symm {r t : Label} (h : signedGraph r t) : signedGraph t r := by
  obtain ⟨swap, s, u, rfl⟩ := h
  refine ⟨swap, if swap then u else s, if swap then s else u, ?_⟩
  cases swap <;> cases s <;> cases u <;> simp [change, sign]

open Classical in
theorem signedGraph_degree (S : Finset Label) (r : Label) :
    (S.filter (signedGraph r)).card ≤ 8 := by
  let T := (univ : Finset (Bool × Bool × Bool))
  let f (a : Bool × Bool × Bool) := change r a.1 a.2.1 a.2.2
  have hs : S.filter (signedGraph r) ⊆ T.image f := by
    intro t ht
    obtain ⟨swap, s, u, h⟩ := (mem_filter.mp ht).2
    exact mem_image.mpr ⟨(swap, s, u), mem_univ _, h.symm⟩
  have hc : T.card = 8 := by simp [T, Fintype.card_prod]
  exact (card_le_card hs).trans (card_image_le.trans hc.le)

/-- Finite form of the two constants in (2). -/
theorem signed_graph_mass (S : Finset Label) (w : Label → ℝ)
    (hw : ∀ r ∈ S, 0 ≤ w r) :
    (∑ r ∈ S, w r ^ 2) ≤ graphMass S w signedGraph ∧
      graphMass S w signedGraph ≤ 8 * ∑ r ∈ S, w r ^ 2 := by
  classical
  unfold graphMass
  constructor
  · refine sum_le_sum fun r hr => ?_
    have h := single_le_sum (f := fun t => if signedGraph r t then w r * w t else 0)
      (s := S) (fun t ht => by
        split
        · exact mul_nonneg (hw r hr) (hw t ht)
        · exact le_rfl) hr
    rwa [if_pos (signedGraph_refl r), ← sq] at h
  · have hrow : (∑ r ∈ S, ∑ t ∈ S, if signedGraph r t then w r ^ 2 else 0) ≤
        8 * ∑ r ∈ S, w r ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun r _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast signedGraph_degree S r
    have hcol : (∑ r ∈ S, ∑ t ∈ S, if signedGraph r t then w t ^ 2 else 0) ≤
        8 * ∑ r ∈ S, w r ^ 2 := by
      rw [sum_comm]
      apply le_trans _ hrow
      refine sum_le_sum fun t _ => sum_le_sum fun r _ => ?_
      have he : signedGraph r t ↔ signedGraph t r := ⟨signedGraph_symm, signedGraph_symm⟩
      exact le_of_eq (if_congr he rfl rfl)
    apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 by norm_num)).mp
    rw [two_mul, two_mul]
    apply le_trans _ (add_le_add hrow hcol)
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    split
    · nlinarith [sq_nonneg (w r - w t)]
    · exact le_rfl

end GrossCrossings.Directional.CriticalEnergy
