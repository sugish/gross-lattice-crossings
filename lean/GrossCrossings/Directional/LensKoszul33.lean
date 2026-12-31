import GrossCrossings.Directional.LensClifford33
import GrossCrossings.Directional.LensSum33
import Mathlib.Tactic.Ring

/-! The Koszul construction for the difference of two sums of scalar characters. -/

namespace GrossCrossings.Directional.LensKoszul33

open LensSphere31 LensRep33 LensClifford33
open Polynomial (X)

variable {p : ℕ}

private theorem energy (x : S p) :
    ∑ i : Fin p, (‖(x : E p) i‖ : ℂ) ^ 2 = 1 := by
  have hx : ‖(x : E p)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  rw [← Complex.ofReal_one]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq,
    hx, one_pow]

private theorem mark_step {I J : Type} [Fintype I] [Fintype J] (a : I → ℕ) (b : J → ℕ) :
    mark (Sum.elim b (fun i => a i + 1)) - mark (Sum.elim a (fun j => b j + 1)) =
      (mark b - mark a) * (1 - X) := by
  rw [mark_sum, mark_sum, mark_shift, mark_shift]
  ring

private theorem mark_end (ho : Odd p) : -((1 - X : Polynomial ℤ) ^ p) = (X - 1) ^ p := by
  rw [← neg_sub X 1, ho.neg_pow, neg_neg]

variable [NeZero p]

/-- After adjoining a set of coordinates, the composites are multiplication
by its energy, and the mark difference depends only on its cardinality. -/
private theorem stage (s : Finset (Fin p)) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (a : I → ℕ) (b : J → ℕ),
      Pair p a b (fun x => ∑ i ∈ s, (‖(x : E p) i‖ : ℂ) ^ 2) ∧
        mark b - mark a = -((1 - X) ^ s.card) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Fin 1, Fin 0, inferInstance, inferInstance, fun _ => 0, fun _ => 0, ?_, ?_⟩
    · refine ⟨fun _ => 0, fun _ => 0, continuous_const, continuous_const, ?_, ?_, ?_, ?_⟩
      · intro w x v
        funext i
        simp [act]
      · intro w x v
        funext i
        simp [act]
      · intro x v
        simp
      · intro x v
        simp
    · simp [mark]
  | @insert i s hi ih =>
    obtain ⟨I, J, hI, hJ, a, b, hpair, hm⟩ := ih
    refine ⟨I ⊕ J, J ⊕ I, inferInstance, inferInstance, twist a b, twist b a, ?_, ?_⟩
    · simpa only [Finset.sum_insert hi, add_comm] using step hpair i
    · unfold twist
      rw [mark_step, hm, Finset.card_insert_of_notMem hi, pow_succ, neg_mul]

/-- On the whole sphere the two maps are inverses, giving the Koszul relation. -/
theorem koszul (ho : Odd p) : Realizes p ((X - 1) ^ p) := by
  obtain ⟨I, J, hI, hJ, a, b, hpair, hm⟩ := stage (p := p) Finset.univ
  refine ⟨I, J, hI, hJ, a, b, ?_, ?_⟩
  · obtain ⟨U, V, hU, _, hu, _, hVU, hUV⟩ := hpair
    let F (x : S p) : (I → ℂ) ≃ₗ[ℂ] (J → ℂ) :=
      { toFun := U x
        map_add' := map_add (U x)
        map_smul' := map_smul (U x)
        invFun := V x
        left_inv := fun v => by simpa only [energy, one_smul] using hVU x v
        right_inv := fun v => by simpa only [energy, one_smul] using hUV x v }
    exact ⟨F, hU, hu⟩
  · rw [hm, Finset.card_univ, Fintype.card_fin, mark_end ho]

#print axioms koszul

end GrossCrossings.Directional.LensKoszul33
