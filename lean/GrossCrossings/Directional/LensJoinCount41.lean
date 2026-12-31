import GrossCrossings.Directional.LensJoinDim41
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Prod

/-! Two colors for each surviving complex coordinate of the cyclic join. -/

namespace GrossCrossings.Directional.LensJoinCount41

/-- The tail is counted by its own coordinate pairs, including when k ≥ q. -/
theorem card_tail (q k : ℕ) :
    (Finset.univ.filter (fun i : Fin (q*2) =>
      k ≤ (finProdFinEquiv.symm i : Fin q × Fin 2).1.val)).card = 2*(q-k) := by
  let f (z : Fin (q-k) × Fin 2) : Fin (q*2) :=
    finProdFinEquiv ((⟨k + z.1.val, by omega⟩ : Fin q), z.2)
  have hc : (Finset.univ : Finset (Fin (q-k) × Fin 2)).card = 2*(q-k) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  rw [← hc]
  symm
  refine Finset.card_bij (fun z _ => f z) ?_ ?_ ?_
  · intro z _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [f, Equiv.symm_apply_apply]
    exact Nat.le_add_right _ _
  · intro z _ y _ h
    have he := (finProdFinEquiv : Fin q × Fin 2 ≃ Fin (q*2)).injective h
    have hs := congrArg Prod.snd he
    exact Prod.ext (Fin.ext (Nat.add_left_cancel (congrArg (fun u => u.1.val) he))) hs
  · intro i hi
    have hk := (Finset.mem_filter.mp hi).2
    let r := (finProdFinEquiv.symm i : Fin q × Fin 2)
    change k ≤ r.1.val at hk
    refine ⟨(⟨r.1.val-k, by omega⟩,r.2), Finset.mem_univ _, ?_⟩
    apply (finProdFinEquiv : Fin q × Fin 2 ≃ Fin (q*2)).symm.injective
    simp only [f, Equiv.symm_apply_apply]
    exact Prod.ext (Fin.ext (Nat.add_sub_of_le hk)) rfl

/-- Each of the first k coordinate pairs of colors is absent. -/
theorem dim_add_one_le {q k : ℕ} {G : Type*} [Fintype G] {w : Fin (q*2) → G → ℝ}
    (hv : LensWeightJoin41.Valid w)
    (hz : ∀ i : Fin (q*2), (finProdFinEquiv.symm i : Fin q × Fin 2).1.val < k →
      ∀ g, w i g = 0) :
    LensJoinDim41.dim w + 1 ≤ 2*(q-k) := by
  rw [← card_tail q k]
  apply LensJoinDim41.dim_add_one_le hv
  intro i hi
  apply hz i
  exact lt_of_not_ge fun hk => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)

#print axioms card_tail
#print axioms dim_add_one_le

end GrossCrossings.Directional.LensJoinCount41
