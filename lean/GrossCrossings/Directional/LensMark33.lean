import GrossCrossings.Directional.LensRep33
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.EquivFin

/-!
# Matching the weights of scalar character sums

The coefficient at r is the number of indices with weight r.
A bijection on each fiber therefore matches all weights simultaneously.
-/

namespace GrossCrossings.Directional.LensRep33

open Polynomial

theorem mark_coeff {I : Type} [Fintype I] (a : I → ℕ) (r : ℕ) :
    (mark a).coeff r = (Fintype.card {i // a i = r} : ℤ) := by
  rw [mark, finsetSum_coeff, Fintype.card_subtype, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [coeff_X_pow, (eq_comm : r = a i ↔ a i = r)]

theorem equiv_of_mark {I J : Type} [Fintype I] [Fintype J] (a : I → ℕ) (b : J → ℕ)
    (h : mark a = mark b) : ∃ e : I ≃ J, ∀ i, a i = b (e i) := by
  have hc (r : ℕ) : Fintype.card {i // a i = r} = Fintype.card {j // b j = r} := by
    apply Nat.cast_injective (R := ℤ)
    rw [← mark_coeff a r, ← mark_coeff b r, h]
  let e (r : ℕ) : {i // a i = r} ≃ {j // b j = r} := Fintype.equivOfCardEq (hc r)
  exact ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

theorem mark_const (p r : ℕ) :
    mark (fun _ : Fin p => r) = (p : ℤ[X]) * X ^ r := by
  simp [mark, nsmul_eq_mul]

#print axioms mark_coeff
#print axioms equiv_of_mark
#print axioms mark_const

end GrossCrossings.Directional.LensRep33
