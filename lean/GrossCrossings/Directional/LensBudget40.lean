import GrossCrossings.Directional.LensSupport38
import GrossCrossings.Directional.LensLocalData40
import Mathlib.Algebra.BigOperators.Fin

/-! The list budget for the filtration controls exactly the finite sums
used by the local product. Here n counts real dimensions, so n = 2*P
for the individual complex bundles of rank P. -/

namespace GrossCrossings.Directional.LensBudget40

open LensSupport38

variable {Q n w : ℕ} {Z : Type*}

/-- Read all three inequalities of a list budget as finite sums. -/
theorem budget_iff (a : Fin (2*Q-1) → ℕ × ℕ) :
    Budget Q n w (List.ofFn a) ↔
      (∑ i, (a i).1) < Q*n ∧ (∑ i, (a i).2) < Q*n ∧
      (∑ i, ((a i).1 + (a i).2)) ≤ (2*Q-1)*n+w := by
  simp only [Budget, List.map_ofFn, Fin.sum_ofFn, Function.comp_apply, Finset.sum_add_distrib]

theorem bound (dims : Z → Fin (2*Q-1) → ℕ × ℕ)
    (budget : ∀ z, Budget Q n w (List.ofFn (dims z))) (z : Z) :
    (∑ i, ((dims z i).1 + (dims z i).2)) ≤ (2*Q-1)*n+w :=
  ((budget_iff _).mp (budget z)).2.2

/-- A fixed tuple permits the extra dimension used by a diagonal homotopy. -/
theorem constant_of_bound {t : ℕ} (dim : Fin t → Z → ℕ) (n w : ℕ)
    (hb : ∀ z, ∑ i, dim i z ≤ t*n+w+1) (z : Z) (j : Fin t) :
    (∑ i, dim i z) + (fun _ : Fin t => n) j ≤ n+w+1 + ∑ _i : Fin t, n := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  have := hb z
  omega

/-- The dimension field of Conditions when all lower thresholds equal n. -/
theorem fixed (dims : Z → Fin (2*Q-1) → ℕ × ℕ)
    (budget : ∀ z, Budget Q n w (List.ofFn (dims z))) (z : Z) (j : Fin (2*Q-1)) :
    (∑ i, ((dims z i).1 + (dims z i).2)) + (fun _ : Fin (2*Q-1) => n) j ≤
      n+w+1 + ∑ _i : Fin (2*Q-1), n :=
  constant_of_bound (fun i x => (dims x i).1 + (dims x i).2) n w
    (fun x => Nat.le_succ_of_le (bound dims budget x)) z j

/-- The same budget allows the variable slot j to start at n-1. -/
theorem one (dims : Z → Fin (2*Q-1) → ℕ × ℕ)
    (budget : ∀ z, Budget Q n w (List.ofFn (dims z))) (j : Fin (2*Q-1))
    (z : Z) (k : Fin (2*Q-1)) :
    (∑ i, ((dims z i).1 + (dims z i).2)) + (if k = j then n-1 else n) ≤
      n+w+1 + ∑ i : Fin (2*Q-1), if i = j then n-1 else n :=
  LensLocalData40.one_budget (fun i x => (dims x i).1 + (dims x i).2) n w j
    (bound dims budget) z k

#print axioms budget_iff
#print axioms bound
#print axioms fixed
#print axioms one

end GrossCrossings.Directional.LensBudget40
