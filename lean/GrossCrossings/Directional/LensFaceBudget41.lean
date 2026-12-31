import GrossCrossings.Directional.LensJoinModel41
import GrossCrossings.Directional.LensDiagonal41
import GrossCrossings.Directional.LensSpherical41

/-! # A concrete diagonal on every residual face union -/

noncomputable section
namespace GrossCrossings.Directional.LensFaceBudget41

open LensSphere31 LensZero38 LensSpherical41 LensJoinModel41 LensDiagonal41
open LensJoinDim41 LensResidualVector38 LensSupport38 LensLayout41

variable {p q t r b : ℕ} [NeZero p] [Fintype (C p)] [DecidableEq (C p)] [Nontrivial (C p)]

def outputs (p q r t : ℕ) [NeZero p] [Fintype (C p)] [DecidableEq (C p)] [Nontrivial (C p)]
    (ho : Odd p) : Outputs (q*2) t (stable p q r) where
  atSlot i z := (diag t (seed p z.val.1) i,diag t (seed p z.val.2) i)
  cont i :=
    (continuous_diag ((continuous_seed p ho).comp continuous_subtype_val.fst) i).prodMk
      (continuous_diag ((continuous_seed p ho).comp continuous_subtype_val.snd) i)
  good i z :=
    ⟨valid_diag (valid_seed p ho z.val.1) i, valid_diag (valid_seed p ho z.val.2) i⟩
  equiv a b z i :=
    ⟨diag_equiv (w' := seed p (a • z.val.1)) (w := seed p z.val.1)
      (Equiv.mulLeft a) (seed_smul p a z.val.1) i,
     diag_equiv (w' := seed p (b • z.val.2)) (w := seed p z.val.2)
      (Equiv.mulLeft b) (seed_smul p b z.val.2) i⟩

theorem one_side (ho : Odd p) (x : S q) (t : ℕ) :
    (∑ i, dim (diag t (seed p x) i)) + 1 ≤ 2*(q-first x) :=
  (Nat.succ_le_succ (sum_dim t (valid_seed p ho x))).trans (seed_dim p ho x)

theorem initial (hp : p.Prime) (ho : Odd p) (hb : 1 ≤ b) :
    let c := b*(p-1)
    let Q := p^(2*c)
    let P := p^b
    let q := p^(2*c+b)
    ∀ z : ↥(region q (P-c)),
      dim (seed p z.val.1) + dim (seed p z.val.2) ≤ (2*Q-1)*(2*P)+(2*c-2) := by
  intro c Q P q z
  have h := dimension hp hb z.val.1 z.val.2 z.property
  have hx := seed_dim p ho z.val.1
  have hy := seed_dim p ho z.val.2
  rw [← mul_assoc, mul_comm (2*Q-1) 2, mul_assoc]
  dsimp [c,Q,P,q] at *
  omega

theorem budget (hp : p.Prime) (ho : Odd p) (hb : 1 ≤ b) :
    let c := b*(p-1)
    let Q := p^(2*c)
    let P := p^b
    let q := p^(2*c+b)
    ∀ z : ↥(region q (P-c)), Budget Q (2*P) (2*c-2)
      (List.ofFn ((outputs p q (P-c) (2*Q-1) ho).dims z)) := by
  intro c Q P q z
  apply (LensBudget40.budget_iff _).mpr
  have he : Q*(2*P) = 2*q := by
    dsimp [q,Q,P]
    rw [pow_add, mul_left_comm]
  refine ⟨?_,?_,?_⟩
  · rw [he]
    exact lt_of_lt_of_le (one_side ho z.val.1 (2*Q-1))
      (Nat.mul_le_mul_left 2 (Nat.sub_le _ _))
  · rw [he]
    exact lt_of_lt_of_le (one_side ho z.val.2 (2*Q-1))
      (Nat.mul_le_mul_left 2 (Nat.sub_le _ _))
  · rw [Finset.sum_add_distrib]
    exact (Nat.add_le_add (sum_dim (2*Q-1) (valid_seed p ho z.val.1))
      (sum_dim (2*Q-1) (valid_seed p ho z.val.2))).trans (initial hp ho hb z)

def layout (hp : p.Prime) (ho : Odd p) (hb : 1 ≤ b) :
    let c := b*(p-1)
    Layout p b (2*c) (2*c-2) (p^(2*c+b)) := by
  intro c
  let O := outputs p (p^(2*c+b)) (p^b-c) (2*p^(2*c)-1) ho
  exact {
    dims := O.dims
    closed := fun i k => LensJoinSublevel41.isClosed_add_dim_le (O.cont i).fst (O.cont i).snd k
    fixed := fun u v z i => (O.equiv u v z i).ht_eq
    budget := budget hp ho hb }

#print axioms outputs
#print axioms initial
#print axioms budget
#print axioms layout
end GrossCrossings.Directional.LensFaceBudget41
