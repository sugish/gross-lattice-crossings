import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CRT translations and orthogonality for the box sieve

We absorb the Möbius sign into each prime weight. Thus an allowed
residue contributes a positive weight, and an excluded residue −1.
The sample consists of six integer coordinates.
-/

namespace GrossCrossings.Directional.Arrival
open Finset
noncomputable section

abbrev Loc (p : ℕ) := Fin 6 → ZMod p
abbrev Choices (s : Finset ℕ) := (p : s) → Loc p.val
def OddPrime (p : ℕ) : Prop := Nat.Prime p ∧ p ≠ 2

structure Rule where
  w : ∀ p, Loc p → ℝ
  r : ℕ → ℝ
  bound : ∀ p, OddPrime p → ∀ x, |w p x| ≤ 1
  rbound : ∀ p, OddPrime p → 0 ≤ r p ∧ r p ≤ 1
  first : ∀ (p : ℕ) [NeZero p], OddPrime p → ∑ x, w p x = 0
  second : ∀ (p : ℕ) [NeZero p], OddPrime p →
    ∑ x, w p x * w p x = (Fintype.card (Loc p) : ℝ) * r p

theorem crt_translate {s : Finset ℕ} (hs : ∀ p ∈ s, OddPrime p) (z : Choices s) :
    ∃ t : Fin 6 → ℕ, (∀ i, t i < ∏ p ∈ s, p) ∧
      ∀ (p : s) (i : Fin 6), (t i : ZMod p.val) = z p i := by
  classical
  have hc : Pairwise (fun p q : s => p.val.Coprime q.val) := by
    intro p q h
    exact (Nat.coprime_primes (hs p p.property).1 (hs q q.property).1).mpr
      (fun e => h (Subtype.ext e))
  let m := ∏ p : s, p.val
  let E := ZMod.prodEquivPi (fun p : s => p.val) hc
  have hm : m = ∏ p ∈ s, p := Finset.prod_attach s (fun p => p)
  have hm' : 0 < m := Finset.prod_pos (fun p _ => (hs p p.property).1.pos)
  let : NeZero m := ⟨hm'.ne'⟩
  let v (i : Fin 6) : ZMod m := E.symm (fun p => z p i)
  refine ⟨fun i => (v i).val, fun i => (ZMod.val_lt (v i)).trans_eq hm, ?_⟩
  intro p i
  have h : E ((v i).val : ZMod m) = (fun p => z p i) := by
    rw [ZMod.natCast_zmod_val]
    exact E.apply_symm_apply _
  rw [map_natCast] at h
  exact congrFun h p

namespace Rule

def term (T : Rule) (d : Finset ℕ) (x : Fin 6 → ℕ) : ℝ :=
  ∏ p ∈ d, T.w p (fun i => (x i : ZMod p))

def mass (T : Rule) (d : Finset ℕ) : ℝ := ∏ p ∈ d, T.r p

def factor (T : Rule) (d e : Finset ℕ) (p : ℕ) (x : Loc p) : ℝ :=
  (if p ∈ d then T.w p x else 1) * (if p ∈ e then T.w p x else 1)

def shifted (T : Rule) (d e : Finset ℕ) (z : Choices (d ∪ e)) (x : Fin 6 → ℕ) : ℝ :=
  ∏ p : ↥(d ∪ e), T.factor d e p (fun i => (x i : ZMod p.val) - z p i)

theorem shifted_nonneg (T : Rule) {d e : Finset ℕ}
    (hs : ∀ p ∈ d ∪ e, OddPrime p) (z : Choices (d ∪ e)) (x : Fin 6 → ℕ) :
    0 ≤ 1 + T.shifted d e z x := by
  have h : |T.shifted d e z x| ≤ 1 := by
    unfold shifted
    rw [Finset.abs_prod]
    apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
    intro p _
    have h' := T.bound p (hs p p.property) (fun i => (x i : ZMod p.val) - z p i)
    rw [factor, abs_mul]
    apply mul_le_one₀ _ (abs_nonneg _) _ <;> split <;> first | exact h' | simp
  linarith only [(abs_le.mp h).1]

theorem mass_bounds (T : Rule) {d : Finset ℕ} (hd : ∀ p ∈ d, OddPrime p) :
    0 ≤ T.mass d ∧ T.mass d ≤ 1 := by
  have hn := fun p hp => (T.rbound p (hd p hp)).1
  exact ⟨Finset.prod_nonneg hn, Finset.prod_le_one hn fun p hp => (T.rbound p (hd p hp)).2⟩

private theorem extend_prod (d s : Finset ℕ) (h : d ⊆ s) (v : ℕ → ℝ) :
    (∏ p ∈ s, if p ∈ d then v p else 1) = ∏ p ∈ d, v p := by
  rw [← Finset.prod_subset h (f := fun p => if p ∈ d then v p else 1)
    (fun _ _ hp => if_neg hp), Finset.prod_extend_by_one]

theorem shifted_eq (T : Rule) (d e : Finset ℕ) (z : Choices (d ∪ e))
    (t : Fin 6 → ℕ) (ht : ∀ (p : ↥(d ∪ e)) (i : Fin 6), (t i : ZMod p.val) = z p i)
    (x : Fin 6 → ℕ) :
    T.shifted d e z (x+t) = T.term d x * T.term e x := by
  unfold shifted
  simp only [Pi.add_apply, Nat.cast_add, ht, add_sub_cancel_right]
  have h := Finset.prod_attach (d ∪ e)
    (fun p => T.factor d e p (fun i => (x i : ZMod p)))
  change (∏ p ∈ (d ∪ e).attach, T.factor d e p.val (fun i => (x i : ZMod p.val))) = _
  rw [h]
  unfold factor term
  rw [prod_mul_distrib, extend_prod d _ subset_union_left, extend_prod e _ subset_union_right]

private theorem factor_sum (T : Rule) (d e : Finset ℕ) (p : ℕ) [NeZero p]
    (hp : OddPrime p) (hu : p ∈ d ∪ e) (a : Loc p) :
    (∑ z : Loc p, T.factor d e p (a-z)) =
      (Fintype.card (Loc p) : ℝ) * (if p ∈ d ∩ e then T.r p else 0) := by
  have h := (Equiv.subLeft a).sum_comp (T.factor d e p)
  change (∑ z : Loc p, T.factor d e p (a-z)) = ∑ z, T.factor d e p z at h
  rw [h]
  by_cases hd : p ∈ d
  · by_cases he : p ∈ e
    · simpa [factor, hd, he] using T.second p hp
    · simp [factor, hd, he, T.first p hp]
  · have he := (mem_union.mp hu).resolve_left hd
    simp [factor, hd, he, T.first p hp]

private theorem overlap (T : Rule) (d e : Finset ℕ) :
    (∏ p ∈ d ∪ e, if p ∈ d ∩ e then T.r p else 0) =
      if d = e then T.mass d else 0 := by
  by_cases h : d = e
  · subst e
    rw [union_idempotent, inter_self, if_pos rfl]
    exact prod_congr rfl fun _ hp => if_pos hp
  rw [if_neg h]
  have ha : ¬d ∪ e ⊆ d ∩ e := by
    intro he
    apply h
    exact Subset.antisymm
      (fun _ hp => (mem_inter.mp (he (mem_union_left _ hp))).2)
      (fun _ hp => (mem_inter.mp (he (mem_union_right _ hp))).1)
  obtain ⟨p, hu, hi⟩ := Finset.not_subset.mp ha
  exact prod_eq_zero hu (if_neg hi)

theorem orthogonal (T : Rule) {d e : Finset ℕ}
    [∀ p : ↥(d ∪ e), NeZero p.val] (hs : ∀ p ∈ d ∪ e, OddPrime p)
    (x : Fin 6 → ℕ) :
    (∑ z, T.shifted d e z x) =
      (Fintype.card (Choices (d ∪ e)) : ℝ) * (if d = e then T.mass d else 0) := by
  classical
  let F (p : ↥(d ∪ e)) (z : Loc p.val) :=
    T.factor d e p ((fun i => (x i : ZMod p.val)) - z)
  change (∑ z : Choices (d ∪ e), ∏ p, F p (z p)) = _
  rw [← Fintype.prod_sum F]
  have h (p : ↥(d ∪ e)) := T.factor_sum d e p (hs p p.property) p.property
    (fun i => (x i : ZMod p.val))
  unfold F
  simp_rw [h]
  rw [prod_mul_distrib, Fintype.card_pi, Nat.cast_prod]
  congr 1
  exact (Finset.prod_attach (d ∪ e) (fun p => if p ∈ d ∩ e then T.r p else 0)).trans
    (T.overlap d e)

end Rule
end
end GrossCrossings.Directional.Arrival
