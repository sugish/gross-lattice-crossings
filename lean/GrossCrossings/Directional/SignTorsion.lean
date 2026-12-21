import GrossCrossings.Directional.SignQuadruples
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Module.BigOperators

/-!
# Exact counts of signed four-point relations in a commutative group

The inputs have pairwise coprime finite orders. The marked shift is
killed by two. We impose distinctness on labels and express the signed relation
directly in the group.
-/

namespace GrossCrossings.Directional.SignTorsion

open Finset SignQuadruples

variable {G : Type*} [AddCommGroup G]

/-- Isolate one summand by multiplying by the product of the other
orders. The coefficients can be arbitrary integers. -/
theorem zero_iff_dvd {ι : Type*} [Fintype ι] (U : ι → G)
    (hp : Pairwise (fun i j => (addOrderOf (U i)).Coprime (addOrderOf (U j))))
    (z : ι → ℤ) :
    (∑ i, z i • U i) = 0 ↔ ∀ i, (addOrderOf (U i) : ℤ) ∣ z i := by
  classical
  constructor
  · intro h i
    let m := ∏ j ∈ univ.erase i, addOrderOf (U j)
    have hc : (addOrderOf (U i)).Coprime m :=
      Nat.Coprime.prod_right (fun j hj => hp (mem_erase.mp hj).1.symm)
    have other (j) (_ : j ∈ univ) (hne : j ≠ i) :
        (m : ℤ) • z j • U j = 0 := by
      have hd : addOrderOf (U j) ∣ m :=
        dvd_prod_of_mem _ (mem_erase.mpr ⟨hne, mem_univ _⟩)
      rw [smul_smul, mul_comm, mul_smul, natCast_zsmul,
        addOrderOf_dvd_iff_nsmul_eq_zero.mp hd, smul_zero]
    have he := congrArg (fun x : G => (m : ℤ) • x) h
    change (m : ℤ) • (∑ j, z j • U j) = (m : ℤ) • (0 : G) at he
    rw [smul_sum, sum_eq_single_of_mem i (mem_univ _) other, smul_zero, smul_smul] at he
    have hd := Int.natAbs_dvd_natAbs.mpr (addOrderOf_dvd_iff_zsmul_eq_zero.mpr he)
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at hd
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact hc.dvd_of_dvd_mul_left hd
  · intro h
    exact sum_eq_zero (fun i _ => addOrderOf_dvd_iff_zsmul_eq_zero.mp (h i))

variable {ι : Type*} [Fintype ι]

/-- The first sign of every row of the array is positive. -/
def marked (t : G) (U : Option ι → G) (X : ι → Column) (i : Fin 4) : G :=
  t + ∑ j, sign (normalized X j i) • U j

/-- A common shift of order dividing two cancels for every choice of
the four coefficients, including four plus signs. -/
theorem expand (t : G) (ht : (2 : ℕ) • t = 0)
    (U : Option ι → G) (X : ι → Column) (β : Column) :
    (∑ i, sign (β i) • marked t U X i) =
      ∑ j, pair β (normalized X j) • U j := by
  have hneg : -t = t := neg_eq_iff_add_eq_zero.mpr (by rwa [← two_nsmul])
  have hsign (b) : sign b • t = t := by
    cases b <;> simp [sign, hneg]
  have h4 : (4 : ℕ) • t = 0 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, add_smul, ht, zero_add]
  simp only [marked, smul_add, hsign, smul_sum, sum_add_distrib,
    sum_const, card_univ, Fintype.card_fin, h4, zero_add]
  rw [sum_comm]
  simp only [pair, smul_smul, sum_smul]

def RelationIn (t : G) (U : Option ι → G) (X : ι → Column) : Prop :=
  ∃ β : Column, (∑ i, sign (β i) • marked t U X i) = 0

theorem relation_iff_local (t : G) (ht : (2 : ℕ) • t = 0)
    (U : Option ι → G)
    (hp : Pairwise (fun i j => (addOrderOf (U i)).Coprime (addOrderOf (U j))))
    (X : ι → Column) :
    RelationIn t U X ↔ LocalRelation (fun i => addOrderOf (U i)) X := by
  apply exists_congr
  intro β
  rw [expand t ht, zero_iff_dvd U hp]

private theorem short_multiple {n : ℕ} {z : ℤ} (hn : 3 ≤ n)
    (hz : z.natAbs ≤ 2) (hd : (n : ℤ) ∣ z) : z = 0 := by
  by_contra h
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr h) (Int.natAbs_dvd_natAbs.mpr hd)
  rw [Int.natAbs_natCast] at hle
  omega

/-- Distinct normalized labels cannot represent the same group element. -/
theorem marked_eq_iff (t : G) (U : Option ι → G) (hN : ∀ i, 3 ≤ addOrderOf (U i))
    (hp : Pairwise (fun i j => (addOrderOf (U i)).Coprime (addOrderOf (U j))))
    (X : ι → Column) (a b : Fin 4) :
    marked t U X a = marked t U X b ↔ ∀ j, X j a = X j b := by
  constructor
  · intro h
    have he : (∑ j, (sign (normalized X j a) - sign (normalized X j b)) • U j) = 0 := by
      simp only [sub_smul, sum_sub_distrib]
      exact sub_eq_zero.mpr (add_left_cancel h)
    intro j
    have hd := (zero_iff_dvd U hp _).mp he (some j)
    have hs : ∀ x y, (sign x - sign y).natAbs ≤ 2 := by decide +kernel
    have ht : ∀ x y, sign x - sign y = 0 → x = y := by decide +kernel
    exact ht _ _ (short_multiple (hN (some j)) (hs _ _) hd)
  · intro h
    unfold marked
    congr 1
    refine sum_congr rfl ?_
    intro j _
    cases j with
    | none => rfl
    | some j => simp only [normalized, h j]

/-- The prescribed first sign also rules out antipodal points,
even for a label paired with itself. -/
theorem marked_ne_neg (t : G) (ht : (2 : ℕ) • t = 0)
    (U : Option ι → G) (hN : 3 ≤ addOrderOf (U none))
    (hp : Pairwise (fun i j => (addOrderOf (U i)).Coprime (addOrderOf (U j))))
    (X : ι → Column) (a b : Fin 4) : marked t U X a ≠ -marked t U X b := by
  intro h
  have he : (∑ j, (sign (normalized X j a) + sign (normalized X j b)) • U j) = 0 := by
    have hh := eq_neg_iff_add_eq_zero.mp h
    rw [marked, marked, add_add_add_comm, ← two_nsmul, ht, zero_add] at hh
    simp only [add_smul, sum_add_distrib]
    exact hh
  have hd := (zero_iff_dvd U hp _).mp he none
  have hs : (1 + 1 : ℤ) = 0 := short_multiple hN (by decide) hd
  exact (by decide : (1 + 1 : ℤ) ≠ 0) hs

variable [DecidableEq ι]

/-- Count ordered quadruples of distinct labels whose marked points
satisfy some signed relation in the group. -/
noncomputable def groupEvent (t : G) (U : Option ι → G) : Finset (ι → Column) := by
  classical
  exact univ.filter fun X => RelationIn t U X ∧ Distinct X

theorem groupEvent_eq_local (t : G) (ht : (2 : ℕ) • t = 0)
    (U : Option ι → G)
    (hp : Pairwise (fun i j => (addOrderOf (U i)).Coprime (addOrderOf (U j)))) :
    groupEvent t U = localEvent (fun i => addOrderOf (U i)) := by
  classical
  ext X
  simp only [groupEvent, localEvent, mem_filter, relation_iff_local t ht U hp]

/-- Without a local order equal to four, the underlying finite event
coincides with that for exact signed equalities over the integers. -/
theorem groupEvent_eq_exact (t : G) (ht : (2 : ℕ) • t = 0)
    (U : Option ι → G) (hN : ∀ i, 3 ≤ addOrderOf (U i))
    (hp : Pairwise (fun i j => (addOrderOf (U i)).Coprime (addOrderOf (U j))))
    (h : ∀ i, addOrderOf (U i) ≠ 4) :
    groupEvent t U = event ι false := by
  classical
  rw [groupEvent_eq_local t ht U hp]
  ext X
  simp only [event, localEvent, mem_filter, local_exact (fun i => addOrderOf (U i)) X hN h]

theorem count_group_no_four (t : G) (ht : (2 : ℕ) • t = 0)
    (U : Option ι → G) (hN : ∀ i, 3 ≤ addOrderOf (U i))
    (hp : Pairwise (fun i j => (addOrderOf (U i)).Coprime (addOrderOf (U j))))
    (h : ∀ i, addOrderOf (U i) ≠ 4) :
    (groupEvent t U).card + 6 * 4 ^ Fintype.card ι =
      3 * 6 ^ Fintype.card ι + 3 * 2 ^ Fintype.card ι := by
  rw [groupEvent_eq_exact t ht U hN hp h]
  exact exact_count ι

theorem count_group_with_four [Nonempty ι] (t : G) (ht : (2 : ℕ) • t = 0)
    (U : Option ι → G) (hN : ∀ i, 3 ≤ addOrderOf (U i))
    (hp : Pairwise (fun i j => (addOrderOf (U i)).Coprime (addOrderOf (U j))))
    (h : ∃ i, addOrderOf (U i) = 4) :
    (groupEvent t U).card + 9 * 4 ^ Fintype.card ι =
      4 * 6 ^ Fintype.card ι + 6 * 2 ^ Fintype.card ι := by
  rw [groupEvent_eq_local t ht U hp]
  exact count_with_four (fun i => addOrderOf (U i)) hN hp h

end GrossCrossings.Directional.SignTorsion
