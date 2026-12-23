import GrossCrossings.Directional.ThreePhase
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# The finite residue menu in the three-dimensional phase rule

This is the arithmetic part of §§1 and 4 of three-phase.md. The first
modulus varies fastest, as in check_three_marks.py. We average over
integer phases at a fixed score function. No distribution of arithmetic
lattice minima is assumed. Primality is unnecessary for the bijection.
-/

namespace GrossCrossings.Directional.ThreeMenus

open Finset

/-- Split off the least significant digit, retaining the quotient. -/
def split (a b : ℕ) : Fin (b * a) ≃ Fin a × Fin b :=
  finProdFinEquiv.symm.trans (Equiv.prodComm _ _)

theorem split_values (a b : ℕ) (j : Fin (b * a)) :
    ((split a b j).1.val, (split a b j).2.val) = (j.val % a, j.val / a) := rfl

theorem split_zero (a b : ℕ) [NeZero a] [NeZero b] : split a b 0 = (0, 0) := by
  apply Prod.ext
  · apply Fin.ext
    exact Nat.zero_mod a
  · apply Fin.ext
    exact Nat.zero_div a

/-- The first digit is the least significant. The empty tuple has one code. -/
def mixed : {m : ℕ} → (b : Fin m → ℕ) → Fin (∏ i, b i) ≃ ((i : Fin m) → Fin (b i))
  | 0, b => by
      rw [Fintype.prod_empty]
      exact Equiv.ofUnique _ _
  | m + 1, b =>
      (finCongr ((Fin.prod_univ_succ b).trans (Nat.mul_comm _ _))).trans
        ((split (b 0) (∏ i : Fin m, b i.succ)).trans
          ((Equiv.prodCongr (Equiv.refl _) (mixed (fun i : Fin m => b i.succ))).trans
            (Fin.consEquiv (fun i => Fin (b i)))))

/-- The head is the remainder and the tail is decoded from the quotient. -/
theorem mixed_step {m : ℕ} (b : Fin (m + 1) → ℕ) (j : Fin (∏ i, b i)) :
    let t := split (b 0) (∏ i : Fin m, b i.succ)
      (finCongr ((Fin.prod_univ_succ b).trans (Nat.mul_comm _ _)) j)
    mixed b j = Fin.cons (α := fun i => Fin (b i)) t.1
      (mixed (fun i : Fin m => b i.succ) t.2) := by
  rw [mixed]
  rfl

/-- Encode the local menu by skipping integer zero. -/
def skip (n : ℕ) : Fin (n - 1) ≃ {x : Fin n // x.val ≠ 0} where
  toFun x := ⟨⟨x.val + 1, by omega⟩, by simp⟩
  invFun x := ⟨x.val.val - 1, by omega⟩
  left_inv x := by ext; simp
  right_inv x := by
    have h := x.property
    apply Subtype.ext
    apply Fin.ext
    change x.val.val - 1 + 1 = x.val.val
    omega

abbrev Triple (q : ℕ) := ZMod q × ZMod q × ZMod q
abbrev Point (q : ℕ) := {v : Triple q // v ≠ 0}

variable (q : ℕ) [NeZero q]

/-- Expand an integer in base q with the x coordinate first. -/
def digits : Fin (q ^ 3) ≃ Triple q :=
  (finCongr (show q ^ 3 = q * q * q by simp [pow_succ])).trans
    ((split q (q * q)).trans
      (Equiv.prodCongr (ZMod.finEquiv q).toEquiv
        ((split q q).trans
          (Equiv.prodCongr (ZMod.finEquiv q).toEquiv (ZMod.finEquiv q).toEquiv))))

theorem digits_zero : digits q 0 = 0 := by
  simp [digits, split_zero]

def point : Fin (q ^ 3 - 1) ≃ Point q :=
  (skip (q ^ 3)).trans (Equiv.subtypeEquiv (digits q) fun x => by
    rw [← digits_zero q, (digits q).injective.ne_iff]
    exact not_congr (Fin.ext_iff (a := x) (b := 0)).symm)

/-- Local decoding in the same coordinate order as check_three_marks.py. -/
theorem point_values (j : Fin (q ^ 3 - 1)) :
    let v := (point q j).val
    let x := (ZMod.finEquiv q).symm
    ((x v.1).val, (x v.2.1).val, (x v.2.2).val) =
      ((j.val + 1) % q, (j.val + 1) / q % q, (j.val + 1) / q / q) := by
  let a := split q (q * q) (finCongr (show q ^ 3 = q * q * q by simp [pow_succ])
    ((skip (q ^ 3)) j).val)
  let b := split q q a.2
  let e := ZMod.finEquiv q
  change ((e.symm (e a.1)).val, (e.symm (e b.1)).val, (e.symm (e b.2)).val) = _
  simp only [RingEquiv.symm_apply_apply]
  rfl

theorem card_point : Fintype.card (Point q) = q ^ 3 - 1 := by
  rw [← Fintype.card_congr (point q), Fintype.card_fin]

variable {m : ℕ} (Q : Fin m → ℕ) [∀ i, NeZero (Q i)]

abbrev Menu := (i : Fin m) → Point (Q i)
def size : ℕ := ∏ i, (Q i ^ 3 - 1)

/-- The concrete code bijection used in the finite experiment. -/
def decode : Fin (size Q) ≃ Menu Q :=
  (mixed (fun i => Q i ^ 3 - 1)).trans (Equiv.piCongrRight fun i => point (Q i))

theorem card_menu : Fintype.card (Menu Q) = size Q := by
  rw [← Fintype.card_congr (decode Q), Fintype.card_fin]

omit [∀ i, NeZero (Q i)] in
theorem size_pos (h : ∀ i, 1 < Q i) : 0 < size Q := by
  apply Nat.pos_of_ne_zero
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    (Nat.sub_pos_of_lt (Nat.one_lt_pow (by decide : 3 ≠ 0) (h i))).ne'

/-- The mean over codes matches the uniform distribution on all tuples. -/
theorem mean_codes (f : Menu Q → ℝ) :
    (∑ j, f (decode Q j)) / (size Q : ℝ) =
      (∑ v : Menu Q, f v) / (Fintype.card (Menu Q) : ℝ) := by
  rw [(decode Q).sum_comp, card_menu]

/-- Formula (2) followed by the mixed-radix bijection. -/
def phase (h : ∀ i, 1 < Q i) (D n : ℕ) : Menu Q :=
  decode Q ⟨ThreePhase.code (size Q) D n, ThreePhase.code_lt (size_pos Q h) D n⟩

/-- Over a full period of integers, each tuple has multiplicity D. -/
theorem sum_period {G : Type*} [AddCancelCommMonoid G]
    (h : ∀ i, 1 < Q i) {D : ℕ} (hD : 0 < D) (f : Menu Q → G) (a : ℕ) :
    ∑ i ∈ range (size Q * D), f (phase Q h D (a + i)) =
      ∑ v : Menu Q, D • f v := by
  let g (j : ℕ) := f (decode Q ⟨j % size Q, Nat.mod_lt _ (size_pos Q h)⟩)
  have e := ThreePhase.sum_period (size_pos Q h) hD g a
  rw [Finset.sum_range (n := size Q)] at e
  rw [← (decode Q).sum_comp (fun v => D • f v)]
  simpa [g, phase, ThreePhase.code, Nat.mod_eq_of_lt] using e

theorem card_phase (h : ∀ i, 1 < Q i) {D : ℕ} (hD : 0 < D)
    (v : Menu Q) (a : ℕ) :
    ((range (size Q * D)).filter (fun i => phase Q h D (a + i) = v)).card = D := by
  simpa [Finset.sum_boole, smul_ite] using
    sum_period Q h hD (fun w => if w = v then (1 : ℕ) else 0) a

/-- Uniform integer input over one period gives the independent menu average. -/
theorem mean_period (h : ∀ i, 1 < Q i) {D : ℕ} (hD : 0 < D) (f : Menu Q → ℝ) (a : ℕ) :
    (∑ i ∈ range (size Q * D), f (phase Q h D (a + i))) / ((size Q * D : ℕ) : ℝ) =
      (∑ v : Menu Q, f v) / (size Q : ℝ) := by
  rw [sum_period Q h hD f a, Nat.cast_mul, mul_comm (size Q : ℝ)]
  simp only [nsmul_eq_mul, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hD.ne')

/-- In particular every product of local scores has the product of local means. -/
theorem mean_product (h : ∀ i, 1 < Q i) {D : ℕ} (hD : 0 < D)
    (f : (i : Fin m) → Point (Q i) → ℝ) (a : ℕ) :
    (∑ n ∈ range (size Q * D), ∏ i, f i (phase Q h D (a + n) i)) /
      ((size Q * D : ℕ) : ℝ) =
      ∏ i, ((∑ v, f i v) / ((Q i ^ 3 - 1 : ℕ) : ℝ)) := by
  rw [mean_period Q h hD (fun v => ∏ i, f i (v i)) a,
    Finset.prod_div_distrib, Fintype.prod_sum f, size, Nat.cast_prod]

end GrossCrossings.Directional.ThreeMenus
