import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Periodicity forced by two coefficient tests

All assumptions here are equations on coefficients in the prime field.
The consecutive-window test determines the differences in residues
1 through p-2. The sparse-window test determines the last difference.
-/

namespace GrossCrossings.Directional.LensPeriod47

open Finset

variable {p : ℕ}

/-- The consecutive-window relation on the required index interval. -/
def First (p : ℕ) (a : ℕ → ZMod p) : Prop :=
  ∀ i : ℕ, i ≤ p^2-1 →
    (i : ZMod p) * (a i - a (i+(p-1))) = ∑ j ∈ range (p-1), a (i+j+1)

/-- The additional relation on the p-spaced terms. -/
def Sparse (p : ℕ) (a : ℕ → ZMod p) : Prop :=
  (∑ j ∈ range (p-1), a (p*(j+1))) = 0

variable {a : ℕ → ZMod p}

theorem step (h : First p a) (i : ℕ) (hi : i+1 ≤ p^2-1) :
    ((i : ZMod p)+2) * (a (i+1) - a (i+1+(p-1))) =
      (i : ZMod p) * (a i - a (i+(p-1))) := by
  have he := (sum_range_succ (fun j => a (i+j+1)) (p-1)).symm.trans
    (sum_range_succ' (fun j => a (i+j+1)) (p-1))
  rw [Nat.add_zero, show i+(p-1)+1 = i+1+(p-1) by omega,
    ← h i (by omega)] at he
  have shift : (∑ j ∈ range (p-1), a (i+(j+1)+1)) =
      ∑ j ∈ range (p-1), a (i+1+j+1) := by
    apply sum_congr rfl
    intro j _
    congr 1
    omega
  rw [shift] at he
  rw [← h (i+1) hi, Nat.cast_add, Nat.cast_one] at he
  linear_combination -he

variable [hp : Fact p.Prime]

/-- Equality along a stride in every non-exceptional residue. -/
theorem stride (h : First p a) (b j : ℕ) (hj : j+1<p) (h0 : 0<j)
    (hi : b*p+j≤p^2-1) : a (b*p+j) = a (b*p+j+(p-1)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hs := step h (b*p+j) hi
    have hz : (↑(b*p+j) : ZMod p) * (a (b*p+j) - a (b*p+j+(p-1))) = 0 := by
      by_cases hj0 : j=0
      · simp [hj0]
      · rw [sub_eq_zero.mpr (ih (by omega) (by omega) (by omega)), mul_zero]
    have hn : (↑(b*p+j) : ZMod p) + 2 ≠ 0 := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
        ← Nat.cast_ofNat, ← Nat.cast_add, ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hj
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hs.trans hz)).resolve_left hn)

/-- For 1 ≤ l < p, cross the interval after the initial stride. -/
private theorem stretch (h : First p a) (l r : ℕ) (hl : l<p) (hr : r+1≤l) :
    a (l+(p-1)) = a (l+(r+1)*(p-1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have he : l+(r+1)*(p-1) = (r+1)*p+(l-(r+1)) := by
      rw [Nat.mul_sub, mul_one]
      have hm := Nat.le_mul_of_pos_right (r+1) hp.out.pos
      omega
    have hb : (r+1)*p+(l-(r+1))≤p^2-1 := by
      rw [← he]
      have hm := Nat.mul_le_mul_right (p-1) (show r+1 ≤ l by omega)
      have hq := Nat.mul_lt_mul_of_pos_right hl hp.out.pos
      have he' : l+l*(p-1) = l*p := by
        rw [Nat.mul_sub, mul_one, Nat.add_sub_cancel' (Nat.le_mul_of_pos_right l hp.out.pos)]
      rw [sq]
      omega
    rw [ih (by omega), show l+(r+1+1)*(p-1) = l+(r+1)*(p-1)+(p-1) by ring, he]
    exact stride h _ _ (by omega) (by omega) hb

theorem stretch_all (h : First p a) (l : ℕ) (hl : l<p) (hl0 : 0<l) :
    a (l+(p-1)) = a (p*l) := by
  have he := stretch h l (l-1) hl (by omega)
  rw [Nat.sub_add_cancel hl0, Nat.mul_sub, mul_one, Nat.add_sub_cancel'
    (Nat.le_mul_of_pos_right l hp.out.pos), Nat.mul_comm] at he
  exact he

theorem periodic (h : First p a) (hs : Sparse p a) (hp3 : 3 ≤ p) :
    a (p-2) = a (2*p-3) ∧ a (p-1) = a (2*p-2) := by
  have h0 := h 0 (Nat.zero_le _)
  simp only [Nat.cast_zero, zero_mul, Nat.zero_add] at h0
  unfold Sparse at hs
  have he : (∑ j ∈ range (p-2), a (j+1)) =
      ∑ j ∈ range (p-2), a (p*(j+1)) := by
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have k := stride h 0 (j+1) (by omega) (by omega) (by
      rw [zero_mul, zero_add, sq]
      have := Nat.le_mul_of_pos_left p hp.out.pos
      omega)
    rw [zero_mul, zero_add] at k
    exact k.trans (stretch_all h (j+1) (by omega) (by omega))
  rw [show p-1 = p-2+1 by omega, sum_range_succ] at hs h0
  rw [he] at h0
  have hk := add_left_cancel (h0.symm.trans hs.symm)
  rw [show p-2+1=p-1 by omega, ← stretch_all h (p-1) (by omega) (by omega),
    show p-1+(p-1)=2*p-2 by omega] at hk
  have hu := stride h 0 (p-2) (by omega) (by omega) (by
    rw [zero_mul, zero_add, sq]
    have := Nat.le_mul_of_pos_left p hp.out.pos
    omega)
  rw [zero_mul, zero_add, show p-2+(p-1)=2*p-3 by omega] at hu
  exact ⟨hu,hk⟩

#print axioms periodic

end GrossCrossings.Directional.LensPeriod47
