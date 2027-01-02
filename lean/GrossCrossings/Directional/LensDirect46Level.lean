import GrossCrossings.Directional.LensDirect46Pair
import GrossCrossings.Directional.LensDual46Span

/-! # Testing divisibility at one fixed level

At level k the whole interval can be tested by differences of order
(p-1)k. The original triangular tests use variable orders instead.
-/

namespace GrossCrossings.Directional.LensDirect46

open Polynomial LensDual46 LensData46 LensTail46 Submodule

variable {d p i k n : ℕ}

theorem diff_step (f : Vec d) (l : Fin (d+1)) (h : p-1 ≤ l.val) (n : ℕ) :
    ((diff (p-1))^(n+1)) f l =
      ((diff (p-1))^n) f l - ((diff (p-1))^n) f (prev l (p-1)) := by
  rw [pow_succ', Module.End.mul_apply]
  change ((diff (p-1))^n) f l -
    (if p-1 ≤ l.val then ((diff (p-1))^n) f (prev l (p-1)) else 0) = _
  rw [if_pos h]

theorem diff_pair (hp : 1 < p) (f : Vec d) (l : Fin (d+1))
    (hl : (p-1)*n ≤ l.val) (hn : l.val+n ≤ d) :
    ((diff (p-1))^n) f l = pairing f (D p ^ n * X^(d-l.val-n)) := by
  induction n generalizing l with
  | zero =>
    rw [pow_zero, Module.End.one_apply, pow_zero, one_mul, pairing_X f (by omega)]
    congr 1
    apply Fin.ext
    simp only
    omega
  | succ n ih =>
    rw [Nat.mul_succ] at hl
    have ha : d-l.val-n = 1+(d-l.val-(n+1)) := by omega
    have hb : d-(prev l (p-1)).val-n = p+(d-l.val-(n+1)) := by
      simp only [prev]
      omega
    rw [diff_step f l (by omega), ih l (by omega) (by omega),
      ih (prev l (p-1)) (by simp only [prev]; omega) (by simp only [prev]; omega)]
    rw [ha,hb,pow_add,pow_add X p,pow_one, ← map_sub]
    congr 1
    rw [pow_succ, D]
    ring

def fixed (p : ℕ) (f : Vec d) : Prop :=
  ∀ k : ℕ, ∀ l : Fin (d+1), p*(p-1)*k ≤ l.val → l.val+(p-1)*k ≤ d →
    (p:ℤ)^(k+1) ∣ ((diff (p-1))^((p-1)*k)) f l

theorem width (hp : 1 < p) (k : ℕ) :
    (p^2-1)*k = p*(p-1)*k + (p-1)*k := by
  rw [← Nat.add_mul, pow_two, Nat.mul_sub, Nat.mul_one]
  have := Nat.le_mul_of_pos_left p (show 0 < p by omega)
  rw [show p*p-1 = p*p-p+(p-1) by omega]

theorem fixed_iff_levels (hp : 1 < p) (f : Vec d) : fixed p f ↔ levels p f := by
  have hle (k : ℕ) : (p-1)*((p-1)*k) ≤ p*(p-1)*k := by
    rw [Nat.mul_assoc p]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  constructor
  · intro h k j hj
    rw [width hp] at hj
    let l : Fin (d+1) := ⟨d-j-(p-1)*k,by omega⟩
    have hh : l.val = d-j-(p-1)*k := rfl
    have ht := h k l (by omega) (by omega)
    rw [diff_pair hp f l ((hle k).trans (by omega)) (by omega),
      show d-l.val-(p-1)*k = j by omega] at ht
    exact ht
  · intro h k l hl hn
    rw [diff_pair hp f l ((hle k).trans hl) hn]
    exact h k _ (by rw [width hp]; omega)

end GrossCrossings.Directional.LensDirect46
