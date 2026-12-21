import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Counting integer rows near a reduced rational slope

A row is a pair of a nonnegative generator and an arbitrary integer.
Its signed error fixes the generator modulo the denominator. Recording
one quotient together with that error therefore determines the row.
-/

namespace GrossCrossings.Directional.FrobeniusRow

open Finset

variable {z : ℤ} {v : ℕ} {δ A : ℝ}

/-- Record the signed error and the Euclidean quotient. -/
def code (z : ℤ) (v : ℕ) (p : ℕ × ℤ) : ℤ × ℕ :=
  (z * p.1 - (v : ℤ) * p.2, p.1 / v)

/-- A reduced slope makes the two recorded integers sufficient. -/
theorem code_injective (hv : 0 < v) (hc : IsCoprime z (v : ℤ)) :
    Function.Injective (code z v) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have he : z * a - (v : ℤ) * b = z * a' - (v : ℤ) * b' := congrArg Prod.fst h
  have hd : a / v = a' / v := congrArg Prod.snd h
  have hm : (v : ℤ) ∣ (a : ℤ) - a' := by
    apply hc.symm.dvd_of_dvd_mul_left
    refine ⟨b - b', ?_⟩
    linarith
  have hr : a' % v = a % v := by
    have heq := (ZMod.intCast_eq_intCast_iff_dvd_sub (a' : ℤ) a v).mpr hm
    simpa only [Int.cast_natCast, ZMod.val_natCast] using congrArg ZMod.val heq
  have ha : a = a' := by
    calc
      a = a % v + v * (a / v) := (Nat.mod_add_div a v).symm
      _ = a' % v + v * (a' / v) := by rw [hr, hd]
      _ = a' := Nat.mod_add_div a' v
  subst a'
  have hb : b = b' := by
    have hv' : (v : ℤ) ≠ 0 := by exact_mod_cast hv.ne'
    exact mul_left_cancel₀ hv' (sub_right_injective he)
  rw [hb]

/-- Count every row in a finite sample obeying the size and error bounds. -/
theorem row_bound (S : Finset (ℕ × ℤ)) (hv : 0 < v) (hc : IsCoprime z (v : ℤ))
    (hδ : 0 ≤ δ) (hA : 0 ≤ A)
    (hS : ∀ p ∈ S, (p.1 : ℝ) ≤ A ∧ |(z : ℝ) * p.1 - (v : ℝ) * p.2| ≤ 2 * δ * v * A) :
    (S.card : ℝ) ≤ (1 + 4 * δ * v * A) * (1 + A / v) := by
  let B := 2 * δ * v * A
  have hv' : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hB : 0 ≤ B := by unfold B; positivity
  let E : Finset ℤ := Icc (-(⌊B⌋₊ : ℤ)) ⌊B⌋₊
  let F := range (⌊A / v⌋₊ + 1)
  have hm : Set.MapsTo (code z v) ↑S ↑(E ×ˢ F) := by
    intro p hp
    obtain ⟨ha, he⟩ := hS p hp
    apply mem_product.mpr
    constructor
    · have hb : (code z v p).1.natAbs ≤ ⌊B⌋₊ := by
        apply Nat.le_floor
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        simpa only [code, Int.cast_sub, Int.cast_mul, Int.cast_natCast] using he
      apply mem_Icc.mpr
      omega
    · apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      apply (le_div_iff₀ hv').mpr
      exact le_trans (by exact_mod_cast Nat.div_mul_le_self p.1 v) ha
  have h := card_le_card_of_injOn (code z v) hm (code_injective hv hc).injOn
  have he : E.card = 1 + 2 * ⌊B⌋₊ := by
    unfold E
    rw [Int.card_Icc]
    omega
  unfold F at h
  rw [card_product, he, card_range] at h
  calc
    (S.card : ℝ) ≤ (1 + 2 * (⌊B⌋₊ : ℝ)) * ((⌊A / v⌋₊ : ℝ) + 1) := by
      exact_mod_cast h
    _ ≤ _ := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · have hb := Nat.floor_le hB
        unfold B at *
        linarith
      · linarith [Nat.floor_le (div_nonneg hA hv'.le)]

/-- On a dyadic row the displayed product is at most 10 δ q A. -/
theorem row_bound_ten (S : Finset (ℕ × ℤ)) {q : ℕ}
    (hv : 0 < v) (hc : IsCoprime z (v : ℤ)) (hδ : 0 ≤ δ)
    (hvA : (v : ℝ) ≤ A) (hAq : A ≤ q) (hsep : 1 ≤ δ * q * v)
    (hS : ∀ p ∈ S, (p.1 : ℝ) ≤ A ∧ |(z : ℝ) * p.1 - (v : ℝ) * p.2| ≤ 2 * δ * v * A) :
    (S.card : ℝ) ≤ 10 * δ * q * A := by
  have hv' : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hA : 0 ≤ A := hv'.le.trans hvA
  have hdiv : 1 + A / v ≤ 2 * A / v := by
    have h1 : 1 ≤ A / v := (le_div_iff₀ hv').mpr (by simpa using hvA)
    rw [mul_div_assoc]
    linarith
  refine (row_bound S hv hc hδ hA hS).trans ?_
  refine (mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 1 + 4 * δ * v * A by positivity)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hv']
  have h₁ := mul_le_mul_of_nonneg_left hsep (show 0 ≤ 2 * A by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hAq (show 0 ≤ 8 * δ * v * A by positivity)
  linarith only [h₁, h₂]

end GrossCrossings.Directional.FrobeniusRow
