import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A reduced fraction from one nonzero Frobenius error

Section 3 of `paper/directional/pairs/frobenius-tail.md`, up to the
row count (4). The distinguished coordinate supplies coprime coefficients
and a lower bound for the denominator. The estimate for other rows uses
only proximity of two real slopes, so it also works for equal slopes.
-/

namespace GrossCrossings.Directional.FrobeniusPivot

/-- Reducing a signed numerator incurs no extra factor in the denominator. -/
theorem reduced {a : ℕ} (ha : 0 < a) (b : ℤ) :
    ∃ z : ℤ, ∃ v : ℕ, 0 < v ∧ v ≤ a ∧ IsCoprime z (v : ℤ) ∧ v ∣ a ∧
      (z : ℝ) / v = (b : ℝ) / a := by
  let x := Rat.divInt b a
  have hd : x.den ∣ a := Int.natCast_dvd_natCast.mp (Rat.den_dvd b a)
  refine ⟨x.num, x.den, x.den_pos, Nat.le_of_dvd ha hd, ?_, hd, ?_⟩
  · refine ⟨x.num.gcdA x.den, x.num.gcdB x.den, ?_⟩
    have hg := Int.gcd_eq_gcd_ab x.num x.den
    rw [Int.gcd_def, Int.natAbs_natCast, x.reduced.gcd_eq_one, Nat.cast_one] at hg
    rw [mul_comm, mul_comm _ (x.den : ℤ)]
    exact hg.symm
  · rw [← Rat.cast_def, show x = Rat.divInt b a from rfl, Rat.cast_divInt, Int.cast_natCast]

/-- Two distinct rational slopes have gap at least the reciprocal
of the product of their denominators. No coprimality is required here. -/
theorem separation {t q v : ℕ} {z : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hne : (t : ℝ) / q ≠ (z : ℝ) / v) :
    1 / ((q : ℝ) * v) ≤ |(t : ℝ) / q - (z : ℝ) / v| := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have h : (t : ℤ) * v - z * q ≠ 0 := by
    intro he
    apply hne
    rw [div_eq_div_iff hq'.ne' hv'.ne']
    exact_mod_cast sub_eq_zero.mp he
  have h₁ : (1 : ℝ) ≤ |(t : ℝ) * v - z * q| := by exact_mod_cast Int.one_le_abs h
  rw [show (t : ℝ) / q - (z : ℝ) / v =
        ((t : ℝ) * v - z * q) / ((q : ℝ) * v) by field_simp,
      abs_div, abs_of_pos (mul_pos hq' hv')]
  exact div_le_div_of_nonneg_right h₁ (by positivity)

/-- At a nonzero error the reduced slope cannot equal t/q.
In particular δ q v ≥ 1, including when b = 0. -/
theorem exists_pivot {t q a : ℕ} {b : ℤ} {δ : ℝ} (hq : 0 < q) (ha : 0 < a)
    (hH : (t : ℤ) * a - (q : ℤ) * b ≠ 0)
    (herr : |(t : ℝ) / q * a - b| ≤ δ * a) :
    ∃ z : ℤ, ∃ v : ℕ, 0 < v ∧ v ≤ a ∧ IsCoprime z (v : ℤ) ∧ v ∣ a ∧
      (z : ℝ) / v = (b : ℝ) / a ∧
      1 / ((q : ℝ) * v) ≤ |(t : ℝ) / q - (z : ℝ) / v| ∧
      |(t : ℝ) / q - (z : ℝ) / v| ≤ δ ∧ 1 ≤ δ * q * v := by
  obtain ⟨z, v, hv, hva, hc, hd, heq⟩ := reduced ha b
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hn : (t : ℝ) / q ≠ (z : ℝ) / v := by
    rw [heq, ne_eq, div_eq_div_iff hq'.ne' ha'.ne']
    intro h
    apply hH
    rw [sub_eq_zero, mul_comm (q : ℤ)]
    exact_mod_cast h
  have hl := separation hq hv hn
  have hu : |(t : ℝ) / q - (z : ℝ) / v| ≤ δ := by
    rw [heq, show (t : ℝ) / q - (b : ℝ) / a =
          ((t : ℝ) / q * a - b) / a by field_simp,
        abs_div, abs_of_pos ha', div_le_iff₀ ha']
    exact herr
  refine ⟨z, v, hv, hva, hc, hd, heq, hl, hu, ?_⟩
  rw [mul_assoc]
  exact (div_le_iff₀ (by positivity : 0 < (q : ℝ) * v)).mp (hl.trans hu)

/-- The determinant bound for an arbitrary second coordinate.
Only the approximation to the pivot slope enters this step. -/
theorem row {x δ A : ℝ} {z b : ℤ} {v a : ℕ} (hv : 0 < v)
    (hclose : |x - (z : ℝ) / v| ≤ δ)
    (ha : (a : ℝ) ≤ A) (herr : |x * a - b| ≤ δ * a) :
    |(z : ℝ) * a - (v : ℝ) * b| ≤ 2 * δ * v * A := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hδ := (abs_nonneg _).trans hclose
  have h₁ : |(z : ℝ) / v * a - x * a| ≤ δ * a := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ a from Nat.cast_nonneg a), abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hclose (Nat.cast_nonneg _)
  calc
    _ = |(v : ℝ) * ((z : ℝ) / v * a - b)| := by
          rw [mul_sub, ← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hv'.ne']
    _ = (v : ℝ) * |(z : ℝ) / v * a - b| := by rw [abs_mul, abs_of_pos hv']
    _ ≤ (v : ℝ) * (δ * a + δ * a) :=
          mul_le_mul_of_nonneg_left ((abs_sub_le _ (x * a) _).trans (add_le_add h₁ herr)) hv'.le
    _ = 2 * δ * (v : ℝ) * a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

/-- This is the last hypothesis of FrobeniusRow.row_bound with the
same tuple type and order of the real factors. -/
theorem rows {x δ A : ℝ} {z : ℤ} {v : ℕ} {S : Finset (ℕ × ℤ)} (hv : 0 < v)
    (hclose : |x - (z : ℝ) / v| ≤ δ)
    (hS : ∀ p ∈ S, (p.1 : ℝ) ≤ A ∧ |x * p.1 - p.2| ≤ δ * p.1) :
    ∀ p ∈ S, (p.1 : ℝ) ≤ A ∧ |(z : ℝ) * p.1 - (v : ℝ) * p.2| ≤ 2 * δ * v * A := by
  intro p hp
  obtain ⟨ha, he⟩ := hS p hp
  exact ⟨ha, row hv hclose ha he⟩

/-- One pivot works simultaneously for every box and every finite set
of candidate pairs. In the paper, a is the distinguished coordinate.
The hypothesis a ≤ A follows from choosing the smallest upper scale. -/
theorem pivot_for_boxes {t q a : ℕ} {b : ℤ} {δ : ℝ} (hq : 0 < q) (ha : 0 < a)
    (hH : (t : ℤ) * a - (q : ℤ) * b ≠ 0)
    (herr : |(t : ℝ) / q * a - b| ≤ δ * a) :
    ∃ z : ℤ, ∃ v : ℕ, 0 < v ∧ v ≤ a ∧ IsCoprime z (v : ℤ) ∧
      0 ≤ δ ∧ 1 ≤ δ * q * v ∧
      ∀ (A : ℝ) (S : Finset (ℕ × ℤ)), (a : ℝ) ≤ A →
        (∀ p ∈ S, (p.1 : ℝ) ≤ A ∧ |(t : ℝ) / q * p.1 - p.2| ≤ δ * p.1) →
        (v : ℝ) ≤ A ∧
          ∀ p ∈ S, (p.1 : ℝ) ≤ A ∧ |(z : ℝ) * p.1 - (v : ℝ) * p.2| ≤ 2 * δ * v * A := by
  obtain ⟨z, v, hv, hva, hc, _, _, _, hu, hscale⟩ := exists_pivot hq ha hH herr
  refine ⟨z, v, hv, hva, hc, (abs_nonneg _).trans hu, hscale, ?_⟩
  intro A S hA hS
  exact ⟨(Nat.cast_le.mpr hva).trans hA, rows hv hu hS⟩

end GrossCrossings.Directional.FrobeniusPivot
