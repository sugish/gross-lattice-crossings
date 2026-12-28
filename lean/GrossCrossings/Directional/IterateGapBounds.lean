import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Integer and real inequalities used in differences-v21.md.
No Kloosterman bound or analytic estimate is assumed. -/
namespace GrossCrossings.Directional.IterateGap

/-- The gcd factor in (3)–(4), with original n, b, D written as
a*n, a*b, a*d respectively. The quotient n is an ordinary integer residue. -/
theorem hyperbola_gcd (a b d m n : ℕ) :
    a * Nat.gcd m (Nat.gcd (n*b) d) ∣
      Nat.gcd (a*b) (a*d) * Nat.gcd m (Nat.gcd (a*n) (a*d)) := by
  let u := Nat.gcd m (Nat.gcd (n*b) d)
  have hm : u ∣ m := Nat.gcd_dvd_left _ _
  have hnb : u ∣ n*b := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hd : u ∣ d := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hn : u ∣ Nat.gcd b d * n := by
    rw [mul_comm, ← Nat.gcd_mul_left]
    exact Nat.dvd_gcd hnb (dvd_mul_of_dvd_right hd n)
  have hu : u ∣ Nat.gcd b d * Nat.gcd m (Nat.gcd n d) := by
    rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_of_dvd_right hm _)
      (Nat.dvd_gcd hn (dvd_mul_of_dvd_right hd _))
  rw [Nat.gcd_mul_left, mul_assoc]
  apply mul_dvd_mul_left
  refine hu.trans (mul_dvd_mul_left _ ?_)
  apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
  rw [Nat.gcd_mul_left]
  exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _

/-- The weighted lattice-point expression in (5), with x = √d, y = √R,
and z at most both 1 and R/d. -/
theorem weight (x y V z : ℝ) (hx : 1 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hz' : z ≤ 1) (hd : x^2*z ≤ y^2) :
    x * (1+V^2/x^2+V*z)^2 ≤ 3*(x+V^4+V^2*y) := by
  have hx' : 0 < x := by linarith
  have hz2 : z^2 ≤ z := by nlinarith
  have hxy : x*z ≤ y := by
    have hs : (x*z)^2 ≤ y^2 := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hz2 (sq_nonneg x)).trans hd
    nlinarith
  have h3 : x*(V*z)^2 ≤ V^2*y := by
    rw [mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hz2 hx'.le).trans hxy)
      (sq_nonneg V)
  have h2 : x*(V^2/x^2)^2 ≤ V^4 := by
    rw [show x*(V^2/x^2)^2 = V^4/x^3 by field_simp]
    exact div_le_self (by positivity) (one_le_pow₀ hx)
  have hs (a b : ℝ) : (1+a+b)^2 ≤ 3*(1+a^2+b^2) := by
    nlinarith [sq_nonneg (1-a), sq_nonneg (1-b), sq_nonneg (a-b)]
  apply le_trans (mul_le_mul_of_nonneg_left (hs _ _) hx'.le)
  linarith

open Finset

/-- Zero-based version of the cap on the i-th factor exponent. -/
def cap (ν δ : ℝ) (i : ℕ) : ℝ := ν - 2^(i+1)*δ

theorem cap_sum (ν δ : ℝ) (j : ℕ) :
    (∑ i ∈ range j, cap ν δ i) + (2*ν - 2^(j+1)*δ) =
       ((j:ℝ)+2)*ν - (2^(j+2)-2)*δ := by
  induction j with
  | zero => rw [sum_range_zero, Nat.cast_zero]; ring
  | succ j ih =>
    rw [sum_range_succ, cap, Nat.cast_succ]
    rw [pow_succ (2:ℝ) (j+1), pow_succ (2:ℝ) (j+2), pow_succ (2:ℝ) (j+1)]
    rw [pow_succ (2:ℝ) (j+1)] at ih
    linarith

/-- The constraints on the exponents are feasible exactly up to the two
caps in (9). This is a statement about real exponents, not integer factors. -/
theorem feasible (j : ℕ) (ν κ δ : ℝ) (hk : ν < κ) (hd : 0 ≤ δ) :
    (∃ (t : ℕ → ℝ) (v : ℝ), (∑ i ∈ range j, t i) + v = κ ∧
      (∀ i ∈ range j, 0 ≤ t i ∧ t i ≤ cap ν δ i) ∧
      ν ≤ v ∧ v ≤ 2*ν - 2^(j+1)*δ) ↔
    2^(j+1)*δ ≤ ν ∧ (2^(j+2)-2)*δ ≤ ((j:ℝ)+2)*ν - κ := by
  constructor
  · rintro ⟨t, v, he, ht, hv, hu⟩
    have hs : (∑ i ∈ range j, t i) ≤ ∑ i ∈ range j, cap ν δ i :=
      sum_le_sum (fun i hi => (ht i hi).2)
    constructor
    · linarith
    · linarith [cap_sum ν δ j]
  rintro ⟨hv, hu⟩
  let w := ν - 2^(j+1)*δ
  let A := (∑ i ∈ range j, cap ν δ i) + w
  have hw : 0 ≤ w := sub_nonneg.mpr hv
  have hA : κ - ν ≤ A := by
    dsimp [A, w]
    linarith [cap_sum ν δ j]
  have ha : 0 < A := lt_of_lt_of_le (sub_pos.mpr hk) hA
  let y := (κ-ν)/A
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hk.le) ha.le
  have hy' : y ≤ 1 := (div_le_one ha).mpr hA
  refine ⟨fun i => y * cap ν δ i, ν + y*w, ?_, ?_, ?_, ?_⟩
  · rw [← mul_sum, add_comm ν, ← add_assoc, ← mul_add]
    change y * A + ν = κ
    rw [show y * A = κ-ν from div_mul_cancel₀ _ ha.ne', sub_add_cancel]
  · intro i hi
    have hpow : (2:ℝ)^(i+1) ≤ 2^(j+1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (mem_range.mp hi).le)
    have hc : 0 ≤ cap ν δ i :=
      sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hpow hd).trans hv)
    exact ⟨mul_nonneg hy hc, mul_le_of_le_one_left hc hy'⟩
  · exact le_add_of_nonneg_right (mul_nonneg hy hw)
  · have := mul_le_of_le_one_left hw hy'
    dsimp [w] at *
    linarith

end GrossCrossings.Directional.IterateGap
