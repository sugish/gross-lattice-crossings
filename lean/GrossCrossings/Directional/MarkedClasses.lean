import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel shortest representatives of two marked classes

The mark q modulo N has order N, and a is a unit modulo N. If shortest
representatives of q and a q lie on one line, their signed coefficients
along its primitive generator are centered units related by multiplication
by a. Neither representative is assumed primitive. The squared length H
only needs to be positive off zero and homogeneous along integral rays.
-/

namespace GrossCrossings.Directional.MarkedClasses

abbrev Vec := ℤ × ℤ

def Same (N : ℤ) (u q : Vec) : Prop :=
  u.1 ≡ q.1 [ZMOD N] ∧ u.2 ≡ q.2 [ZMOD N]

def Full (N : ℤ) (q : Vec) : Prop :=
  ∀ d : ℤ, Same N (d • q) 0 → N ∣ d

def Shortest (N : ℤ) (H : Vec → ℝ) (q u : Vec) : Prop :=
  Same N u q ∧ ∀ v, Same N v q → H u ≤ H v

variable {N a k l : ℤ} {q u v w : Vec} {H : Vec → ℝ}

theorem Same.trans (h : Same N u v) (h' : Same N v w) : Same N u w :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem Same.symm (h : Same N u v) : Same N v u := ⟨h.1.symm, h.2.symm⟩

theorem Same.smul (h : Same N u v) (k : ℤ) : Same N (k • u) (k • v) :=
  ⟨h.1.mul_left k, h.2.mul_left k⟩

private theorem same_scalar (h : k ≡ l [ZMOD N]) (u : Vec) :
    Same N (k • u) (l • u) := ⟨h.mul_right _, h.mul_right _⟩

private theorem scale_twice (i j : ℤ) (z : Vec) : i • (j • z) = (i*j) • z :=
  Prod.ext (mul_assoc i j z.1).symm (mul_assoc i j z.2).symm

private theorem scale_zero (z : Vec) : (0 : ℤ) • z = 0 :=
  Prod.ext (zero_mul z.1) (zero_mul z.2)

theorem Full.smul (hq : Full N q) (ha : IsCoprime a N) : Full N (a • q) := by
  intro d hd
  rw [scale_twice] at hd
  exact ha.symm.dvd_of_dvd_mul_right (hq _ hd)

theorem Full.ne (hq : Full N q) (hN : 2 < N) (hu : Same N u q) : u ≠ 0 := by
  rintro rfl
  have h1 := hq 1 (by rw [show (1:ℤ) • q = q from Prod.ext (one_mul q.1) (one_mul q.2)]; exact hu.symm)
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h1 (by omega)
  omega

/-- The content of any lift of an order-N mark is a unit modulo N. -/
theorem Full.factor (hq : Full N q) (hN : 0 < N) (h : Same N (k • w) q) :
    IsCoprime k N := by
  let g : ℤ := Int.gcd k N
  obtain ⟨x, hx⟩ : g ∣ k := Int.gcd_dvd_left _ _
  obtain ⟨y, hy⟩ : g ∣ N := Int.gcd_dvd_right _ _
  have hz : y*k ≡ 0 [ZMOD N] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-x, ?_⟩
    rw [hx, hy]
    ring
  have hd : N ∣ y := by
    apply hq
    have e := h.symm.smul y
    rw [scale_twice] at e
    exact e.trans (by simpa only [scale_zero] using same_scalar hz w)
  obtain ⟨t, ht⟩ := hd
  have e : g*t = 1 := by
    apply mul_left_cancel₀ hN.ne'
    calc
      N * (g * t) = g * (N * t) := by ring
      _ = g * y := by rw [ht]
      _ = N * 1 := by rw [← hy, mul_one]
  unfold g at e
  rw [Int.gcd_eq_gcd_ab] at e
  refine ⟨k.gcdA N*t, k.gcdB N*t, ?_⟩
  linear_combination e

/-- Orient the common line along the first vector and retain the sign
of the second coefficient. -/
theorem primitive_line (hu : u ≠ 0) (hp : u.1*v.2 = u.2*v.1) :
    ∃ (w : Vec) (k l : ℤ), IsCoprime w.1 w.2 ∧ 0 < k ∧ u = k • w ∧ v = l • w := by
  let k : ℤ := Int.gcd u.1 u.2
  obtain ⟨x, hx⟩ : k ∣ u.1 := Int.gcd_dvd_left _ _
  obtain ⟨y, hy⟩ : k ∣ u.2 := Int.gcd_dvd_right _ _
  have hk : k ≠ 0 := by
    intro hk
    rw [hk, zero_mul] at hx hy
    exact hu (Prod.ext hx hy)
  let r := u.1.gcdA u.2
  let s := u.1.gcdB u.2
  have hxy : r*x + s*y = 1 := by
    apply mul_left_cancel₀ hk
    have e : k = u.1*r + u.2*s := Int.gcd_eq_gcd_ab _ _
    rw [hx, hy] at e
    linear_combination -e
  have hp' : x*v.2 = y*v.1 := by
    rw [hx, hy, mul_assoc, mul_assoc] at hp
    exact mul_left_cancel₀ hk hp
  refine ⟨(x,y), k, r*v.1+s*v.2, ⟨r,s,hxy⟩, ?_, Prod.ext hx hy, ?_⟩
  · exact lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hk)
  · apply Prod.ext
    · change v.1 = (r*v.1+s*v.2)*x
      linear_combination -v.1*hxy - s*hp'
    · change v.2 = (r*v.1+s*v.2)*y
      linear_combination -v.2*hxy + r*hp'

theorem cancel_primitive (hw : IsCoprime w.1 w.2)
    (h : Same N (l • w) (k • w)) : l ≡ k [ZMOD N] := by
  obtain ⟨r,s,e⟩ := hw
  have hx : l*w.1 ≡ k*w.1 [ZMOD N] := h.1
  have hy : l*w.2 ≡ k*w.2 [ZMOD N] := h.2
  have hz := (hx.mul_left r).add (hy.mul_left s)
  rwa [show r*(l*w.1)+s*(l*w.2) = l by linear_combination l*e,
    show r*(k*w.1)+s*(k*w.2) = k by linear_combination k*e] at hz

/-- Moving by one period in either direction bounds the coefficient.
The unit condition excludes an endpoint for N greater than two. -/
theorem centered (hN : 2 < N) (hq : Full N q)
    (hh : ∀ (j : ℤ) (z : Vec), H (j • z) = (j : ℝ)^2 * H z)
    (hw : 0 < H w) (h : Shortest N H q (k • w)) : 0 < |k| ∧ 2*|k| < N := by
  have hk : k ≠ 0 := fun he => hq.ne hN h.1 (by rw [he, scale_zero])
  have hb (j : ℤ) (hj : j ≡ k [ZMOD N]) : k^2 ≤ j^2 := by
    have he := h.2 _ ((same_scalar hj w).trans h.1)
    rw [hh, hh] at he
    exact_mod_cast le_of_mul_le_mul_right he hw
  have h₁ := hb (k-N) (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩)
  have h₂ := hb (k+N) (Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩)
  have hn : 0 < N := by omega
  have hi : 2*k ≤ N := le_of_mul_le_mul_left (by nlinarith only [h₁]) hn
  have lo : -N ≤ 2*k := le_of_mul_le_mul_left (by nlinarith only [h₂]) hn
  refine ⟨abs_pos.mpr hk, ?_⟩
  by_contra! e
  have hd : N ∣ 2*k := by
    rcases le_total 0 k with hp | hp
    · rw [abs_of_nonneg hp] at e
      exact ⟨1, by omega⟩
    · rw [abs_of_nonpos hp] at e
      exact ⟨-1, by omega⟩
  have hd' : N ∣ 2 := (hq.factor hn h.1).symm.dvd_of_dvd_mul_right hd
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd' (by omega)
  omega

/-- Every parallel pair has signed centered unit coefficients
k and l along a primitive line, with l congruent to a*k. -/
theorem parallel (hN : 2 < N) (hq : Full N q) (ha : IsCoprime a N)
    (hh : ∀ (j : ℤ) (z : Vec), H (j • z) = (j : ℝ)^2 * H z)
    (hpos : ∀ z, z ≠ 0 → 0 < H z)
    (hu : Shortest N H q u) (hv : Shortest N H (a • q) v)
    (hp : u.1*v.2 = u.2*v.1) :
    ∃ (w : Vec) (k l : ℤ), IsCoprime w.1 w.2 ∧ u = k • w ∧ v = l • w ∧
      IsCoprime k N ∧ IsCoprime l N ∧ 0 < k ∧ 2*k < N ∧ 0 < |l| ∧ 2*|l| < N ∧
      l ≡ a*k [ZMOD N] := by
  have hu₀ := hq.ne hN hu.1
  obtain ⟨w,k,l,hw,hk,rfl,rfl⟩ := primitive_line hu₀ hp
  have hw₀ : w ≠ 0 := fun e => hu₀ (by rw [e]; exact Prod.ext (mul_zero k) (mul_zero k))
  have hn : 0 < N := by omega
  have hx := centered hN hq hh (hpos w hw₀) hu
  rw [abs_of_pos hk] at hx
  have hy := centered hN (hq.smul ha) hh (hpos w hw₀) hv
  refine ⟨w,k,l,hw,rfl,rfl,hq.factor hn hu.1,(hq.smul ha).factor hn hv.1,
    hk,hx.2,hy.1,hy.2,cancel_primitive hw ?_⟩
  rw [← scale_twice]
  exact hv.1.trans (hu.1.smul a).symm

end GrossCrossings.Directional.MarkedClasses
