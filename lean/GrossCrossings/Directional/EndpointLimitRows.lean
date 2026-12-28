import GrossCrossings.Directional.EndpointLimitPair
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Integer rows and the exact frequency decomposition at the endpoint

Each row carries its own positive odd determinant. The three frequency
bands use the reduced denominator, including denominator one for j = 0.
-/

namespace GrossCrossings.Directional.EndpointLimit

open Finset
noncomputable section

structure Row where
  a : ℤ
  b : ℤ
  u : ℤ
  x : ℤ
  y : ℤ
  d : ℕ
  pos : 0 < d
  odd : Odd d
  det : a*b - u^2 = d

namespace Row

def Q (r : Row) : ℤ := r.b*r.x^2 - 2*r.u*r.x*r.y + r.a*r.y^2

def hit (r : Row) (p : ℕ) : Prop := (r.d : ℤ) ∣ 2*(p : ℤ) + r.Q

instance (r : Row) (p : ℕ) : Decidable (r.hit p) := by unfold hit; infer_instance

def selected (r : Row) : Prop :=
  (r.a : ZMod 3) = -1 ∧ (r.b : ZMod 3) = -1 ∧ (r.u : ZMod 3) ≠ 0

theorem localRow (r : Row) {p : ℕ} (hs : r.selected) (hh : r.hit p) : LocalRow p := by
  obtain ⟨ha,hb,hu⟩ := hs
  have hu2 : (r.u : ZMod 3)^2 = 1 :=
    (by decide : ∀ z : ZMod 3, z ≠ 0 → z^2 = 1) _ hu
  have hd : ((3:ℕ):ℤ) ∣ (r.d : ℤ) := by
    rw [← r.det, ← ZMod.intCast_zmod_eq_zero_iff_dvd _ 3]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, ha, hb, hu2]
    ring
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (dvd_trans hd hh)
  refine ⟨r.a,r.b,r.u,r.x,r.y,ha,hb,hu,?_⟩
  simpa [Q] using he

def phase (r : Row) (p : ℕ) : ZMod r.d :=
  (p : ZMod r.d) + (2 : ZMod r.d)⁻¹ * (r.Q : ZMod r.d)

theorem phase_zero (r : Row) (p : ℕ) : r.phase p = 0 ↔ r.hit p := by
  let : NeZero r.d := ⟨r.pos.ne'⟩
  have ht : (2 : ZMod r.d) * (2 : ZMod r.d)⁻¹ = 1 := by
    simpa only [Nat.cast_two] using ZMod.coe_mul_inv_eq_one 2 r.odd.coprime_two_left
  have hu : IsUnit (2 : ZMod r.d) := IsUnit.of_mul_eq_one _ ht
  have he : 2 * r.phase p = ((2*(p:ℤ) + r.Q : ℤ) : ZMod r.d) := by
    unfold phase
    rw [mul_add, ← mul_assoc, ht, one_mul]
    push_cast
    rfl
  rw [hit, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← he]
  exact ⟨fun h => by rw [h, mul_zero], fun h => hu.mul_left_cancel (h.trans (mul_zero _).symm)⟩

def wave (r : Row) (p : ℕ) (j : ZMod r.d) : ℂ :=
  letI : NeZero r.d := ⟨r.pos.ne'⟩
  ZMod.stdAddChar (j * r.phase p)

def denominator (r : Row) (j : ZMod r.d) : ℕ := r.d / r.d.gcd j.val

def band (r : Row) (p : ℕ) (take : ℝ → Bool) : ℂ :=
  letI : NeZero r.d := ⟨r.pos.ne'⟩
  (∑ j : ZMod r.d, if take (r.denominator j) then r.wave p j else 0) / r.d

/-- The exact three-band decomposition. The constant coefficient
is in the first band whenever z is at least one. -/
theorem split (r : Row) (p : ℕ) (z H : ℝ) (hz : z ≤ H) :
    (if r.hit p then (1:ℂ) else 0) =
      r.band p (fun d => decide (d ≤ z)) +
      r.band p (fun d => decide (z < d ∧ d ≤ H)) +
      r.band p (fun d => decide (H < d)) := by
  let : NeZero r.d := ⟨r.pos.ne'⟩
  have ht : (∑ j : ZMod r.d, r.wave p j) / r.d =
      (if r.hit p then (1:ℂ) else 0) := by
    unfold wave
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar r.d), ZMod.card]
    simp only [phase_zero]
    split
    · simp only [div_self (by exact_mod_cast r.pos.ne' : (r.d : ℂ) ≠ 0)]
    · simp
  rw [← ht, band, band, band, ← add_div, ← add_div, ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases h : (r.denominator j : ℝ) ≤ z
  · simp [h, not_lt.mpr h, not_lt.mpr (h.trans hz)]
  by_cases h' : (r.denominator j : ℝ) ≤ H
  · simp [h, h', lt_of_not_ge h, not_lt.mpr h']
  simp [h, h', lt_of_not_ge h']

end Row

/-- Two of the 26 nonzero triples survive the fixed restriction. -/
theorem classes_mod_three :
    ((univ : Finset (ZMod 3 × ZMod 3 × ZMod 3)).filter
      (fun v => v ≠ (0,0,0))).card = 26 ∧
    ((univ : Finset (ZMod 3 × ZMod 3 × ZMod 3)).filter
      (fun v => v.1 = -1 ∧ v.2.1 = -1 ∧ v.2.2 ≠ 0)).card = 2 := by
  decide

/-- The complete local mass, including the orthogonality factor three. -/
theorem local_factor (p e : ZMod 3) (hp : p ≠ 0) (he : e ≠ 0) :
    ((((univ : Finset (ZMod 3 × ZMod 3 × ZMod 3)).filter
        (fun v => v.1 = -1 ∧ v.2.1 = -1 ∧ v.2.2 ≠ 0)).card : ℝ) /
      ((univ : Finset (ZMod 3 × ZMod 3 × ZMod 3)).filter (fun v => v ≠ (0,0,0))).card) *
    (3 * (((univ : Finset (ZMod 3 × ZMod 3)).filter
      (fun z => 2*p - (z.1+e*z.2)^2 = 0)).card : ℝ) /
      (univ : Finset (ZMod 3 × ZMod 3)).card) =
    if p = 2 then 2/13 else 0 := by
  rw [classes_mod_three.1, classes_mod_three.2, PrimeBump.counts_mod_three p e he]
  rw [show (univ : Finset (ZMod 3 × ZMod 3)).card = 9 by decide]
  split <;> norm_num [hp]

end
end GrossCrossings.Directional.EndpointLimit
