import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# The centered root of a scaled square modulo an odd prime

Among nonzero classes p for which c p is a square, the absolute value
of the centered root visits each integer from 1 to (q-1)/2 once.
The inverse sends n to n²/c.  For the family 24 b = q + 25 we take
c = -4 b.  All counts here are of residue classes, without prime weights.
-/

namespace GrossCrossings.Directional.AtomRoot

open scoped Classical

variable {q : ℕ} [Fact q.Prime]

/-- Nonzero classes p for which the equation T² = c p is soluble. -/
noncomputable def allowed (c : ZMod q) : Finset (ZMod q) :=
  Finset.univ.filter fun p => p ≠ 0 ∧ IsSquare (c * p)

@[simp] theorem mem_allowed {c p : ZMod q} :
    p ∈ allowed c ↔ p ≠ 0 ∧ IsSquare (c * p) := by
  simp [allowed]

/-- The default outside the square locus has no role in the count. -/
noncomputable def center (c p : ZMod q) : ℕ :=
  if h : IsSquare (c * p) then h.choose.valMinAbs.natAbs else 0

private theorem center_neg (hq : q % 2 = 1) (t : ZMod q) :
    (-t).valMinAbs.natAbs = t.valMinAbs.natAbs := by
  obtain ⟨he,hl,hu⟩ := (ZMod.valMinAbs_spec t t.valMinAbs).mp rfl
  have h : (-t).valMinAbs = -t.valMinAbs := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    exact ⟨by rw [Int.cast_neg, ← he], by omega, by omega⟩
  rw [h, Int.natAbs_neg]

/-- Either square root yields the same absolute centered representative. -/
theorem center_eq (hq : q % 2 = 1) {c p t : ZMod q} (ht : t ^ 2 = c * p) :
    center c p = t.valMinAbs.natAbs := by
  have hs : IsSquare (c * p) := ⟨t, by rw [← ht, sq]⟩
  rw [center, dif_pos hs]
  have he : hs.choose ^ 2 = t ^ 2 := by rw [ht, sq, ← hs.choose_spec]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · rw [h]
  · rw [h, center_neg hq]

/-- The centered value is itself a root in the positive half interval. -/
theorem center_spec (hq : q % 2 = 1) {c p : ZMod q} (hc : c ≠ 0)
    (hp : p ∈ allowed c) :
    center c p ∈ Set.Ioc 0 ((q - 1) / 2) ∧ (center c p : ZMod q) ^ 2 = c * p := by
  obtain ⟨hp, t, ht⟩ := mem_allowed.mp hp
  obtain ⟨he,hl,hu⟩ := (ZMod.valMinAbs_spec t t.valMinAbs).mp rfl
  have hn : t.valMinAbs ≠ 0 := by
    intro h
    exact mul_ne_zero hc hp (by rw [ht,he,h,Int.cast_zero,mul_zero])
  rw [center_eq hq (show t ^ 2 = c * p by rw [ht, sq])]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have h : ((t.valMinAbs.natAbs : ℤ) : ZMod q) ^ 2 = (t.valMinAbs : ZMod q) ^ 2 := by
    rw [← Int.cast_pow, ← Int.cast_pow, Int.natCast_natAbs, sq_abs]
  rw [Int.cast_natCast, ← he, sq t, ← ht] at h
  exact h

/-- On the positive half interval n ↦ n²/c is a right inverse. -/
theorem inverse_spec (hq : q % 2 = 1) {c : ZMod q} (hc : c ≠ 0)
    {n : ℕ} (hn : n ∈ Set.Ioc 0 ((q - 1) / 2)) :
    (n : ZMod q) ^ 2 / c ∈ allowed c ∧ center c ((n : ZMod q) ^ 2 / c) = n := by
  obtain ⟨hl, hu⟩ := hn
  have hn0 : (n : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hl (by omega)
  have he : (n : ZMod q) ^ 2 = c * ((n : ZMod q) ^ 2 / c) := by
    rw [mul_div_cancel₀ _ hc]
  have hv : (n : ZMod q).valMinAbs = (n : ℤ) := by
    exact (ZMod.valMinAbs_spec _ _).mpr ⟨by rw [Int.cast_natCast], by omega, by omega⟩
  exact ⟨mem_allowed.mpr ⟨div_ne_zero (pow_ne_zero _ hn0) hc,
    n, by rw [← he, sq]⟩, by rw [center_eq hq he, hv, Int.natAbs_natCast]⟩

theorem center_bijOn (hq : q % 2 = 1) {c : ZMod q} (hc : c ≠ 0) :
    Set.BijOn (center c) (↑(allowed c) : Set (ZMod q)) (Set.Ioc 0 ((q - 1) / 2)) := by
  refine ⟨fun _ hp => (center_spec hq hc hp).1, ?_, ?_⟩
  · intro p hp r hr he
    apply mul_left_cancel₀ hc
    rw [← (center_spec hq hc hp).2, ← (center_spec hq hc hr).2, he]
  · intro n hn
    exact ⟨(n : ZMod q) ^ 2 / c, inverse_spec hq hc hn⟩

/-- Each height occurs exactly once, including the upper endpoint. -/
theorem card_center_le (hq : q % 2 = 1) {c : ZMod q} (hc : c ≠ 0)
    {n : ℕ} (hn : n ≤ (q - 1) / 2) :
    ((allowed c).filter fun p => center c p ≤ n).card = n := by
  have hb := center_bijOn hq hc
  have he : (Finset.Ioc 0 n).card = n := by simp
  refine Eq.trans ?_ he
  apply Finset.card_bij (fun p _ => center c p)
  · intro p hp
    obtain ⟨hp, ht⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Ioc.mpr ⟨(hb.mapsTo hp).1, ht⟩
  · intro p hp r hr
    exact hb.injOn (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hr).1
  · intro t ht
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp ht
    obtain ⟨p, hp, he⟩ := hb.surjOn ⟨hl, hu.trans hn⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, he ▸ hu⟩, he⟩

theorem card_allowed (hq : q % 2 = 1) {c : ZMod q} (hc : c ≠ 0) :
    (allowed c).card = (q - 1) / 2 := by
  have h := card_center_le hq hc (le_refl ((q - 1) / 2))
  rw [Finset.filter_true_of_mem (fun _ hp => (center_spec hq hc hp).1.2)] at h
  exact h

/-- The coefficient of p in the family with W = 5. -/
def fiveCoeff (q : ℕ) : ZMod q := -4 * (((q + 25) / 24 : ℕ) : ZMod q)

theorem five_coeff_ne_zero (hq : q % 24 = 23) : fiveCoeff q ≠ 0 := by
  have hb : 24 * ((q + 25) / 24) = q + 25 := by omega
  have he := congrArg (fun x : ℕ => (x : ZMod q)) hb
  push_cast at he
  rw [ZMod.natCast_self, zero_add] at he
  have hf : (5 : ZMod q) ≠ 0 := by
    have h : ((5 : ℕ) : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact_mod_cast h
  intro h
  apply pow_ne_zero 2 hf
  calc
    _ = 25 := by ring
    _ = -6 * fiveCoeff q := by rw [← he, fiveCoeff]; ring
    _ = 0 := by rw [h,mul_zero]

theorem five_bijOn (hq : q % 24 = 23) :
    Set.BijOn (center (fiveCoeff q)) (↑(allowed (fiveCoeff q)) : Set (ZMod q))
      (Set.Ioc 0 ((q - 1) / 2)) :=
  center_bijOn (by omega) (five_coeff_ne_zero hq)

end GrossCrossings.Directional.AtomRoot
