import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summing over the nonzero multipliers at prime level

We fix the sign of the first coordinate only. In the box with radius
(P - 1) / 2 this is the centered convention for the two signed
residue classes. Every pair belongs to exactly one multiplier.
Grouping the sum by the maximum of the absolute coordinates gives
a formula for any weight, in particular for atomic weights in any
dimension.
-/

open Finset

namespace GrossCrossings.Directional.AtomicHeight

def height (v : ℤ × ℤ) : ℕ := max v.1.natAbs v.2.natAbs

noncomputable def box (M : ℕ) : Finset (ℤ × ℤ) :=
  Icc 1 (M : ℤ) ×ˢ (Icc (-(M : ℤ)) M).erase 0

theorem mem_box {M : ℕ} {v : ℤ × ℤ} :
    v ∈ box M ↔ 0 < v.1 ∧ v.2 ≠ 0 ∧ height v ≤ M := by
  simp only [box, mem_product, mem_Icc, mem_erase, height, max_le_iff]
  omega

theorem card_box (M : ℕ) : (box M).card = M * (2 * M) := by
  have hz : (0 : ℤ) ∈ Icc (-(M : ℤ)) M := mem_Icc.mpr (by omega)
  rw [box, card_product, card_erase_of_mem hz, Int.card_Icc, Int.card_Icc]
  congr 1 <;> omega

/-- The shell cardinality includes both signs of the second coordinate. -/
theorem shell_card {H M : ℕ} (hp : 1 ≤ H) (hm : H ≤ M) :
    ((box M).filter fun v => height v = H).card = 4 * H - 2 := by
  have hs : box (H-1) ⊆ box H := by
    intro v hv
    simp only [mem_box] at hv ⊢
    omega
  have he : ((box M).filter fun v => height v = H) = box H \ box (H-1) := by
    ext v
    simp only [mem_filter, mem_sdiff, mem_box]
    omega
  rw [he, card_sdiff_of_subset hs, card_box, card_box]
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show H ≠ 0 by omega)
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
  have h1 : (h+1)*(2*(h+1)) = h*(2*h)+(4*h+2) := by ring
  omega

variable {W : Type*} [AddCommMonoid W]

theorem box_sum (M : ℕ) (w : ℕ → W) :
    ∑ v ∈ box M, w (height v) = ∑ h ∈ Icc 1 M, (4*h-2) • w h := by
  have hs : ∀ v ∈ box M, height v ∈ Icc 1 M := by
    intro v hv
    obtain ⟨hv, _, hm⟩ := mem_box.mp hv
    exact mem_Icc.mpr ⟨by unfold height; omega, hm⟩
  rw [← sum_fiberwise_of_maps_to' hs w]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_const, shell_card (mem_Icc.mp hh).1 (mem_Icc.mp hh).2]

variable {P M : ℕ} [Fact P.Prime]

private theorem cast_ne {n : ℤ} (hn : n ≠ 0) (hs : n.natAbs < P) :
    (n : ZMod P) ≠ 0 := by
  intro h
  have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp h)
  exact (not_le.mpr hs) (Nat.le_of_dvd (by omega) hd)

/-- Solutions in the signed box of c = a b mod P. -/
noncomputable def relations (a : ZMod P) (M : ℕ) : Finset (ℤ × ℤ) :=
  (box M).filter fun v => (v.2 : ZMod P) = a * v.1

/-- The finite averaging identity. For the full centered range take
M = (P-1)/2 and for a lower cutoff take any smaller M. -/
theorem multiplier_sum (hM : M < P) (w : ℕ → W) :
    (∑ a ∈ (univ : Finset (ZMod P)).erase 0,
        ∑ v ∈ relations a M, w (height v)) =
      ∑ h ∈ Icc 1 M, (4*h-2) • w h := by
  let f (v : ℤ × ℤ) : ZMod P := (v.2 : ZMod P) / v.1
  have nz (v : ℤ × ℤ) (hv : v ∈ box M) :
      (v.1 : ZMod P) ≠ 0 ∧ (v.2 : ZMod P) ≠ 0 := by
    obtain ⟨hb, hc, hh⟩ := mem_box.mp hv
    unfold height at hh
    exact ⟨cast_ne hb.ne' (by omega), cast_ne hc (by omega)⟩
  have hf : ∀ v ∈ box M, f v ∈ (univ : Finset (ZMod P)).erase 0 := by
    intro v hv
    exact mem_erase.mpr ⟨div_ne_zero (nz v hv).2 (nz v hv).1, mem_univ _⟩
  have hr (a : ZMod P) : relations a M = (box M).filter (fun v => f v = a) := by
    ext v
    simp only [relations, mem_filter]
    exact and_congr_right fun hv => (div_eq_iff (nz v hv).1).symm
  simp_rw [hr]
  rw [sum_fiberwise_of_maps_to hf]
  exact box_sum M w

/-- At most 2 M² multipliers admit a signed short relation of height ≤ M.
This counts exceptional multipliers regardless of multiplicity. -/
theorem short_multiplier_bound (hM : M < P) :
    (((univ : Finset (ZMod P)).erase 0).filter fun a =>
      (relations a M).Nonempty).card ≤ 2 * M ^ 2 := by
  let f (v : ℤ × ℤ) : ZMod P := (v.2 : ZMod P) / v.1
  have hs : (((univ : Finset (ZMod P)).erase 0).filter fun a =>
      (relations a M).Nonempty) ⊆ (box M).image f := by
    intro a ha
    obtain ⟨v, hv⟩ := (mem_filter.mp ha).2
    obtain ⟨hbox, hrel⟩ := mem_filter.mp hv
    obtain ⟨hb, _, hh⟩ := mem_box.mp hbox
    unfold height at hh
    have hb0 : (v.1 : ZMod P) ≠ 0 := cast_ne hb.ne' (by omega)
    exact mem_image.mpr ⟨v, hbox, (div_eq_iff hb0).mpr hrel⟩
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [card_box]
  exact le_of_eq (by ring)

/-- The determinant of two relations for the same multiplier vanishes
modulo P, without requiring an inverse modulo P. -/
theorem det_dvd {n : ℕ} {a : ZMod n} {v u : ℤ × ℤ}
    (hv : (v.2 : ZMod n) = a * v.1) (hu : (u.2 : ZMod n) = a * u.1) :
    (n : ℤ) ∣ v.1 * u.2 - v.2 * u.1 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, hv, hu]
  ring

/-- Off the shortest line, every further independent relation pays
a reciprocal height cost. -/
theorem det_height {n : ℕ} {a : ZMod n} {v u : ℤ × ℤ}
    (hv : (v.2 : ZMod n) = a * v.1) (hu : (u.2 : ZMod n) = a * u.1)
    (hind : v.1 * u.2 ≠ v.2 * u.1) :
    n ≤ 2 * height v * height u := by
  have hd := Int.natAbs_dvd_natAbs.mpr (det_dvd hv hu)
  have hn : 0 < (v.1 * u.2 - v.2 * u.1).natAbs := by omega
  calc
    n ≤ (v.1 * u.2 - v.2 * u.1).natAbs := Nat.le_of_dvd hn hd
    _ ≤ (v.1 * u.2).natAbs + (v.2 * u.1).natAbs := by omega
    _ ≤ height v * height u + height v * height u := by
      rw [Int.natAbs_mul, Int.natAbs_mul]
      exact Nat.add_le_add (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))
        (Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _))
    _ = _ := by ring

/-- Shell weights split into two adjacent ordinary p-series. -/
theorem shell_split {d : ℕ} (hd : 2 ≤ d) (h : ℕ) :
    ((4*h-2 : ℕ) : ℝ) / (h : ℝ)^d =
      4 * (1 / (h : ℝ)^(d-1)) - 2 * (1 / (h : ℝ)^d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hm : m ≠ 0 := by omega
  rw [Nat.succ_sub_one, pow_succ]
  by_cases h0 : h = 0
  · simp [h0, hm]
  have hh : (h : ℝ) ≠ 0 := by exact_mod_cast h0
  rw [Nat.cast_sub (by omega : 2 ≤ 4*h), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  field_simp

/-- The exact transition for the inverse-power model that results from
the multiplier count. No asymptotic lattice-counting input is used. -/
theorem shell_summable_iff {d : ℕ} (hd : 2 ≤ d) :
    Summable (fun h : ℕ => ((4*h-2 : ℕ) : ℝ) / (h : ℝ)^d) ↔ 2 < d := by
  simp_rw [shell_split hd]
  have hi : Summable (fun h : ℕ => (1 : ℝ) / (h : ℝ)^d) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have he : 1 < d-1 ↔ 2 < d := by omega
  constructor
  · intro h
    apply he.mp
    apply Real.summable_one_div_nat_pow.mp
    have hh := (h.add (hi.mul_left 2)).mul_left ((4 : ℝ)⁻¹)
    simpa only [sub_add_cancel, inv_mul_cancel_left₀ (show (4 : ℝ) ≠ 0 by norm_num)] using hh
  · intro h
    have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)^(d-1)) :=
      Real.summable_one_div_nat_pow.mpr (he.mpr h)
    exact (hs.mul_left 4).sub (hi.mul_left 2)

/-- Double counting the model over all nonzero multipliers of a prime.
In dimension two this is four times the harmonic sum up to a bounded
correction. -/
theorem reciprocal_multiplier_sum {d : ℕ} (hd : 2 ≤ d) (hM : M < P) :
    (∑ a ∈ (univ : Finset (ZMod P)).erase 0,
        ∑ v ∈ relations a M, (1 : ℝ) / (height v : ℝ)^d) =
       4 * (∑ h ∈ Icc 1 M, (1 : ℝ) / (h : ℝ)^(d-1)) -
       2 * (∑ h ∈ Icc 1 M, (1 : ℝ) / (h : ℝ)^d) := by
  rw [multiplier_sum hM (fun n => (1 : ℝ) / (n : ℝ)^d), mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [nsmul_eq_mul, mul_one_div, shell_split hd]

end GrossCrossings.Directional.AtomicHeight
