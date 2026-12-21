import GrossCrossings.Directional.AtomicHeight
import Mathlib.Data.Nat.Totient

/-!
# Primitive heights averaged over all multipliers

The first coordinate is positive. The second coordinate can have
either sign. If the height exceeds one, a primitive pair has just
one coordinate of maximum absolute value. Its other absolute value
is a reduced residue in the interval from 1 to H−1.
-/

open Finset
open GrossCrossings.Directional.AtomicHeight

namespace GrossCrossings.Directional.AtomicPrimitive

noncomputable def primBox (M : ℕ) : Finset (ℤ × ℤ) :=
  (box M).filter fun v => v.1.natAbs.Coprime v.2.natAbs

theorem mem_primBox {M : ℕ} {v : ℤ × ℤ} :
    v ∈ primBox M ↔ (0 < v.1 ∧ v.2 ≠ 0 ∧ height v ≤ M) ∧
      v.1.natAbs.Coprime v.2.natAbs := by
  rw [primBox, mem_filter, mem_box]

private def edge (H : ℕ) : (Bool × Bool) × ℕ → ℤ × ℤ
  | ((false, false), n) => (H, n)
  | ((false, true), n) => (H, -(n : ℤ))
  | ((true, false), n) => (n, H)
  | ((true, true), n) => (n, -(H : ℤ))

private theorem edge_count {H M : ℕ} (hh : 1 < H) (hm : H ≤ M) :
    ((primBox M).filter fun v => height v = H).card = 4 * H.totient := by
  let S := (univ : Finset (Bool × Bool)) ×ˢ ((range H).filter fun n => H.Coprime n)
  have hc : S.card = 4 * H.totient := by
    unfold S
    rw [card_product]
    have h4 : (univ : Finset (Bool × Bool)).card = 4 := by decide
    rw [h4]
    rfl
  have props : ∀ v ∈ S, 0 < v.2 ∧ v.2 < H ∧ H.Coprime v.2 := by
    intro v hv
    obtain ⟨hn,hc⟩ := mem_filter.mp (mem_product.mp hv).2
    refine ⟨?_, mem_range.mp hn, hc⟩
    by_contra! hz
    rw [show v.2 = 0 by omega, Nat.coprime_zero_right] at hc
    omega
  rw [← hc]
  symm
  apply card_bij (fun v _ => edge H v)
  · rintro ⟨⟨u,s⟩,n⟩ hv
    obtain ⟨hn,hn',hc⟩ := props _ hv
    change 0 < n at hn
    change n < H at hn'
    change H.Coprime n at hc
    rw [mem_filter, mem_primBox]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases u <;> cases s <;> simp only [edge, height] <;> omega
    · cases u <;> cases s <;> simp only [edge, Int.natAbs_neg, Int.natAbs_natCast] <;>
        first | exact hc | exact hc.symm
    · cases u <;> cases s <;> simp only [edge, height] <;> omega
  · rintro ⟨⟨u,s⟩,n⟩ hv ⟨⟨v,t⟩,m⟩ hw he
    obtain ⟨hn,hn',_⟩ := props _ hv
    obtain ⟨hm,hm',_⟩ := props _ hw
    simp only at hn hn' hm hm'
    cases u <;> cases s <;> cases v <;> cases t <;>
      simp [edge] at he ⊢ <;> omega
  · rintro ⟨b,c⟩ hv
    rw [mem_filter, mem_primBox] at hv
    simp only [height] at hv
    obtain ⟨⟨⟨hb,hc,_⟩,hcp⟩,hmax⟩ := hv
    have hne : b.natAbs ≠ c.natAbs := by
      intro he
      rw [he, Nat.coprime_self] at hcp
      omega
    rcases lt_or_gt_of_ne hne with h | h
    · have hrep : ∀ s : Bool, ((true,s), b.natAbs) ∈ S := by
        intro s
        rw [show c.natAbs = H by omega] at hcp
        exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_range.mpr (by omega), hcp.symm⟩⟩
      rcases lt_or_gt_of_ne hc with hs | hs
      · exact ⟨_, hrep true, by simp only [edge, Prod.mk.injEq]; omega⟩
      · exact ⟨_, hrep false, by simp only [edge, Prod.mk.injEq]; omega⟩
    · have hrep : ∀ s : Bool, ((false,s), c.natAbs) ∈ S := by
        intro s
        rw [show b.natAbs = H by omega] at hcp
        exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_range.mpr (by omega), hcp⟩⟩
      rcases lt_or_gt_of_ne hc with hs | hs
      · exact ⟨_, hrep true, by simp only [edge, Prod.mk.injEq]; omega⟩
      · exact ⟨_, hrep false, by simp only [edge, Prod.mk.injEq]; omega⟩

/-- Height one has only the two signed corners. -/
theorem primitive_shell_card {H M : ℕ} (hp : 1 ≤ H) (hm : H ≤ M) :
    ((primBox M).filter fun v => height v = H).card =
      4 * H.totient - (if H = 1 then 2 else 0) := by
  rcases hp.eq_or_lt with he | h
  · subst H
    have hc : ((primBox M).filter fun v => height v = 1) =
        ((box M).filter fun v => height v = 1) := by
      ext v
      simp only [mem_filter, mem_primBox, mem_box]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · rintro ⟨hv, he⟩
        refine ⟨⟨hv, ?_⟩, he⟩
        unfold height at he
        rw [show v.1.natAbs = 1 by omega]
        exact Nat.coprime_one_left _
    rw [hc, shell_card (le_refl 1) hm, Nat.totient_one, if_pos rfl]
  · rw [if_neg h.ne', Nat.sub_zero]
    exact edge_count h hm

variable {W : Type*} [AddCommMonoid W]

theorem primitive_box_sum (M : ℕ) (w : ℕ → W) :
    ∑ v ∈ primBox M, w (height v) =
      ∑ h ∈ Icc 1 M, (4 * h.totient - (if h = 1 then 2 else 0)) • w h := by
  have hs : ∀ v ∈ primBox M, height v ∈ Icc 1 M := by
    intro v hv
    obtain ⟨⟨hb, _, hm⟩,_⟩ := mem_primBox.mp hv
    exact mem_Icc.mpr ⟨by unfold height; omega, hm⟩
  rw [← sum_fiberwise_of_maps_to' hs w]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_const, primitive_shell_card (mem_Icc.mp hh).1 (mem_Icc.mp hh).2]

variable {P M : ℕ} [Fact P.Prime]

/-- Impose primitivity *before* grouping the centered congruence pairs
by multiplier. This is the version used for reduced directions. -/
theorem primitive_multiplier_sum (hM : M < P) (w : ℕ → W) :
    (∑ a ∈ (univ : Finset (ZMod P)).erase 0,
        ∑ v ∈ (relations a M).filter (fun v => v.1.natAbs.Coprime v.2.natAbs),
            w (height v)) =
      ∑ h ∈ Icc 1 M, (4 * h.totient - (if h = 1 then 2 else 0)) • w h := by
  let f (v : ℤ × ℤ) : ZMod P := (v.2 : ZMod P) / v.1
  have hn {n : ℤ} (hn : n ≠ 0) (hs : n.natAbs < P) : (n : ZMod P) ≠ 0 := by
    intro h
    have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp h)
    exact (not_le.mpr hs) (Nat.le_of_dvd (by omega) hd)
  have nz (v : ℤ × ℤ) (hv : v ∈ box M) :
      (v.1 : ZMod P) ≠ 0 ∧ (v.2 : ZMod P) ≠ 0 := by
    obtain ⟨hb, hc, hh⟩ := mem_box.mp hv
    unfold height at hh
    exact ⟨hn hb.ne' (by omega), hn hc (by omega)⟩
  have hf : ∀ v ∈ primBox M, f v ∈ (univ : Finset (ZMod P)).erase 0 := by
    intro v hv
    obtain ⟨hb,hc⟩ := nz v (mem_filter.mp hv).1
    exact mem_erase.mpr ⟨div_ne_zero hc hb, mem_univ _⟩
  have hr (a : ZMod P) :
      (relations a M).filter (fun v => v.1.natAbs.Coprime v.2.natAbs) =
      (primBox M).filter (fun v => f v = a) := by
    ext v
    simp only [relations, primBox, mem_filter]
    by_cases hv : v ∈ box M
    · simp only [hv, true_and, f, div_eq_iff (nz v hv).1, and_comm]
    · simp only [hv, false_and]
  simp_rw [hr]
  rw [sum_fiberwise_of_maps_to hf]
  exact primitive_box_sum M w

end GrossCrossings.Directional.AtomicPrimitive
