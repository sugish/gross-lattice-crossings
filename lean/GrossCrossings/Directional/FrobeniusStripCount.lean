import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod

/-!
# A short strip of nonzero residues

A full interval of representatives breaks into gcd-many blocks. Each
block covers the multiples of the gcd once. Restricting the input to
multiples of a divisor of the modulus gives the same statement at a
smaller modulus, with both endpoints of the strip accounted for.
-/

open Finset

namespace GrossCrossings.Directional.FrobeniusStripCount

/-- Representatives in the positive strip of width `L`, excluding residue zero. -/
def strip (q t L : ℕ) : Finset ℕ :=
  (Icc 1 q).filter fun a => 1 ≤ t*a%q ∧ t*a%q ≤ L

private theorem mem_scaled {k u v a L : ℕ} (hk : 0 < k) :
    a ∈ strip (k*v) (k*u) L ↔ a < k*v ∧ (u*a)%v ∈ Icc 1 (L/k) := by
  have hpos : 1 ≤ k * (u*a%v) ↔ 1 ≤ u*a%v :=
    Nat.mul_pos_iff_of_pos_left hk
  simp only [strip, mem_filter, mem_Icc, Nat.mul_assoc, Nat.mul_mod_mul_left,
    hpos, Nat.le_div_iff_mul_le hk, Nat.mul_comm (u*a%v) k]
  constructor
  · rintro ⟨⟨_, ha⟩, h, hL⟩
    refine ⟨lt_of_le_of_ne ha ?_, h, hL⟩
    rintro rfl
    simp [← Nat.mul_assoc] at h
  · rintro ⟨ha, h, hL⟩
    refine ⟨⟨?_, ha.le⟩, h, hL⟩
    by_contra! hz
    have : a = 0 := by omega
    simp [this] at h

private theorem count_scaled {k u v L : ℕ} (hk : 0 < k) (hv : 0 < v)
    (huv : u.Coprime v) (hlt : L < k*v) :
    (strip (k*v) (k*u) L).card = k * (L/k) := by
  let f (a : ℕ) := (a/v, u*a%v)
  have inj : Function.Injective f := by
    intro a b h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have hr : a % v = b % v := Nat.ModEq.cancel_left_of_coprime huv.symm h₂
    calc
      a = a % v + v * (a/v) := (Nat.mod_add_div ..).symm
      _ = b % v + v * (b/v) := by rw [hr, h₁]
      _ = b := Nat.mod_add_div ..
  have hall : (range (k*v)).image f = range k ×ˢ range v := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hv).mpr
        (mem_range.mp ha)), mem_range.mpr (Nat.mod_lt _ hv)⟩
    · rw [card_image_iff.mpr inj.injOn, card_product, card_range, card_range, card_range]
  have hsmall : L/k < v := (Nat.div_lt_iff_lt_mul hk).mpr (by
    rw [Nat.mul_comm]; exact hlt)
  calc
    (strip (k*v) (k*u) L).card = (range k ×ˢ Icc 1 (L/k)).card := by
      apply card_bij (fun a _ => f a)
      · intro a ha
        obtain ⟨ha, hb⟩ := (mem_scaled hk).mp ha
        exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hv).mpr ha), hb⟩
      · exact fun _ _ _ _ h => inj h
      · intro z hz
        obtain ⟨ha, hb⟩ := mem_product.mp hz
        have hz' : z ∈ (range (k*v)).image f := by
          rw [hall]
          exact mem_product.mpr ⟨ha, mem_range.mpr
            (lt_of_le_of_lt (mem_Icc.mp hb).2 hsmall)⟩
        obtain ⟨a, ha', rfl⟩ := mem_image.mp hz'
        exact ⟨a, (mem_scaled hk).mpr ⟨mem_range.mp ha', hb⟩, rfl⟩
    _ = k * (L/k) := by rw [card_product, card_range, Nat.card_Icc, Nat.add_sub_cancel]

/-- The strip has exactly one block of `gcd t q` representatives per admissible
nonzero residue in the image of multiplication by `t`. -/
theorem strip_card_full (q t L : ℕ) (hlt : L < q) :
    (strip q t L).card = Nat.gcd t q * (L / Nat.gcd t q) := by
  have hq : 0 < q := Nat.zero_lt_of_lt hlt
  have hk := Nat.gcd_pos_of_pos_right t hq
  have hv := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right t q)) hk
  have h := count_scaled (L := L) hk hv (Nat.coprime_div_gcd_div_gcd hk)
    (by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right t q)]; exact hlt)
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right t q),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left t q)] at h

private theorem count_restricted (m t L d : ℕ) (hd : 0 < d) :
    ((strip (d*m) t L).filter fun a => d ∣ a).card =
    (strip m t (L/d)).card := by
  have hs (a : ℕ) : d*a ∈ strip (d*m) t L ↔ a ∈ strip m t (L/d) := by
    have h₁ : 1 ≤ d*a ↔ 1 ≤ a := Nat.mul_pos_iff_of_pos_left hd
    have h₂ : 1 ≤ d*(t*a%m) ↔ 1 ≤ t*a%m := Nat.mul_pos_iff_of_pos_left hd
    simp only [strip, mem_filter, mem_Icc, h₁, Nat.mul_le_mul_left_iff hd,
      Nat.mul_left_comm t d, Nat.mul_mod_mul_left, h₂, Nat.le_div_iff_mul_le hd,
      Nat.mul_comm (t*a%m) d]
  symm
  apply card_bij (fun a _ => d*a)
  · exact fun a ha => mem_filter.mpr ⟨(hs a).mpr ha, Nat.dvd_mul_right ..⟩
  · exact fun _ _ _ _ h => Nat.mul_left_cancel hd h
  · intro b hb
    obtain ⟨hb, a, rfl⟩ := mem_filter.mp hb
    exact ⟨a, (hs a).mp hb, rfl⟩

/-- Exact count with the denominator cleared. The extra factor `d` is
the multiplicity of the changed variable in the original modulus. -/
theorem strip_dvd_card_mul (q t L d : ℕ) (hlt : L < q) (hd : d ∣ q) :
    ((strip q t L).filter fun a => d ∣ a).card * d =
    Nat.gcd (t*d) q * (L / Nat.gcd (t*d) q) := by
  have hq := Nat.zero_lt_of_lt hlt
  have hdpos := Nat.pos_of_dvd_of_pos hd hq
  obtain ⟨m, rfl⟩ := hd
  have hlt' : L/d < m := (Nat.div_lt_iff_lt_mul hdpos).mpr (by
    rw [Nat.mul_comm]; exact hlt)
  rw [count_restricted m t L d hdpos, strip_card_full m t (L/d) hlt',
    Nat.mul_comm t d, Nat.gcd_mul_left, Nat.div_div_eq_div_mul]
  ac_rfl

/-- The number of multiples in a strip, including both endpoints. -/
theorem strip_dvd_card (q t L d : ℕ) (hlt : L < q) (hd : d ∣ q) :
    ((strip q t L).filter fun a => d ∣ a).card =
    Nat.gcd (t*d) q * (L / Nat.gcd (t*d) q) / d := by
  rw [← strip_dvd_card_mul q t L d hlt hd,
    Nat.mul_div_cancel _ (Nat.pos_of_dvd_of_pos hd (Nat.zero_lt_of_lt hlt))]

/-- Multiples of a divisor of `q` cannot be overrepresented. -/
theorem strip_dvd_le (q t L d : ℕ) (hlt : L < q) (hd : d ∣ q) :
    ((strip q t L).filter fun a => d ∣ a).card ≤ (strip q t L).card / d := by
  have hq := Nat.zero_lt_of_lt hlt
  rw [Nat.le_div_iff_mul_le (Nat.pos_of_dvd_of_pos hd hq),
    strip_dvd_card_mul q t L d hlt hd, strip_card_full q t L hlt]
  have hdiv : Nat.gcd t q ∣ Nat.gcd (t*d) q :=
    Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _) (Nat.gcd_dvd_right ..)
  obtain ⟨e, he⟩ := hdiv
  rw [he, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_right t hq), Nat.mul_comm _ (Nat.gcd t q),
    ← Nat.mul_assoc]
  exact Nat.mul_div_le L _

/-- When the width is divisible by the gcd, the strip has its full width. -/
theorem strip_card (q t L : ℕ) (hlt : L < q) (hd : Nat.gcd t q ∣ L) :
    (strip q t L).card = L := by
  rw [strip_card_full q t L hlt, Nat.mul_div_cancel' hd]

end GrossCrossings.Directional.FrobeniusStripCount
