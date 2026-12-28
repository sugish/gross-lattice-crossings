import GrossCrossings.Directional.BlockUnitInterval
import Mathlib.Data.Nat.ModEq

/-!
# Counting partner gaps on a single numerator grid

This is the lattice count in §3, (5) of `short-partners-v21.md`.
The positive lower endpoint excludes zero even if the divisor exceeds
the entire window. No coprimality restriction on the numerators is needed.
-/

namespace GrossCrossings.Directional.PartnerLargeGap

open Finset BlockUnit

variable {D E b : ℕ}

/-- Gap associated to the chosen representative of each grid point. -/
def gap (D E : ℕ) (w : ℕ × ℤ) : ℤ := E * (w.1 : ℤ) - D * w.2

/-- A gap determines both the residue in its standard range and the
integer numerator. -/
theorem gap_injective (hD : 0 < D) (hDE : D.Coprime E) :
    Set.InjOn (gap D E) {w : ℕ × ℤ | w.1 < D} := by
  rintro ⟨j,n⟩ hj ⟨k,m⟩ hk he
  change j < D at hj
  change k < D at hk
  change (E : ℤ) * j - D * n = E * k - D * m at he
  have hmod : E * j ≡ E * k [MOD D] := by
    rw [Nat.modEq_iff_dvd]
    refine ⟨m-n, ?_⟩
    push_cast
    rw [mul_sub]
    omega
  have hij : j % D = k % D := Nat.ModEq.cancel_left_of_coprime hDE hmod
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at hij
  subst k
  have hnm : n = m := mul_left_cancel₀ (show (D : ℤ) ≠ 0 by omega) (by omega)
  subst m
  rfl

/-- Exact upper bound for a real window. The numerator n may be negative. -/
theorem card_le_div (S : Finset (ℕ × ℤ)) {X : ℝ} (hX : 0 ≤ X)
    (hD : 0 < D) (hDE : D.Coprime E) (hb : 0 < b) (hbE : b ∣ E)
    (hs : ∀ w ∈ S, w.1 < D ∧ (b : ℤ) ∣ w.2 ∧
      0 < gap D E w ∧ (gap D E w : ℝ) ≤ X) :
    (S.card : ℝ) ≤ X / b := by
  have hi : Set.InjOn (gap D E) (S : Set (ℕ × ℤ)) :=
    (gap_injective hD hDE).mono (fun w hw => (hs w hw).1)
  have hsub : S.image (gap D E) ⊆ progression 0 X b 0 := by
    intro t ht
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ht
    obtain ⟨_, hn, hg, hgX⟩ := hs w hw
    refine mem_progression.mpr ⟨⟨by exact_mod_cast hg, hgX⟩, ?_⟩
    rw [Int.modEq_iff_dvd, zero_sub, dvd_neg]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hbE) _)
      (dvd_mul_of_dvd_right hn _)
  have hc := card_le_card hsub
  rw [card_image_of_injOn hi, progression_card 0 X (by omega : 0 < (b : ℤ)) 0] at hc
  simp only [Int.cast_zero, sub_zero, zero_div, Int.floor_zero, Int.cast_natCast] at hc
  have hfl : 0 ≤ ⌊X / b⌋ := Int.floor_nonneg.mpr (div_nonneg hX (by positivity))
  have hle : (S.card : ℤ) ≤ ⌊X / b⌋ := by omega
  exact (Int.le_floor).mp (by simpa using hle)

/-- The integer version includes the floor and is zero when X < b. -/
theorem card_le_nat_div (S : Finset (ℕ × ℤ)) {X : ℕ}
    (hD : 0 < D) (hDE : D.Coprime E) (hb : 0 < b) (hbE : b ∣ E)
    (hs : ∀ w ∈ S, w.1 < D ∧ (b : ℤ) ∣ w.2 ∧
      0 < gap D E w ∧ gap D E w ≤ (X : ℤ)) :
    S.card ≤ X / b := by
  have h := card_le_div S (X := X) (by positivity) hD hDE hb hbE (by
    intro w hw
    obtain ⟨hj, hn, hg, hgX⟩ := hs w hw
    exact ⟨hj,hn,hg,by exact_mod_cast hgX⟩)
  rw [le_div_iff₀ (by positivity : 0 < (b : ℝ))] at h
  exact (Nat.le_div_iff_mul_le hb).mpr (by exact_mod_cast h)

end GrossCrossings.Directional.PartnerLargeGap
