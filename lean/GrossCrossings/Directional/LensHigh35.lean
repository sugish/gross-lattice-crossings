import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Lattice.Fold

/-! # Kummer carries that survive two small subtractions -/

namespace GrossCrossings.Directional.LensHigh35

private theorem residue_loss {u α : ℕ} (ha : α ≤ u) (m : ℕ) :
    u % m ≤ (u - α) % m + α := by
  have h := Nat.mod_le ((u - α) % m + α) m
  rw [Nat.mod_add_mod, Nat.sub_add_cancel ha] at h
  exact h

/-- Each indicated high digit forces a carry into the next position.
The excess in the doubled unshifted residue covers both subtractions. -/
theorem high_dvd {p u α β W : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hodd : Odd p) (hab : α + β ≤ W) (ha : α ≤ u) (hb : β ≤ u)
    (hdigit : ∀ i ∈ S, (p + 1) / 2 ≤ (u / p ^ i) % p)
    (hW : ∀ i ∈ S, W < p ^ i) :
    p ^ S.card ∣ ((u - α) + (u - β)).choose (u - α) := by
  have htop : Nat.log p ((u - α) + (u - β)) <
      Nat.log p ((u - α) + (u - β)) + S.sup id + 2 := by omega
  rw [hp.pow_dvd_iff_le_factorization (Nat.choose_pos (Nat.le_add_right _ _)).ne',
    Nat.factorization_choose hp (Nat.le_add_right _ _) htop, Nat.add_sub_cancel_left]
  refine Finset.card_le_card_of_injOn Nat.succ ?_ Nat.succ_injective.injOn
  intro i hi
  have hib : i ≤ S.sup id := Finset.le_sup (f := id) (show i ∈ S from hi)
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  change p ^ (i + 1) ≤ (u - α) % p ^ (i + 1) + (u - β) % p ^ (i + 1)
  have hd : p + 1 ≤ (u / p ^ i) % p + (u / p ^ i) % p := by
    have hhigh := hdigit i hi
    have hparity := Nat.odd_iff.mp hodd
    omega
  have hmul := Nat.mul_le_mul_left (p ^ i) hd
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, ← pow_succ] at hmul
  have hlow : p ^ i * ((u / p ^ i) % p) ≤ u % p ^ (i + 1) := by
    rw [pow_succ, ← Nat.mod_mul_right_div_self]
    exact Nat.mul_div_le _ _
  have hx := residue_loss ha (p ^ (i + 1))
  have hy := residue_loss hb (p ^ (i + 1))
  have hsmall := hW i hi
  omega

end GrossCrossings.Directional.LensHigh35
