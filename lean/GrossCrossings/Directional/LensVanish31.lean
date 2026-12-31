import GrossCrossings.Directional.LensTransfer31
import GrossCrossings.Directional.LensCarry31
import GrossCrossings.Directional.LensGrowth31
import GrossCrossings.Directional.LensExpand31
import Mathlib.Tactic.Ring

/-!
# The Euler power in a filtered commutative ring

The arithmetic and filtration argument takes place before restriction, except
that the two pure classes become nilpotent only after restriction. In the
topological application R is the even part on the classifying space and A
the even part on the finite product. The transfer convention is t = p - T.
-/

namespace GrossCrossings.Directional.LensVanish31
open LensCarry31 LensGrowth31 LensExpand31 LensTransfer31

variable {R A : Type*} [CommRing R] [CommRing A]
variable {F : ℕ → Ideal R} {X Y E t : R} {p a L C : ℕ}

theorem pow_mem {j : ℕ} (hm : Multiplicative F) (hE : E ∈ F 2) (hj : 0 < j) :
    E ^ j ∈ F (2 * j) := by
  induction j, hj using Nat.le_induction with
  | base => simpa using hE
  | succ i _ ih =>
    rw [pow_succ, Nat.mul_succ]
    exact hm _ _ _ _ ih hE

private theorem move_scalar (h : (p : R) * X = t * X) (s k : ℕ) (hk : 0 < k) :
    (p : R) ^ s * X ^ k = t ^ s * X ^ k := by
  have h1 : (p : R) * X ^ k = t * X ^ k := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ', ← mul_assoc, h, mul_assoc]
  induction s with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, ih, mul_left_comm, h1, ← mul_assoc, ← pow_succ]

/-- Nilpotence on the finite space follows from the universal filtration
and the two separate dimension bounds. No coherence of a chosen orientation
with sums of line bundles is required here. -/
theorem euler_power (φ : R →+* A)
    (hp : p.Prime) (hodd : 3 ≤ p) (ha : 2 * L ≤ a)
    (hc : 0 < C) (hC : C ≤ 1 + L * (p - 1))
    (hanti : Antitone F) (hm : Multiplicative F) (hend : F (2 * C - 1) = ⊥)
    (ht : t ∈ F 1) (hjump : Jump F t (2 * (p - 1)))
    (htrans : (p : R) * X = t * X) (hE : E ∈ F 2)
    (hx : φ X ^ (p ^ (a - L)) = 0) (hy : φ Y ^ (p ^ (a - L)) = 0) :
    φ (X + Y + E) ^ (2 * p ^ (a - L) - 1) = 0 := by
  have hq := pow_pos hp.pos (a - L)
  have hCQ : C ≤ p ^ (a - L) :=
    (hC.trans (linear_le_pow hp.one_le L)).trans (Nat.pow_le_pow_right hp.one_le (by omega))
  have kill : ∀ {i : ℕ} {z : R}, 2*C-1 ≤ i → z ∈ F i → z = 0 := by
    intro i z hi hz
    have ht' : z ∈ F (2*C-1) := hanti hi hz
    rwa [hend, Ideal.mem_bot] at ht'
  have hEC : φ E ^ C = 0 := by
    rw [← map_pow, kill (by omega : 2*C-1 ≤ 2*C) (pow_mem hm hE hc), map_zero]
  rw [map_add, map_add]
  apply expand_zero hq hCQ hx hy hEC
  intro j k l hj hjC hk hl he
  have hk' : 0 < k := by omega
  let s := a - L - Nat.log p j
  obtain ⟨hs, hw⟩ := gain hodd ha hC hj hjC
  have hts := transfer_gain (by omega : 4 ≤ 2 * (p-1)) hm hjump ht hs
  have hz : t ^ s * E ^ j = 0 := kill hw (hm _ _ _ _ hts (pow_mem hm hE hj))
  obtain ⟨m, heq⟩ := carry_dvd hp hj (hjC.trans_le hCQ) hk hl he
  have hbase : ((k+l).choose k : R) * X^k * Y^l * E^j = 0 := by
    rw [heq, Nat.cast_mul, Nat.cast_pow]
    change (p : R)^s * m * X^k * Y^l * E^j = 0
    rw [show (p : R)^s * m * X^k * Y^l * E^j =
        ((p : R)^s * X^k) * m * Y^l * E^j by ring, move_scalar htrans s k hk']
    calc
      _ = (t ^ s * E ^ j) * X ^ k * m * Y ^ l := by ring
      _ = 0 := by rw [hz, zero_mul, zero_mul, zero_mul]
  simpa only [map_mul, map_natCast, map_pow, map_zero] using congrArg φ hbase

#print axioms euler_power

end GrossCrossings.Directional.LensVanish31
