import GrossCrossings.Directional.LensExpand31
import GrossCrossings.Directional.LensCarry31
import Mathlib.RingTheory.Ideal.Basic

/-!
# Vanishing from a linear filtration bound

Each forced carry contributes one filtration step on a single factor X.
The j copies of the error term absorb both the lost logarithmic steps
and the final step past the last possibly nonzero ideal.
-/

namespace GrossCrossings.Directional.LensWeak31

open LensExpand31 LensCarry31

variable {R A : Type*} [CommRing R] [CommRing A]
variable {F : ℕ → Ideal R} {X Y E : R} {p b w : ℕ}

/-- Only the powers of p multiplying X need a filtration estimate.
The pure powers of X and Y need only vanish after applying φ. -/
theorem euler_power (φ : R →+* A) (hp : p.Prime) (hb : w ≤ b)
    (hanti : Antitone F)
    (hm : ∀ i j : ℕ, ∀ x y : R, x ∈ F i → y ∈ F j → x * y ∈ F (i+j))
    (hend : F (w+1) = ⊥)
    (hX : ∀ s : ℕ, (p : R) ^ s * X ∈ F s) (hE : E ∈ F 1)
    (hx : φ X ^ (p ^ b) = 0) (hy : φ Y ^ (p ^ b) = 0) :
    φ (X + Y + E) ^ (2 * p ^ b - 1) = 0 := by
  have hQ : w + 1 ≤ p ^ b := Nat.lt_of_le_of_lt hb (Nat.lt_pow_self hp.one_lt)
  have kill {i : ℕ} {z : R} (hi : w+1 ≤ i) (hz : z ∈ F i) : z = 0 := by
    have h : z ∈ F (w+1) := hanti hi hz
    rwa [hend, Ideal.mem_bot] at h
  have epow (j : ℕ) (hj : 0 < j) : E ^ j ∈ F j := by
    induction j, hj using Nat.le_induction with
    | base => simpa using hE
    | succ i _ ih =>
      rw [pow_succ]
      exact hm i 1 _ _ ih hE
  have hzero : φ E ^ (w+1) = 0 := by
    rw [← map_pow, kill le_rfl (epow _ (Nat.succ_pos w)), map_zero]
  rw [map_add, map_add]
  apply expand_zero (pow_pos hp.pos b) hQ hx hy hzero
  intro j k l hj hjw hk hl he
  let s := b - Nat.log p j
  have hs : w + 1 ≤ s + j := by
    have hlog := Nat.log_lt_self p hj.ne'
    unfold s
    omega
  have hz : (p : R) ^ s * X * E ^ j = 0 :=
    kill hs (hm s j _ _ (hX s) (epow j hj))
  obtain ⟨u, hu⟩ := carry_dvd hp hj (hjw.trans_le hQ) hk hl he
  have hk' : 0 < k := by omega
  have hbase : ((k+l).choose k : R) * X ^ k * Y ^ l * E ^ j = 0 := by
    rw [hu, Nat.cast_mul, Nat.cast_pow]
    change (p : R) ^ s * u * X ^ k * Y ^ l * E ^ j = 0
    have split : X ^ k = X * X ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk']
    rw [split]
    calc
      _ = ((p : R) ^ s * X * E ^ j) * u * X ^ (k - 1) * Y ^ l := by ac_rfl
      _ = 0 := by rw [hz, zero_mul, zero_mul, zero_mul]
  simpa only [map_mul, map_natCast, map_pow, map_zero] using congrArg φ hbase

#print axioms euler_power

end GrossCrossings.Directional.LensWeak31
