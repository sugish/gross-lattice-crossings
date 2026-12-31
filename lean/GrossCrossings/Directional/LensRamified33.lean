import GrossCrossings.Directional.LensExpand31
import GrossCrossings.Directional.LensCarry31
import Mathlib.RingTheory.Ideal.Basic

/-!
# Vanishing with one filtration step per block of e factors

Kummer gives at least `d - Nat.log p j` factors of p in the surviving
coefficients. Group these and the j error factors separately into blocks
of length e. Each remainder costs at most e - 1 factors.
-/

namespace GrossCrossings.Directional.LensRamified33

open LensExpand31 LensCarry31

variable {R A : Type*} [CommRing R] [CommRing A]
variable {F : ℕ → Ideal R} {X Y E : R} {p e d w : ℕ}

private theorem gain {j : ℕ} (he : 1 ≤ e) (hd : e * (w + 2) ≤ d + 2) (hj : 0 < j) :
    w + 1 ≤ (d - Nat.log p j) / e + j / e := by
  let s := d - Nat.log p j
  have hlog := Nat.log_lt_self p hj.ne'
  have hsum : d + 1 ≤ s + j := by unfold s; omega
  by_contra! h
  have hbad := Nat.mul_le_mul_left e (show s / e + j / e ≤ w from Nat.le_of_lt_succ h)
  rw [Nat.mul_add] at hd hbad
  have hs := Nat.mod_add_div s e
  have hj' := Nat.mod_add_div j e
  have hslt := Nat.mod_lt s he
  have hjlt := Nat.mod_lt j he
  omega

/-- The two-remainder estimate recovers the unramified bound `w ≤ d` when `e = 1`.
No identity for the zeroth ideal is needed. -/
theorem euler_power_of_le_add_two (φ : R →+* A) (hp : p.Prime) (he : 1 ≤ e)
    (hd : e * (w + 2) ≤ d + 2)
    (hanti : Antitone F)
    (hm : ∀ i j : ℕ, ∀ x y : R, x ∈ F i → y ∈ F j → x * y ∈ F (i + j))
    (hend : F (w + 1) = ⊥)
    (hX : ∀ s : ℕ, (p : R) ^ s * X ∈ F (s / e)) (hE : E ^ e ∈ F 1)
    (hx : φ X ^ (p ^ d) = 0) (hy : φ Y ^ (p ^ d) = 0) :
    φ (X + Y + E) ^ (2 * p ^ d - 1) = 0 := by
  have hQ : e * (w + 1) ≤ p ^ d := by
    have hpow : d < p ^ d := Nat.lt_pow_self hp.one_lt
    rw [Nat.mul_add] at hd
    rw [Nat.mul_succ]
    omega
  have kill {i : ℕ} {z : R} (hi : w + 1 ≤ i) (hz : z ∈ F i) : z = 0 := by
    have h : z ∈ F (w + 1) := hanti hi hz
    rwa [hend, Ideal.mem_bot] at h
  have blocks (t : ℕ) {i : ℕ} {z : R} (hz : z ∈ F i) :
      z * E ^ (e * t) ∈ F (i + t) := by
    induction t with
    | zero => simpa using hz
    | succ t ih =>
      rw [Nat.mul_succ, pow_add, ← mul_assoc]
      exact hm (i + t) 1 _ _ ih hE
  have hzero : φ E ^ (e * (w + 1)) = 0 := by
    have hz := kill (show w + 1 ≤ 1 + w by omega) (blocks w hE)
    rw [← map_pow, Nat.mul_succ, pow_add, mul_comm, hz, map_zero]
  rw [map_add, map_add]
  apply expand_zero (pow_pos hp.pos d) hQ hx hy hzero
  intro j k l hj hjw hk hl hsum
  let s := d - Nat.log p j
  have hs : w + 1 ≤ s / e + j / e := gain he hd hj
  have hz : (p : R) ^ s * X * E ^ j = 0 := by
    have hb := kill hs (blocks (j / e) (hX s))
    have hsplit : E ^ j = E ^ (e * (j / e)) * E ^ (j % e) := by
      rw [← pow_add, Nat.div_add_mod]
    rw [hsplit, ← mul_assoc, hb, zero_mul]
  obtain ⟨u, hu⟩ := carry_dvd hp hj (hjw.trans_le hQ) hk hl hsum
  have hk' : 0 < k := by omega
  have hbase : ((k + l).choose k : R) * X ^ k * Y ^ l * E ^ j = 0 := by
    rw [hu, Nat.cast_mul, Nat.cast_pow]
    change (p : R) ^ s * u * X ^ k * Y ^ l * E ^ j = 0
    have split : X ^ k = X * X ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk']
    rw [split]
    calc
      _ = ((p : R) ^ s * X * E ^ j) * u * X ^ (k - 1) * Y ^ l := by ac_rfl
      _ = 0 := by rw [hz, zero_mul, zero_mul, zero_mul]
  simpa only [map_mul, map_natCast, map_pow, map_zero] using congrArg φ hbase

/-- Vanishing when each block of e carries raises the filtration by one step. -/
theorem euler_power (φ : R →+* A) (hp : p.Prime) (he : 1 ≤ e)
    (hd : e * (w + 2) ≤ d)
    (hanti : Antitone F)
    (hm : ∀ i j : ℕ, ∀ x y : R, x ∈ F i → y ∈ F j → x * y ∈ F (i + j))
    (hend : F (w + 1) = ⊥)
    (hX : ∀ s : ℕ, (p : R) ^ s * X ∈ F (s / e)) (hE : E ^ e ∈ F 1)
    (hx : φ X ^ (p ^ d) = 0) (hy : φ Y ^ (p ^ d) = 0) :
    φ (X + Y + E) ^ (2 * p ^ d - 1) = 0 :=
  euler_power_of_le_add_two φ hp he (hd.trans (Nat.le_add_right d 2)) hanti hm hend hX hE hx hy

#print axioms euler_power_of_le_add_two
#print axioms euler_power

end GrossCrossings.Directional.LensRamified33
