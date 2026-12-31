import GrossCrossings.Directional.LensVanish31
import GrossCrossings.Directional.LensUnified33

/-! The Euler power for a prime-power modulus in a filtered commutative ring. -/

namespace GrossCrossings.Directional.LensVanishPower33

open LensTransfer31 LensExpand31 LensCarry31 LensGrowth31

variable {R A : Type*} [CommRing R] [CommRing A]
variable {F : ℕ → Ideal R} {X Y E t : R} {p e u B d C : ℕ}

/-- Each complete block of e factors gains two filtration levels.
The starting element absorbs the remainder even when there are no complete blocks. -/
private theorem mul_pow_mem {z : R} {n : ℕ} (hm : Multiplicative F) (hz : z ∈ F n)
    (hE : E ^ e ∈ F 2) (j : ℕ) : z * E ^ j ∈ F (n + 2 * (j / e)) := by
  have hblock : ∀ q : ℕ, z * (E ^ e) ^ q ∈ F (n + 2 * q) := by
    intro q
    induction q with
    | zero => simpa using hz
    | succ q ih =>
      rw [pow_succ, ← mul_assoc, Nat.mul_succ, ← Nat.add_assoc]
      exact hm _ _ _ _ ih hE
  have hdvd : (E ^ e) ^ (j / e) ∣ E ^ j := by
    rw [← pow_mul]
    exact pow_dvd_pow E (Nat.mul_div_le j e)
  obtain ⟨v, hv⟩ := hdvd
  rw [hv, ← mul_assoc]
  exact Ideal.mul_mem_right v _ (hblock _)

private theorem move_scalar {a : R} (h : a * X = t * X) (s k : ℕ) (hk : 0 < k) :
    a ^ s * X ^ k = t ^ s * X ^ k := by
  have h1 : a * X ^ k = t * X ^ k := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ', ← mul_assoc, h, mul_assoc]
  induction s with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, ih, mul_left_comm, h1, ← mul_assoc, ← pow_succ]

/-- Use complete blocks of e carries to move factors of the modulus onto X,
and complete blocks in the error exponent to reach the filtration cutoff. -/
theorem euler_power (φ : R →+* A)
    (hp : p.Prime) (ho : 3 ≤ p) (he : 1 ≤ e) (hu : e ≤ p ^ u) (hB : 1 ≤ B)
    (hd : e * B + e - 1 + u ≤ d) (hC : C = 1 + B * (p - 1))
    (hanti : Antitone F) (hm : Multiplicative F) (hend : F (2 * C - 1) = ⊥)
    (ht : t ∈ F 1) (hjump : Jump F t (2 * (p - 1)))
    (htrans : (p : R) ^ e * X = t * X) (hE : E ^ e ∈ F 2)
    (hx : φ X ^ (p ^ d) = 0) (hy : φ Y ^ (p ^ d) = 0) :
    φ (X + Y + E) ^ (2 * p ^ d - 1) = 0 := by
  have hCQ : e * C ≤ p ^ d := by
    have hB' := Nat.le_mul_of_pos_left B he
    calc
      _ ≤ p ^ u * p ^ B := Nat.mul_le_mul hu (hC.le.trans (linear_le_pow hp.one_le B))
      _ = p ^ (u + B) := (pow_add p u B).symm
      _ ≤ p ^ d := Nat.pow_le_pow_right hp.one_le (by omega)
  have kill : ∀ {i : ℕ} {z : R}, 2 * C - 1 ≤ i → z ∈ F i → z = 0 := by
    intro i z hi hz
    have hz' : z ∈ F (2 * C - 1) := hanti hi hz
    rwa [hend, Ideal.mem_bot] at hz'
  have hEC : φ E ^ (e * C) = 0 := by
    rw [← map_pow, pow_mul, kill (by omega : 2 * C - 1 ≤ 2 * C)
      (LensVanish31.pow_mem hm hE (by omega : 0 < C)), map_zero]
  rw [map_add, map_add]
  apply expand_zero (pow_pos hp.pos _) hCQ hx hy hEC
  intro j k l hj hjC hk hl hsum
  have hk' : 0 < k := by omega
  let s := (d - Nat.log p j) / e
  obtain ⟨hs, hw⟩ := LensUnified33.gain ho he hu hB hd hj (hC ▸ hjC)
  have hts : t ^ s ∈ F (s * (2 * (p - 1)) - 1) :=
    transfer_gain (by omega : 4 ≤ 2 * (p - 1)) hm hjump ht hs
  have hz : t ^ s * E ^ j = 0 := by
    refine kill ?_ (mul_pow_mem hm hts hE j)
    have hcut : 2 * C - 1 = 2 * (p - 1) * B + 1 := by
      rw [Nat.mul_assoc, Nat.mul_comm (p - 1) B]
      omega
    rw [hcut, Nat.mul_comm s]
    exact hw
  have hdvd : (p ^ e) ^ s ∣ (k + l).choose k := by
    rw [← pow_mul]
    exact (pow_dvd_pow p (Nat.mul_div_le (d - Nat.log p j) e)).trans
      (carry_dvd hp hj (hjC.trans_le hCQ) hk hl hsum)
  obtain ⟨m, heq⟩ := hdvd
  have hbase : ((k + l).choose k : R) * X ^ k * Y ^ l * E ^ j = 0 := by
    rw [heq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    calc
      _ = (((p : R) ^ e) ^ s * X ^ k) * m * Y ^ l * E ^ j := by ring
      _ = (t ^ s * E ^ j) * X ^ k * m * Y ^ l := by
        rw [move_scalar htrans s k hk']
        ring
      _ = 0 := by rw [hz, zero_mul, zero_mul, zero_mul]
  simpa only [map_mul, map_natCast, map_pow, map_zero] using congrArg φ hbase

#print axioms euler_power

end GrossCrossings.Directional.LensVanishPower33
