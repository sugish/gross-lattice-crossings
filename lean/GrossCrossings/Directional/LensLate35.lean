import GrossCrossings.Directional.LensExpand31
import GrossCrossings.Directional.LensHigh35
import Mathlib.RingTheory.Ideal.Basic

/-!
# Euler powers from large digits beyond the error range

In a surviving monomial the two main exponents differ from u by a
combined deficit of j - 1, where j is the exponent of the error. The
chosen digits of u force enough carries even after these subtractions.
-/

namespace GrossCrossings.Directional.LensLate35

variable {R A : Type*} [CommRing R] [CommRing A]
variable {F : ℕ → Ideal R} {X Y E : R} {p e w u : ℕ} {S : Finset ℕ}

/-- It suffices to kill X with the forced prime power and the error by
its T-th power. No divisibility of u + 1 is required. -/
theorem euler_power_of_zero {T : ℕ} (hp : p.Prime) (hodd : Odd p) (hT : 0 < T)
    (hcard : T ≤ S.card)
    (hdigit : ∀ i ∈ S, T < p ^ i ∧ (p + 1) / 2 ≤ (u / p ^ i) % p)
    (hX : (p : R) ^ T * X = 0) (hE : E ^ T = 0)
    (hx : X ^ (u + 1) = 0) (hy : Y ^ (u + 1) = 0) :
    (X + Y + E) ^ (2 * (u + 1) - 1) = 0 := by
  have hu : T < u := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (hT.trans_le hcard)
    obtain ⟨hpow, hd⟩ := hdigit i hi
    refine hpow.trans_le ?_
    by_contra! hlt
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod] at hd
    have := hp.two_le
    omega
  apply LensExpand31.expand_zero (Nat.succ_pos u) (by omega) hx hy hE
  intro j k l hj hjT hk hl hsum
  have hcarry : p ^ S.card ∣ (k + l).choose k := by
    have h := LensHigh35.high_dvd (u := u) (α := u - k) (β := u - l) (W := T)
      (S := S) hp hodd (by omega) (Nat.sub_le _ _) (Nat.sub_le _ _)
      (fun i hi => (hdigit i hi).2) (fun i hi => (hdigit i hi).1)
    rwa [Nat.sub_sub_self (show k ≤ u by omega), Nat.sub_sub_self (show l ≤ u by omega)] at h
  rw [← zero_dvd_iff, ← hX]
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_left
  apply mul_dvd_mul
  · obtain ⟨m, hm⟩ := dvd_trans (pow_dvd_pow p hcard) hcarry
    rw [hm, Nat.cast_mul, Nat.cast_pow]
    exact dvd_mul_right _ _
  · exact dvd_pow_self _ (by omega)

/-- The filtered hypotheses give both annihilation statements for
T = e * (w + 1), already before applying the ring homomorphism. -/
theorem euler_power (φ : R →+* A) (hp : p.Prime) (hodd : Odd p) (he : 1 ≤ e)
    (hcard : e * (w + 1) ≤ S.card)
    (hdigit : ∀ i ∈ S, e * (w + 1) < p ^ i ∧ (p + 1) / 2 ≤ (u / p ^ i) % p)
    (hanti : Antitone F)
    (hm : ∀ i j : ℕ, ∀ x y : R, x ∈ F i → y ∈ F j → x * y ∈ F (i + j))
    (hend : F (w + 1) = ⊥)
    (hX : ∀ s : ℕ, (p : R) ^ s * X ∈ F (s / e)) (hE : E ^ e ∈ F 1)
    (hx : φ X ^ (u + 1) = 0) (hy : φ Y ^ (u + 1) = 0) :
    φ (X + Y + E) ^ (2 * (u + 1) - 1) = 0 := by
  have kill {i : ℕ} {z : R} (hi : w + 1 ≤ i) (hz : z ∈ F i) : z = 0 := by
    have h := hanti hi hz
    rwa [hend, Ideal.mem_bot] at h
  have hpX : (p : R) ^ (e * (w + 1)) * X = 0 := by
    apply kill (i := e * (w + 1) / e) _ (hX _)
    rw [Nat.mul_div_cancel_left _ he]
  have hpow (i : ℕ) : (E ^ e) ^ (i + 1) ∈ F (i + 1) := by
    induction i with
    | zero => simpa using hE
    | succ i ih =>
      rw [pow_succ]
      exact hm (i + 1) 1 _ _ ih hE
  have herr : E ^ (e * (w + 1)) = 0 := by
    rw [pow_mul]
    exact kill le_rfl (hpow w)
  rw [map_add, map_add]
  refine euler_power_of_zero hp hodd (Nat.mul_pos he (Nat.succ_pos w)) hcard hdigit ?_ ?_ hx hy
  · simpa only [map_mul, map_pow, map_natCast, map_zero] using congrArg φ hpX
  · simpa only [map_pow, map_zero] using congrArg φ herr

#print axioms euler_power_of_zero
#print axioms euler_power

end GrossCrossings.Directional.LensLate35
