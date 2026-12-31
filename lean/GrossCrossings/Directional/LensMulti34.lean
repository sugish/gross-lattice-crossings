import GrossCrossings.Directional.LensBlock31
import GrossCrossings.Directional.LensExpand31
import Mathlib.RingTheory.Ideal.Basic

/-!
# Filtered vanishing at multiples of a prime power

Write Q as a positive multiple of p^d. A surviving term with j error
factors supplies u = j / e filtration steps. The low d digits of the
binomial coefficient supply all remaining steps, regardless of Q / p^d.
-/

namespace GrossCrossings.Directional.LensMulti34

variable {R A : Type*} [CommRing R] [CommRing A]
variable {F : ℕ → Ideal R} {X Y E : R} {p e d w Q : ℕ}

/-- A factor in filtration s absorbs t factors in filtration one. -/
private theorem vanish {s t : ℕ} {B D : R}
    (hanti : Antitone F)
    (hm : ∀ i j : ℕ, ∀ x y : R, x ∈ F i → y ∈ F j → x * y ∈ F (i + j))
    (hend : F (w + 1) = ⊥) (hst : w + 1 ≤ s + t) (hb : B ∈ F s) (hd : D ∈ F 1) :
    B * D ^ t = 0 := by
  have lift (i : ℕ) : B * D ^ i ∈ F (s + i) := by
    induction i with
    | zero => simpa using hb
    | succ i hi =>
      rw [pow_succ, ← mul_assoc]
      exact hm (s + i) 1 _ _ hi hd
  have h := hanti hst (lift t)
  rwa [hend, Ideal.mem_bot] at h

/-- Only the carries for the steps not supplied by the error term are needed. -/
private theorem coefficient {j k l : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hd : e * (w + 2) ≤ d) (hdiv : p ^ d ∣ Q)
    (hj : 0 < j) (hjw : j < e * (w + 1)) (hk : k < Q) (hl : l < Q)
    (hsum : k + l + j + 1 = 2 * Q) :
    p ^ (e * (w + 1 - j / e)) ∣ (k + l).choose k := by
  obtain ⟨M, hM⟩ := hdiv
  rw [mul_comm] at hM
  subst Q
  have hsmall : j < p ^ d :=
    hjw.trans_le ((Nat.mul_le_mul_left e (Nat.le_succ (w + 1))).trans
      (hd.trans (Nat.lt_pow_self hp.one_lt).le))
  have hcarry := LensBlock31.carry_dvd (k := 0) (l := 0) (x := k) (y := l) (M := M)
    hp hj hsmall (by simpa using hk) (by simpa using hl) (by simpa using hsum)
  refine dvd_trans (pow_dvd_pow p ?_) hcarry
  have hu : j / e < w + 1 := (Nat.div_lt_iff_lt_mul he).mpr (by rwa [mul_comm])
  have hnext : j < e * (j / e + 1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul he).mp (Nat.lt_succ_self _)
  have hbudget : e * (w + 1 - j / e) + e * (j / e + 1) ≤ d := by
    rw [← Nat.mul_add, show w + 1 - j / e + (j / e + 1) = w + 2 by omega]
    exact hd
  have hlog := Nat.log_lt_self p hj.ne'
  omega

/-- A prime-power divisor of Q suffices for the filtered Euler power to vanish. -/
theorem euler_power (φ : R →+* A) (hp : p.Prime) (he : 1 ≤ e)
    (hd : e * (w + 2) ≤ d) (hdiv : p ^ d ∣ Q) (hQ : 0 < Q)
    (hanti : Antitone F)
    (hm : ∀ i j : ℕ, ∀ x y : R, x ∈ F i → y ∈ F j → x * y ∈ F (i + j))
    (hend : F (w + 1) = ⊥)
    (hX : ∀ s : ℕ, (p : R) ^ s * X ∈ F (s / e)) (hE : E ^ e ∈ F 1)
    (hx : φ X ^ Q = 0) (hy : φ Y ^ Q = 0) :
    φ (X + Y + E) ^ (2 * Q - 1) = 0 := by
  have hbound : e * (w + 1) ≤ Q :=
    (Nat.mul_le_mul_left e (Nat.le_succ (w + 1))).trans
      (hd.trans ((Nat.lt_pow_self hp.one_lt).le.trans (Nat.le_of_dvd hQ hdiv)))
  have herr : φ E ^ (e * (w + 1)) = 0 := by
    have hz := vanish hanti hm hend (t := w) (s := 1) (by omega) hE hE
    rw [← map_pow, Nat.mul_succ, pow_add, pow_mul, mul_comm, hz, map_zero]
  rw [map_add, map_add]
  apply LensExpand31.expand_zero hQ hbound hx hy herr
  intro j k l hj hjw hk hl hsum
  let u := j / e
  let v := w + 1 - u
  have hv := hX (e * v)
  rw [Nat.mul_div_cancel_left v he] at hv
  have hz : (p : A) ^ (e * v) * φ X * (φ E ^ e) ^ u = 0 := by
    have h := vanish hanti hm hend (s := v) (t := u) (by unfold v; omega) hv hE
    simpa only [map_mul, map_natCast, map_pow, map_zero] using congrArg φ h
  -- The zero factor divides the entire monomial after applying φ.
  rw [← zero_dvd_iff, ← hz]
  apply mul_dvd_mul
  · apply dvd_mul_of_dvd_left
    apply mul_dvd_mul
    · obtain ⟨r, hr⟩ := coefficient hp he hd hdiv hj hjw hk hl hsum
      rw [hr, Nat.cast_mul, Nat.cast_pow]
      exact dvd_mul_right _ _
    · exact dvd_pow_self _ (by omega)
  · rw [← pow_mul]
    exact pow_dvd_pow _ (Nat.mul_div_le j e)

#print axioms euler_power

end GrossCrossings.Directional.LensMulti34
