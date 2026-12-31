import GrossCrossings.Directional.LensVanish31
import GrossCrossings.Directional.LensSpread31
import GrossCrossings.Directional.LensBlock31
import GrossCrossings.Directional.LensShift31

/-!
# Passing from one truncation to the next

H is the ideal of elements annihilating the residual twisted class after
reduction. I is the corresponding ideal before reduction. The multiplication
hypothesis only needs a single filtration degree. The signs of the two
pure classes are absorbed into X and Y.
-/
namespace GrossCrossings.Directional.LensStep31
open LensTransfer31

theorem step {R : Type*} [CommRing R] {I H : Ideal R} {F : ℕ → Ideal R}
    {X Y Z t : R} {p d b u C M : ℕ}
    (hp : p.Prime) (ho : 3 ≤ p) (hd : b + u ≤ d)
    (hc : C ≤ p^u) (hM : 0 < M)
    (hm : Multiplicative F) (ht : t ∈ F 1) (hj : Jump F t (2*(p-1)))
    (htrans : (p : R) * X = t * X)
    (hprod : ∀ f ∈ F ((b+1)*(2*(p-1))-1), ∀ z ∈ H, f*z ∈ I)
    (hx : X^(M*p^d) ∈ I) (hy : Y^(M*p^d) ∈ I) (hz : (Z-X-Y)^C ∈ I)
    (hall : ∀ a b c : ℕ, a+b+c=2*(M*p^d)-1 → X^a * Y^b * Z^c ∈ H)
    {k l j : ℕ} (he : k+l+j+1=2*M) :
    X^(k*p^d) * Y^(l*p^d) * Z^((j+1)*p^d-1) ∈ I := by
  have hle : C ≤ p^d := hc.trans (Nat.pow_le_pow_right hp.one_le (by omega))
  have high (r : ℕ) (hr : C ≤ r) : (Z-X-Y)^r ∈ I := by
    obtain ⟨m,heq⟩ := Nat.exists_eq_add_of_le hr
    rw [heq, pow_add, mul_comm]
    exact I.mul_mem_left _ hz
  apply LensShift31.shift_mem (pow_pos hp.pos d) hM he hx hy (high _ hle)
  intro x y r hr hrD h1 h2 hsum
  by_cases hrc : C ≤ r
  · exact I.mul_mem_left _ (I.mul_mem_left _ (high r hrc))
  have hrp : r < p^u := by omega
  have hrlog := Nat.log_lt_of_lt_pow hr.ne' hrp
  have hdiv : p^(b+1) ∣ (x+y).choose x :=
    (pow_dvd_pow p (show b+1 ≤ d - Nat.log p r by omega)).trans
      (LensBlock31.carry_dvd hp hr hrD h1 h2 hsum)
  let A := x+k*p^d
  let B := y+l*p^d
  have hpos : 0 < A := by
    have hq : p^d ≤ M*p^d := Nat.le_mul_of_pos_left _ hM
    unfold A
    omega
  have hrest : X^A * Y^B * (Z-X-Y)^r ∈ H :=
    LensSpread31.spread hall A B r (by unfold A B; omega)
  have hg := transfer_gain (by omega : 4 ≤ 2*(p-1)) hm hj ht (show 1 ≤ b+1 by omega)
  have hmove (s : ℕ) : (p : R)^s * X^A = t^s * X^A := by
    have hmain : (p:R) * X^A = t * X^A := by
      obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hv,pow_succ',← mul_assoc,htrans,mul_assoc]
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ', mul_assoc, ih, mul_left_comm, hmain, ← mul_assoc, ← pow_succ]
  obtain ⟨m,hm'⟩ := hdiv
  rw [hm', Nat.cast_mul, Nat.cast_pow]
  change (p:R)^(b+1)*m * (X^A*Y^B*(Z-X-Y)^r) ∈ I
  rw [mul_comm _ (m:R), mul_assoc, ← mul_assoc ((p:R)^(b+1)),
    ← mul_assoc ((p:R)^(b+1)), hmove, mul_assoc (t^(b+1)), mul_assoc (t^(b+1))]
  exact I.mul_mem_left _ (hprod _ hg _ hrest)

#print axioms step
end GrossCrossings.Directional.LensStep31
