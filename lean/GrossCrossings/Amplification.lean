import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import GrossCrossings.Lines
import GrossCrossings.Plane
import GrossCrossings.Progression

/-! Arithmetic for amplifying a shell discrepancy along a common shortest vector. -/

namespace GrossCrossings.Amplification

/-- The common shortest squared norm is small enough that the interval of
possible inner products has length less than the characteristic. -/
theorem small_minimum {p d : ℕ} (hp : 100 < p) (hd : 0 < d) (hs : d ^ 4 ≤ p) :
    28 * d < p := by
  by_cases h : d ≤ 3
  · omega
  · have h4 : 4 ≤ d := by omega
    have hc : 28 < d ^ 3 := lt_of_lt_of_le (by norm_num : 28 < 4 ^ 3)
      (Nat.pow_le_pow_left h4 3)
    have hm := Nat.mul_lt_mul_of_pos_right hc hd
    nlinarith

/-- A window of width less than a prime contains at most one root of a
square congruence up to sign when the window is symmetric about zero. -/
theorem unique_sign {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : 2 * |a| < (p : ℤ)) (hb : 2 * |b| < (p : ℤ))
    (hdiv : (p : ℤ) ∣ a ^ 2 - b ^ 2) : a = b ∨ a = -b := by
  have hf : (p : ℤ) ∣ (a - b) * (a + b) := by
    convert hdiv using 1
    ring
  have hbd : |a| + |b| < (p : ℤ) := by omega
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hf with h | h
  · left
    have hz := Int.eq_zero_of_abs_lt_dvd h ((abs_sub a b).trans_lt hbd)
    omega
  · right
    have hz := Int.eq_zero_of_abs_lt_dvd h ((abs_add_le a b).trans_lt hbd)
    omega

/-- A Gram identity and a short shell force a strictly short inner product. -/
theorem short_axial {p d : ℕ} (hgap : 28 * d < p) {n a : ℤ} (hn : n ≤ 7 * (p : ℤ))
    (ha : a ^ 2 ≤ (d : ℤ) * n) : 2 * |a| < (p : ℤ) := by
  have pp : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
  have hg : 28 * (d : ℤ) < p := by exact_mod_cast hgap
  have hm := mul_le_mul_of_nonneg_left hn (show (0 : ℤ) ≤ d by positivity)
  have hn' : (2 * |a|)^2 < (p : ℤ)^2 := by
    nlinarith [sq_abs a, mul_pos (sub_pos.mpr hg) pp]
  by_contra! hc
  exact (not_lt_of_ge (pow_le_pow_left₀ pp.le hc 2)) hn'

/-- Both representations of a short shell have the same axial coordinate
up to sign, even when they lie in different lattices. -/
theorem common_sign {p d : ℕ} (hp : p.Prime) (hgap : 28 * d < p)
    {n a b : ℤ} {i j : ℕ} (hn : n ≤ 7 * (p : ℤ))
    (hi : (d : ℤ) * n = 4 * p * i + a^2)
    (hj : (d : ℤ) * n = 4 * p * j + b^2) : a = b ∨ a = -b := by
  apply unique_sign hp
  · apply short_axial hgap hn
    have : (0 : ℤ) ≤ 4 * (p : ℤ) * i := by positivity
    omega
  · apply short_axial hgap hn
    have : (0 : ℤ) ≤ 4 * (p : ℤ) * j := by positivity
    omega
  · refine ⟨4 * ((j : ℤ) - i), ?_⟩
    linear_combination hj - hi

/-- The norm selected by the transverse Gram determinant and the inner product. -/
def shellIndex (p d q a : ℕ) : ℕ := (4*p*q + a^2) / d

/-- Moving along a line in the lattice preserves the transverse Gram determinant
and gives the exact new index, including its divisibility by the shortest norm. -/
theorem index_of_residue {p d n₀ q a₀ a : ℕ} (hd : 0 < d)
    (hbase : (d : ℤ) * n₀ = 4 * p * q + (a₀ : ℤ)^2)
    (hr : a % d = a₀ % d) :
    ∃ k : ℤ, (a : ℤ) = a₀ + k * d ∧
      (shellIndex p d q a : ℤ) = n₀ + 2*k*a₀ + k^2*d ∧
      d * shellIndex p d q a = 4*p*q+a^2 := by
  have hmod : (a₀ : ℤ) ≡ (a : ℤ) [ZMOD (d : ℤ)] :=
    Int.natCast_modEq_iff.mpr hr.symm
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hmod
  have ha : (a : ℤ) = a₀ + k*d := by linarith only [hk, mul_comm k (d : ℤ)]
  let s : ℤ := n₀ + 2*k*a₀ + k^2*d
  have hs : (d : ℤ) * s = 4*p*q+(a : ℤ)^2 := by
    dsimp [s]
    rw [ha]
    linear_combination hbase
  have hi : (0 : ℤ) < d := by exact_mod_cast hd
  have hsnon : 0 ≤ s := by
    have u : 0 ≤ (d : ℤ) * s := by rw [hs]; positivity
    exact nonneg_of_mul_nonneg_right u hi
  have hsn : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hsnon
  have hn : d*s.toNat = 4*p*q+a^2 := by
    have : (d : ℤ) * (s.toNat : ℤ) = 4*p*q+(a : ℤ)^2 := by rw [hsn]; exact hs
    exact_mod_cast this
  have he : shellIndex p d q a = s.toNat := by
    rw [shellIndex, ← hn, Nat.mul_div_cancel_left _ hd]
  exact ⟨k, ha, by rw [he, hsn], by rw [he, hn]⟩

open GrossCrossings.Lines

/-- The integral transverse Gram quotient for every lattice vector. -/
def GramQuotients (D : Datum) (p d : ℕ) : Prop :=
  ∀ x : Vec, ∃ q : ℕ, (d : ℤ) * D.Q x = 4*p*q+(D.A x)^2

/-- The two geometric facts actually needed are nonnegative Gram minors
and their divisibility by four times the ramified prime. -/
theorem gramQuotients_of_dvd (D : Datum) {p d : ℕ} (hp : 0 < p)
    (hpos : ∀ x, (D.A x)^2 ≤ (d : ℤ)*D.Q x)
    (hdiv : ∀ x, (4*(p : ℤ)) ∣ (d : ℤ)*D.Q x-(D.A x)^2) :
    GramQuotients D p d := by
  intro x
  obtain ⟨k,hk⟩ := hdiv x
  have hkp : 0 ≤ k := by
    apply nonneg_of_mul_nonneg_right (a := 4*(p : ℤ))
    · rw [← hk]
      exact sub_nonneg.mpr (hpos x)
    · positivity
  exact ⟨k.toNat, by rw [Int.toNat_of_nonneg hkp]; linarith only [hk]⟩

/-- In even ternary Clifford coordinates the arithmetic hypotheses on the
adjugate Gram form imply the integral nonnegative quotient used below. -/
theorem gramQuotients_of_clifford (D : Datum) (M : GrossCrossings.Plane.Mat)
    {p d : ℕ} (hp : 0 < p) (hM : M.IsSymm) (hdiag : ∀ i, Even (M i i))
    (hdet : M.det = 2 * (p : ℤ))
    (hpos : ∀ x, 0 ≤ Matrix.toBilin' M x x)
    (hform : D.form = GrossCrossings.Plane.grossForm M) (hd : D.d = (d : ℤ)) :
    GramQuotients D p d := by
  apply gramQuotients_of_dvd D hp
  · intro x
    apply sub_nonneg.mp
    rw [← hd]
    simp only [Datum.d, Datum.Q, Datum.A, hform, GrossCrossings.Plane.gross_gram_identity M hM,
      hdet]
    exact mul_nonneg (by positivity) (hpos _)
  · intro x
    rw [← hd]
    simpa only [Datum.d, Datum.Q, Datum.A, hform] using
      GrossCrossings.Plane.four_mul_dvd_gram M (p : ℤ) hM hdiag hdet D.v x

private theorem unique_for_shell {D : Datum} {p d q n a : ℕ}
    (hp : p.Prime) (hg : 28*d < p) (hD : GramQuotients D p d)
    (hn : n ≤ 7*p) (ht : (d : ℤ)*n = 4*p*q+(a : ℤ)^2) :
    UniqueAbs D (n : ℤ) (a : ℤ) := by
  intro x hx
  obtain ⟨i,hi⟩ := hD x
  rw [hx] at hi
  exact common_sign hp hg (by exact_mod_cast hn) hi ht

/-- A strict ordinary representation count at one short shell produces more than
half the square root of p/d distinct, positive shell discrepancies through 7p.
The cardinality conclusion is stated without square roots. -/
theorem amplify (D E : Datum) {p d n₀ : ℕ} (hp : p.Prime)
    (h100 : 100 < p) (hd : 0 < d) (hs : d^4 ≤ p)
    (hdD : D.d = (d : ℤ)) (hdE : E.d = (d : ℤ))
    (hD : GramQuotients D p d) (hE : GramQuotients E p d)
    (hn₀ : n₀ ≤ 6*p) (h₀ : shellCount E n₀ < shellCount D n₀) :
    ∃ S : Finset ℕ, (∀ n ∈ S, 0 < n ∧ n ≤ 7*p ∧ shellCount E n < shellCount D n)
        ∧ p < d*(2*S.card)^2 := by
  classical
  obtain ⟨w,hw⟩ := (shellCount_pos_iff D n₀).mp (by omega)
  obtain ⟨q,hq⟩ := hD w
  let a₀ := (D.A w).natAbs
  have hsq : (a₀ : ℤ)^2 = (D.A w)^2 := by
    change ((D.A w).natAbs : ℤ)^2 = _
    rw [← Int.abs_eq_natAbs, sq_abs]
  rw [hw, ← hsq] at hq
  have hgap := small_minimum h100 hd hs
  have h7 : n₀ ≤ 7*p := by omega
  have hD₀ := unique_for_shell hp hgap hD h7 hq
  have hE₀ := unique_for_shell hp hgap hE h7 hq
  obtain ⟨A,hA,hcard⟩ := GrossCrossings.exists_many_congruent_parameters p d a₀ h100 hd hs
  let f := shellIndex p d q
  refine ⟨A.image f, ?_, ?_⟩
  · intro n hn
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hap,hab,har⟩ := hA a ha
    obtain ⟨k,hk,hn,hnorm⟩ := index_of_residue hd hq har
    have hnpos : 0 < f a := by
      apply Nat.pos_of_ne_zero
      intro hz
      change shellIndex p d q a = 0 at hz
      rw [hz, Nat.mul_zero] at hnorm
      have : 0 < a^2 := pow_pos hap 2
      omega
    have hnat : d*n₀=4*p*q+a₀^2 := by exact_mod_cast hq
    have hbound : f a ≤ 7*p := by
      dsimp [f]
      apply Nat.le_of_mul_le_mul_left (c := d) _ hd
      rw [hnorm]
      nlinarith [Nat.mul_le_mul_left d hn₀]
    have ht : (d : ℤ)*(f a : ℤ)=4*p*q+(a : ℤ)^2 := by exact_mod_cast hnorm
    refine ⟨hnpos, hbound, ?_⟩
    apply propagate_strict D E (n₀ : ℤ) (f a : ℤ) (a₀ : ℤ) (a : ℤ) k
      (hdE.trans hdD.symm) (by exact_mod_cast hap)
    · simpa only [hdD] using hk
    · simpa only [hdD] using hn
    · exact hD₀
    · exact hE₀
    · exact unique_for_shell hp hgap hD hbound ht
    · exact unique_for_shell hp hgap hE hbound ht
    · exact h₀
  · have hinj : Set.InjOn f A := by
      intro x hx y hy hxy
      obtain ⟨_,_,_,hxn⟩ := index_of_residue hd hq (hA x hx).2.2
      obtain ⟨_,_,_,hyn⟩ := index_of_residue hd hq (hA y hy).2.2
      change shellIndex p d q x = shellIndex p d q y at hxy
      rw [hxy, hyn] at hxn
      nlinarith
    rwa [Finset.card_image_of_injOn hinj]

end GrossCrossings.Amplification
