import GrossCrossings.Directional.DiagonalSplit

/-!
# Counting a subkernel on a set with injective reduction

For D = r q, divide the values divisible by r by that factor and
reduce modulo q. This costs at most q choices, including the value zero.
-/

namespace GrossCrossings.Directional.Diagonal
open Finset

def Separated (W : Finset Vec) (s : Vec →+ ℤ) (D : ℕ) : Prop :=
  ∀ v ∈ W, ∀ w ∈ W, (D : ℤ) ∣ s v - s w → v = w

theorem kernel_card_mod {D r q : ℕ} (hD : 0 < D) (hd : r*q = D)
    {W : Finset Vec} {s : Vec →+ ℤ} (hs : Separated W s D) :
    (kernel W s r).card ≤ q := by
  have hq : 0 < q := Nat.pos_of_dvd_of_pos (by rw [←hd]; exact dvd_mul_left ..) hD
  have hq' : 0 < (q:ℤ) := by exact_mod_cast hq
  let f (v : Vec) := s v / r
  let g (v : Vec) := (f v % (q:ℤ)).toNat
  have hg (v : Vec) : (g v : ℤ) = f v % (q:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hq'.ne')
  have hsub : (kernel W s r).image g ⊆ range q := by
    intro m hm
    obtain ⟨v,_,rfl⟩ := mem_image.mp hm
    apply mem_range.mpr
    have h : (g v : ℤ) < q := by rw [hg]; exact Int.emod_lt_of_pos _ hq'
    exact_mod_cast h
  have hinj : Set.InjOn g (kernel W s r : Set Vec) := by
    intro v hv w hw he
    obtain ⟨hv',hvr⟩ := mem_filter.mp hv
    obtain ⟨hw',hwr⟩ := mem_filter.mp hw
    apply hs v hv' w hw'
    have he' : f w ≡ f v [ZMOD (q:ℤ)] := by
      change f w % (q:ℤ) = f v % (q:ℤ)
      rw [← hg,← hg,he]
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp he'
    have hvf : (r:ℤ) * f v = s v := Int.mul_ediv_cancel_of_dvd hvr
    have hwf : (r:ℤ) * f w = s w := Int.mul_ediv_cancel_of_dvd hwr
    refine ⟨k,?_⟩
    rw [← hd,Nat.cast_mul,← hvf,← hwf,← mul_sub,hk,mul_assoc]
  have h := card_le_card hsub
  rwa [card_image_of_injOn hinj,card_range] at h

/-- For D = r q the smaller kernel bound and the congruence bound
can be combined in either order. The side hypothesis is only used
when its modulus is no greater than U. -/
theorem kernel_product {D r q U A : ℕ} (hD : 0 < D) (hd : r*q = D)
    {W : Finset Vec} {s : Vec →+ ℤ} (hs : Separated W s D)
    (hshort : ∀ t ∈ D.divisors, t ≤ U →
      (kernel W s t).card * t ≤ A * U^2)
    (hlong : ∀ t ∈ D.divisors, U < t → (kernel W s t).card ≤ A * U)
    (ha : 1 ≤ A) :
    (kernel W s r).card * (kernel W s q).card ≤ A^2 * U^2 := by
  have hr : r ∈ D.divisors := Nat.mem_divisors.mpr ⟨⟨q,hd.symm⟩,hD.ne'⟩
  have hq : q ∈ D.divisors := Nat.mem_divisors.mpr ⟨⟨r,hd.symm.trans (mul_comm ..)⟩,hD.ne'⟩
  have hA : A*U^2 ≤ A^2*U^2 :=
    Nat.mul_le_mul_right _ (le_self_pow₀ ha (by decide : (2:ℕ) ≠ 0))
  rcases le_or_gt r U with h|h
  · exact (Nat.mul_le_mul_left _ (kernel_card_mod hD ((mul_comm ..).trans hd) hs)).trans
      ((hshort _ hr h).trans hA)
  rcases le_or_gt q U with k|k
  · rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (kernel_card_mod hD hd hs)).trans ((hshort _ hq k).trans hA)
  · rw [← mul_pow, sq]
    exact Nat.mul_le_mul (hlong _ hr h) (hlong _ hq k)

theorem full_collision_bound {D U A : ℕ} (hD : 0 < D)
    {V W : Finset Vec} {s : Vec →+ ℤ}
    (hW : ∀ v ∈ V, ∀ w ∈ V, v-w ∈ W ∧ v+w ∈ W)
    (hs : Separated W s D)
    (hshort : ∀ t ∈ D.divisors, t ≤ U → (kernel W s t).card * t ≤ A * U^2)
    (hlong : ∀ t ∈ D.divisors, U < t → (kernel W s t).card ≤ A * U)
    (ha : 1 ≤ A) :
    (collisions V s D).card ≤ D.divisors.card * (A^2 * U^2) := by
  apply (collision_bound hD V W s hW).trans
  apply (sum_le_sum (s := D.divisors) (fun r hr =>
    kernel_product hD (Nat.mul_div_cancel' (Nat.mem_divisors.mp hr).1) hs hshort hlong ha)).trans
  rw [sum_const,smul_eq_mul]

end GrossCrossings.Directional.Diagonal
