import GrossCrossings.Directional.DiagonalBlock
import GrossCrossings.Directional.DiagonalEigen
import GrossCrossings.Directional.DiagonalRefined
import GrossCrossings.Directional.BlockUnitCRT

/-!
# A complementary kernel bound by an integral quarter-turn

On the kernel at r, apply J adj(C) / r. This map is integral,
injective and lands in the kernel at D/r. The resulting short box
lets the elementary slot bound count that image with a linear cost.
-/

namespace GrossCrossings.Directional.CriticalEnergy.Tail

open Finset Diagonal ReturnArithmetic

variable {a b u i j : ℤ} {D M U r : ℕ} {W : Finset Vec}

/-- The radius bound is inclusive. -/
def Bounded (W : Finset Vec) (U : ℕ) : Prop :=
  ∀ v ∈ W, |v.1| ≤ (U : ℤ) ∧ |v.2| ≤ (U : ℤ)

theorem centered {N : ℕ} (h : Bounded W N) :
    InBox W (-(N : ℤ), -(N : ℤ)) (2*N) := by
  intro v hv
  obtain ⟨hx, hy⟩ := h v hv
  dsimp
  rw [abs_le] at hx hy
  omega

def rotate (a b u : ℤ) (r : ℕ) (v : Vec) : Vec :=
  ((u*v.1-a*v.2) / (r : ℤ), (b*v.1-u*v.2) / (r : ℤ))

theorem rotate_rows (hm : minor a b u = D)
    (hc : IsCoprime (D : ℤ) (form a b u i j)) (hr : r ∈ D.divisors)
    {v : Vec} (hv : v ∈ kernel W (coordinate a b u i j) r) :
    (r : ℤ) * (rotate a b u r v).1 = u*v.1-a*v.2 ∧
      (r : ℤ) * (rotate a b u r v).2 = b*v.1-u*v.2 := by
  have hd : (r : ℤ) ∣ minor a b u := by
    rw [hm]
    exact_mod_cast (Nat.mem_divisors.mp hr).1
  have he : (r : ℤ) ∣ pairing a b u i j v.1 v.2 := (mem_filter.mp hv).2
  obtain ⟨hx, hy⟩ := DiagonalEigen.adj_divisibility (hm.symm ▸ hc) hd he
  exact ⟨Int.mul_ediv_cancel' (by rw [← neg_sub]; exact dvd_neg.mpr hy),
    Int.mul_ediv_cancel' hx⟩

/-- Recovery of both coordinates with a nonzero common multiplier. -/
theorem rotate_recover (hm : minor a b u = D)
    (hc : IsCoprime (D : ℤ) (form a b u i j)) (hr : r ∈ D.divisors)
    {v : Vec} (hv : v ∈ kernel W (coordinate a b u i j) r) :
    let t := rotate a b u r v
    ((D/r : ℕ) : ℤ) * v.1 = -u*t.1+a*t.2 ∧
      ((D/r : ℕ) : ℤ) * v.2 = -b*t.1+u*t.2 := by
  obtain ⟨hx, hy⟩ := rotate_rows hm hc hr hv
  have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hr).ne'
  have hd : (r : ℤ) * ((D/r : ℕ) : ℤ) = minor a b u := by
    rw [hm]
    exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hr).1
  dsimp only
  constructor <;> apply mul_left_cancel₀ hr0 <;> rw [← mul_assoc, hd, minor]
  · linear_combination u * hx - a * hy
  · linear_combination b * hx - u * hy

private theorem row_bound {x y : ℤ} (hb : |b| ≤ (M : ℤ)) (hu : |u| ≤ (M : ℤ))
    (hx : |x| ≤ (U : ℤ)) (hy : |y| ≤ (U : ℤ)) :
    |b*x-u*y| ≤ ((2*M*U : ℕ) : ℤ) := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h := add_le_add (mul_le_mul hb hx (abs_nonneg _) (Int.natCast_nonneg _))
    (mul_le_mul hu hy (abs_nonneg _) (Int.natCast_nonneg _))
  apply h.trans
  push_cast
  exact le_of_eq (by ring)

theorem complementary_kernel (hm : minor a b u = D)
    (hc : IsCoprime (D : ℤ) (form a b u i j)) (hr : r ∈ D.divisors)
    (hM : |a| ≤ (M : ℤ) ∧ |b| ≤ (M : ℤ) ∧ |u| ≤ (M : ℤ))
    (hb : Bounded W U) (hwidth : 2*M*U < D) :
    (kernel W (coordinate a b u i j) r).card * r ≤ 20*(r + U*M) := by
  let s := coordinate a b u i j
  let T := kernel W s r
  let f := rotate a b u r
  let N := 2*M*U/r+1
  have hrp := Nat.pos_of_mem_divisors hr
  have hdr := (Nat.mem_divisors.mp hr).1
  have hd : D/r ∈ D.divisors := Nat.mem_divisors.mpr
    ⟨Nat.div_dvd_of_dvd hdr, (Nat.mem_divisors.mp hr).2⟩
  have hq : ((D/r : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have hN : N ≤ D/r := by
    apply (Nat.div_lt_iff_lt_mul hrp).mpr
    rwa [Nat.div_mul_cancel hdr]
  have hinj : Set.InjOn f (T : Set Vec) := by
    intro v hv z hz he
    obtain ⟨hx, hy⟩ := rotate_recover hm hc hr hv
    obtain ⟨hx', hy'⟩ := rotate_recover hm hc hr hz
    unfold f at he
    rw [he] at hx hy
    exact Prod.ext (mul_left_cancel₀ hq (hx.trans hx'.symm))
      (mul_left_cancel₀ hq (hy.trans hy'.symm))
  have hsub : T.image f ⊆ kernel (T.image f) s (D/r) := by
    intro z hz
    refine mem_filter.mpr ⟨hz, ?_⟩
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
    obtain ⟨hx, hy⟩ := rotate_recover hm hc hr hv
    refine ⟨j*v.1-i*v.2, ?_⟩
    change (b*i-u*j)*(rotate a b u r v).1 + (a*j-u*i)*(rotate a b u r v).2 = _
    linear_combination -j * hx + i * hy
  have hbox : Bounded (T.image f) N := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
    obtain ⟨hvx, hvy⟩ := hb v (mem_filter.mp hv).1
    obtain ⟨hx, hy⟩ := rotate_rows hm hc hr hv
    have aux (z : ℤ) (hz : |(r : ℤ)*z| ≤ ((2*M*U : ℕ) : ℤ)) : |z| ≤ (N : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg r), mul_comm] at hz
      have h : |z| ≤ ((2*M*U/r : ℕ) : ℤ) := by
        rw [Int.natCast_ediv, Int.le_ediv_iff_mul_le (by exact_mod_cast hrp)]
        exact hz
      unfold N
      omega
    exact ⟨aux _ (hx.symm ▸ row_bound hM.2.2 hM.1 hvx hvy),
      aux _ (hy.symm ▸ row_bound hM.2.1 hM.2.2 hvx hvy)⟩
  have hunit : IsCoprime (D : ℤ) (linear (b*i-u*j) (a*j-u*i) (i,j)) := by
    rw [show linear (b*i-u*j) (a*j-u*i) (i,j) = form a b u i j by simp [linear, form]; ring]
    exact hc
  have hNp : 0 < N := Nat.succ_pos _
  have hs := kernel_scaled (centered hbox) (by omega) hunit hd
  have ht := card_le_card hsub
  rw [card_image_of_injOn hinj] at ht
  have hl : T.card ≤ 10*N := by
    apply le_of_mul_le_mul_right _ (Nat.pos_of_mem_divisors hd)
    apply (Nat.mul_le_mul_right (D/r) ht).trans
    apply hs.trans
    linarith only [Nat.mul_le_mul_left N hN]
  apply (Nat.mul_le_mul_right r hl).trans
  unfold N
  linarith only [Nat.div_mul_le_self (2*M*U) r, Nat.zero_le r]

end GrossCrossings.Directional.CriticalEnergy.Tail
