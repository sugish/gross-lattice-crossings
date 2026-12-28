import GrossCrossings.Directional.DiagonalKernel
import Mathlib.Data.Int.Interval

/-!
# Slicing the kernel of a primitive linear coordinate

A unit value modulo D suffices. Neither coordinate coefficient
has to be a unit. The rectangle may cross the origin.
-/

namespace GrossCrossings.Directional.Diagonal
open Finset

def linear (f g : ℤ) : Vec →+ ℤ where
  toFun v := f * v.1 + g * v.2
  map_zero' := by simp
  map_add' := by intros; simp; ring

def InBox (W : Finset Vec) (A : Vec) (U : ℕ) : Prop :=
  ∀ v ∈ W, (A.1 ≤ v.1 ∧ v.1 ≤ A.1 + U) ∧ (A.2 ≤ v.2 ∧ v.2 ≤ A.2 + U)

private theorem unique_slot {m x y a : ℤ} (he : (x-a)/m = (y-a)/m)
    (hc : x ≡ y [ZMOD m]) : x = y := by
  have h := hc.sub_right a
  change (x-a)%m = (y-a)%m at h
  have hx := Int.emod_add_mul_ediv (x-a) m
  have hy := Int.emod_add_mul_ediv (y-a) m
  rw [he,h] at hx
  omega

private theorem slot_mem {m U : ℕ} {x a : ℤ} (hm : 0 < m) (hx : a ≤ x ∧ x ≤ a+U) :
    (x-a)/(m:ℤ) ∈ Icc (0:ℤ) ((U/m:ℕ):ℤ) := by
  have h : 0 ≤ (m:ℤ) := Int.natCast_nonneg _
  rw [mem_Icc,Int.natCast_ediv]
  exact ⟨Int.ediv_nonneg (by omega) h,Int.ediv_le_ediv (by omega) (by omega)⟩

private theorem slot_bound {m n U : ℕ} {A : Vec} {V : Finset Vec}
    (hm : 0 < m) (hn : 0 < n) (hb : InBox V A U)
    (hx : ∀ v ∈ V, ∀ w ∈ V, v.1 ≡ w.1 [ZMOD (m:ℤ)])
    (hy : ∀ v ∈ V, ∀ w ∈ V, v.1 = w.1 → v.2 ≡ w.2 [ZMOD (n:ℤ)]) :
    V.card ≤ (U/m+1)*(U/n+1) := by
  let tag (v : Vec) := ((v.1-A.1)/(m:ℤ),(v.2-A.2)/(n:ℤ))
  have hf : Set.InjOn tag (V : Set Vec) := by
    intro v hv w hw he
    have he₁ := unique_slot (congrArg Prod.fst he) (hx v hv w hw)
    exact Prod.ext he₁ (unique_slot (congrArg Prod.snd he) (hy v hv w hw he₁))
  have hsub : V.image tag ⊆ Icc (0:ℤ) ((U/m:ℕ):ℤ) ×ˢ Icc (0:ℤ) ((U/n:ℕ):ℤ) := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    exact mem_product.mpr ⟨slot_mem hm (hb v hv).1,slot_mem hn (hb v hv).2⟩
  have h := card_le_card hsub
  rw [card_image_of_injOn hf,card_product,Int.card_Icc,Int.card_Icc] at h
  simpa [-Int.natCast_ediv] using h

theorem linear_slots {D r : ℕ} {W : Finset Vec} {f g : ℤ} {e : Vec}
    (hr : r ∈ D.divisors) (hu : IsCoprime (D:ℤ) (linear f g e)) :
    ∃ m n : ℕ, m*n = r ∧ 0 < m ∧ 0 < n ∧
      (∀ v ∈ kernel W (linear f g) r, ∀ w ∈ kernel W (linear f g) r,
        v.1 ≡ w.1 [ZMOD (m:ℤ)]) ∧
      (∀ v ∈ kernel W (linear f g) r, ∀ w ∈ kernel W (linear f g) r,
        v.1 = w.1 → v.2 ≡ w.2 [ZMOD (n:ℤ)]) := by
  have hr' : 0 < (r:ℤ) := by exact_mod_cast Nat.pos_of_mem_divisors hr
  let m := Int.gcd (r:ℤ) g
  have hm : 0 < m := Int.gcd_pos_of_ne_zero_left g hr'.ne'
  have hm' : (m:ℤ) ∣ (r:ℤ) := Int.gcd_dvd_left ..
  have hg : (m:ℤ) ∣ g := Int.gcd_dvd_right ..
  have hmD := hm'.trans (Int.natCast_dvd_natCast.mpr (Nat.mem_divisors.mp hr).1)
  have hmul : m * (r/m) = r := Nat.mul_div_cancel' (Int.natCast_dvd_natCast.mp hm')
  have hn : 0 < r/m := Nat.pos_of_dvd_of_pos
    (show r/m ∣ r from ⟨m,hmul.symm.trans (Nat.mul_comm ..)⟩)
    (Nat.pos_of_mem_divisors hr)
  have hx (v : Vec) (hv : v ∈ kernel W (linear f g) r) : (m:ℤ) ∣ v.1 := by
    apply (hu.of_isCoprime_of_dvd_left hmD).dvd_of_dvd_mul_right
    have hd := hm'.trans (mem_filter.mp hv).2
    rw [show v.1 * linear f g e =
        linear f g v * e.1 + g * (v.1*e.2-v.2*e.1) by simp [linear]; ring]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hg _)
  refine ⟨m,r/m,hmul,hm,hn,?_,?_⟩
  · intro v hv w hw
    exact Int.modEq_iff_dvd.mpr (dvd_sub (hx w hw) (hx v hv))
  · intro v hv w hw he
    rw [Int.natCast_ediv]
    apply Int.ModEq.cancel_right_div_gcd (c := g) hr'
    rw [Int.modEq_iff_dvd,show w.2*g-v.2*g = linear f g w - linear f g v by
      simp [linear,he]; ring]
    exact dvd_sub (mem_filter.mp hw).2 (mem_filter.mp hv).2

private theorem slot_product {U m n : ℕ} (hu : 0 < U) (hm : 0 < m) (hn : 0 < n) :
    (U/m+1)*(U/n+1)*(m*n) ≤ U^2 + 3*U*(m*n) := by
  have h (r : ℕ) : (U/r+1)*r ≤ U+r := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have h₁ := Nat.le_mul_of_pos_right m hn
  have h₂ := Nat.le_mul_of_pos_left n hm
  calc
    _ = ((U/m+1)*m)*((U/n+1)*n) := by ring
    _ ≤ (U+m)*(U+n) := Nat.mul_le_mul (h _) (h _)
    _ ≤ _ := by
      linarith only [Nat.mul_le_mul_left U h₁, Nat.mul_le_mul_left U h₂,
        Nat.le_mul_of_pos_left (m*n) hu]

theorem kernel_scaled {D r U : ℕ} {W : Finset Vec} {A : Vec} {f g : ℤ} {e : Vec}
    (hb : InBox W A U) (hU : 0 < U)
    (hu : IsCoprime (D:ℤ) (linear f g e)) (hr : r ∈ D.divisors) :
    (kernel W (linear f g) r).card * r ≤ U^2 + 3*U*r := by
  obtain ⟨m,n,hprod,hm,hn,hx,hy⟩ := linear_slots (W := W) hr hu
  have hbw : InBox (kernel W (linear f g) r) A U :=
    fun v hv => hb v (mem_filter.mp hv).1
  apply (Nat.mul_le_mul_right r (slot_bound hm hn hbw hx hy)).trans
  rw [← hprod]
  exact slot_product hU hm hn

theorem sharp_collision {D U : ℕ} {V W : Finset Vec} {A : Vec} {f g : ℤ} {e : Vec}
    (hD : 0 < D) (hb : InBox W A U) (hU : 0 < U)
    (hu : IsCoprime (D:ℤ) (linear f g e)) (hs : Separated W (linear f g) D)
    (hW : ∀ v ∈ V, ∀ w ∈ V, v-w ∈ W ∧ v+w ∈ W) :
    (collisions V (linear f g) D).card ≤ D.divisors.card * (16 * U^2) := by
  refine full_collision_bound (A := 4) hD hW hs ?_ ?_ (by decide)
  · intro r hr h
    linarith only [kernel_scaled hb hU hu hr, Nat.mul_le_mul_left U h]
  · intro r hr h
    apply le_of_mul_le_mul_right _ (Nat.pos_of_mem_divisors hr)
    linarith only [kernel_scaled hb hU hu hr, Nat.mul_le_mul_left U h.le]

end GrossCrossings.Directional.Diagonal
