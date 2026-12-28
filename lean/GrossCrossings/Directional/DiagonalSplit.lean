import GrossCrossings.Directional.ReturnArithmetic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Square collisions at every divisor of a binary minor

Taking two factors with product d, without requiring coprimality,
keeps the argument valid even when the minor contains large squares.
-/

namespace GrossCrossings.Directional.Diagonal
open Finset ReturnArithmetic

abbrev Vec := ℤ × ℤ

theorem square_split {d : ℕ} (hd : 0 < d) {x y : ℤ}
    (he : (d:ℤ) ∣ x^2 - y^2) :
    ∃ r ∈ d.divisors, (r:ℤ) ∣ x-y ∧ ((d/r:ℕ):ℤ) ∣ x+y := by
  rw [sq_sub_sq, mul_comm] at he
  have ht := Int.natAbs_dvd_natAbs.mpr he
  rw [Int.natAbs_natCast, Int.natAbs_mul] at ht
  obtain ⟨r,q,hr,hq,heq⟩ := exists_dvd_and_dvd_of_dvd_mul ht
  have hrp : 0 < r := Nat.pos_of_dvd_of_pos (by rw [heq]; exact dvd_mul_right ..) hd
  have hq' : d / r = q := by rw [heq,Nat.mul_div_cancel_left _ hrp]
  exact ⟨r,Nat.mem_divisors.mpr ⟨by rw [heq]; exact dvd_mul_right ..,hd.ne'⟩,
    Int.natAbs_dvd_natAbs.mp (by simpa using hr),
    Int.natAbs_dvd_natAbs.mp (by rw [hq',Int.natAbs_natCast]; exact hq)⟩

def kernel (W : Finset Vec) (s : Vec →+ ℤ) (r : ℕ) :=
  W.filter (fun v => (r:ℤ) ∣ s v)

def collisions (V : Finset Vec) (s : Vec →+ ℤ) (d : ℕ) :=
  (V ×ˢ V).filter (fun pair => (d:ℤ) ∣ s pair.1 ^ 2 - s pair.2 ^ 2)

private def transform (p : Vec × Vec) := (p.1-p.2,p.1+p.2)

private theorem transform_inj : Function.Injective transform := by
  rintro ⟨⟨x,y⟩,⟨z,t⟩⟩ ⟨⟨x',y'⟩,⟨z',t'⟩⟩ h
  simp [transform, Prod.ext_iff] at h ⊢
  omega

/-- The map into the union of products of kernels is injective.
The products may overlap, which only enlarges the upper bound. -/
theorem collision_bound {d : ℕ} (hd : 0 < d) (V W : Finset Vec) (s : Vec →+ ℤ)
    (hW : ∀ v ∈ V, ∀ w ∈ V, v-w ∈ W ∧ v+w ∈ W) :
    (collisions V s d).card ≤
      ∑ r ∈ d.divisors, (kernel W s r).card * (kernel W s (d/r)).card := by
  let f (r : ℕ) := kernel W s r ×ˢ kernel W s (d/r)
  have hu : (collisions V s d).image transform ⊆ d.divisors.biUnion f := by
    intro z hz
    obtain ⟨⟨v,w⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,he⟩ := mem_filter.mp h
    obtain ⟨hv,hw⟩ := mem_product.mp hp
    obtain ⟨r,hr,h₁,h₂⟩ := square_split hd he
    obtain ⟨h₃,h₄⟩ := hW v hv w hw
    refine mem_biUnion.mpr ⟨r,hr,mem_product.mpr ⟨mem_filter.mpr ⟨h₃,?_⟩,
      mem_filter.mpr ⟨h₄,?_⟩⟩⟩
    · exact (map_sub s v w).symm ▸ (show (r:ℤ) ∣ s v - s w from h₁)
    · exact (map_add s v w).symm ▸ (show ((d/r:ℕ):ℤ) ∣ s v + s w from h₂)
  rw [← card_image_of_injective _ transform_inj]
  apply (card_le_card hu).trans
  simpa only [f,card_product] using (card_biUnion_le (s := d.divisors) (t := f))

/-- Every true form collision is a square collision. -/
theorem form_to_squares {a b u i j x y x' y' d : ℤ}
    (hd : d ∣ minor a b u)
    (he : d ∣ form a b u x y - form a b u x' y') :
    d ∣ pairing a b u i j x y ^ 2 - pairing a b u i j x' y' ^ 2 := by
  have h := dvd_sub (dvd_mul_of_dvd_right he (form a b u i j))
    (dvd_mul_of_dvd_left hd ((i*y-j*x)^2 - (i*y'-j*x')^2))
  have hid : pairing a b u i j x y ^ 2 - pairing a b u i j x' y' ^ 2 =
      form a b u i j * (form a b u x y - form a b u x' y') -
        minor a b u * ((i*y-j*x)^2 - (i*y'-j*x')^2) := by
    linarith only [gram a b u i j x y, gram a b u i j x' y']
  rw [hid]
  exact h

end GrossCrossings.Directional.Diagonal
