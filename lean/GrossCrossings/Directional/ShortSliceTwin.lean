import GrossCrossings.Directional.ShortSliceBound
import GrossCrossings.Directional.TwinMinima
import GrossCrossings.Directional.LowerTwinBound
import Mathlib.Data.Int.GCD

/-! # Nonzero congruence points at complementary divisors

For a primitive symmetric matrix C, the determinant of any two points
satisfying adj(C)v ≡ 0 mod r vanishes modulo r. Hence the determinant
slice estimate applies to the full set of nonzero points in the box.
-/

namespace GrossCrossings.Directional.ShortSliceTwin

open TwinMinima
open ShortSliceBound (det)

variable {a b u r s R U L M : ℤ} {v w : V}

/-- Content one, without a choice of Bézout coefficients. -/
def Primitive (a b u : ℤ) : Prop :=
  ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ u → d ∣ 1

private theorem dvd_gcd_mul {x y z : ℤ} (hx : r ∣ x*z) (hy : r ∣ y*z) :
    r ∣ (Int.gcd x y : ℤ)*z := by
  rw [Int.gcd_eq_gcd_ab]
  rw [show (x*Int.gcdA x y + y*Int.gcdB x y)*z =
      x*z*Int.gcdA x y + y*z*Int.gcdB x y by ring]
  exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _)

theorem det_dvd (hp : Primitive a b u) (hv : mem a b u r v) (hw : mem a b u r w) :
    r ∣ det v w := by
  have ha : r ∣ a*det v w := by
    rw [show a*det v w = (a*w.2-u*w.1)*v.1 - (a*v.2-u*v.1)*w.1 by unfold det; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hw.2 _) (dvd_mul_of_dvd_left hv.2 _)
  have hb : r ∣ b*det v w := by
    rw [show b*det v w = (b*v.1-u*v.2)*w.2 - (b*w.1-u*w.2)*v.2 by unfold det; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hv.1 _) (dvd_mul_of_dvd_left hw.1 _)
  have hu : r ∣ u*det v w := by
    rw [show u*det v w = (b*v.1-u*v.2)*w.1 - (b*w.1-u*w.2)*v.1 by unfold det; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hv.1 _) (dvd_mul_of_dvd_left hw.1 _)
  have hg := dvd_gcd_mul (dvd_gcd_mul ha hb) hu
  have hg' := Int.gcd_dvd_left (Int.gcd a b : ℤ) u
  have h1 := hp _ (hg'.trans (Int.gcd_dvd_left a b)) (hg'.trans (Int.gcd_dvd_right a b))
    (Int.gcd_dvd_right _ _)
  simpa using hg.trans (mul_dvd_mul h1 (dvd_refl (det v w)))

theorem sub_mem (hv : mem a b u r v) (hw : mem a b u r w) :
    mem a b u r (v-w) := by
  constructor
  · rw [show b*(v-w).1-u*(v-w).2 = (b*v.1-u*v.2)-(b*w.1-u*w.2) by
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring]
    exact dvd_sub hv.1 hw.1
  · rw [show a*(v-w).2-u*(v-w).1 = (a*v.2-u*v.1)-(a*w.2-u*w.1) by
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring]
    exact dvd_sub hv.2 hw.2

/-- All nonzero points in the closed square, retaining both signs. -/
def points (a b u r U : ℤ) : Finset V :=
  (Finset.Icc (-U) U ×ˢ Finset.Icc (-U) U).filter
    fun v => v ≠ 0 ∧ r ∣ b*v.1-u*v.2 ∧ r ∣ a*v.2-u*v.1

@[simp] theorem mem_points :
    v ∈ points a b u r U ↔ size v ≤ U ∧ v ≠ 0 ∧ mem a b u r v := by
  simp only [points, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    size, max_le_iff, abs_le, mem]

theorem single_bound (hp : Primitive a b u) (hr : 0 < r) (hU : 0 ≤ U)
    (hL : IsMinimum a b u r L) :
    ((points a b u r U).card : ℝ) ≤ 12 * (U:ℝ)^2 / r + 3 * (U:ℝ) / L := by
  have hl := minimum_pos hL
  by_cases h : L ≤ U
  · obtain ⟨v,hv,_,he⟩ := hL.1
    apply ShortSliceBound.card hl h hr (v := v) he
    · exact fun x hx => (mem_points.mp hx).1
    · exact fun x hx => det_dvd hp hv (mem_points.mp hx).2.2
    · exact fun x hx y hy hne => hL.2 _ (sub_mem (mem_points.mp hx).2.2
        (mem_points.mp hy).2.2) (sub_ne_zero.mpr hne)
  have he : points a b u r U = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨hsize,hn,hm⟩ := mem_points.mp hv
    exact h ((hL.2 v hm hn).trans hsize)
  rw [he,Finset.card_empty,Nat.cast_zero]
  positivity

/-- Apply the real estimate at radius 4U. The factor 3/4 recovers both
coefficients in the one-lattice estimate without loss. -/
private theorem scaled (hp : Primitive a b u) (hr : 0 < r) (hU : 0 ≤ U)
    (hL : IsMinimum a b u r L) :
    ((points a b u r U).card : ℝ) ≤
      3/4 * ((4*(U:ℝ))^2 / r + (4*(U:ℝ)) / L) := by
  refine (single_bound hp hr hU hL).trans (le_of_eq ?_)
  ring

/-- Counts of the actual nonzero points in the two congruence lattices.
Only the first minimum of the r-lattice occurs in the conclusion. -/
theorem product (hp : Primitive a b u)
    (hr : 0 < r) (hs : 0 < s) (hR : 0 < R) (hU : 0 ≤ U)
    (hD : r*s = a*b-u^2) (ha : |a|+|u| ≤ 2*R) (hb : |b|+|u| ≤ 2*R)
    (hdet : R^2 ≤ 2*(a*b-u^2)) (hrR : r ≤ 2*R)
    (hL : IsMinimum a b u r L) :
    ((points a b u r U).card : ℝ) * (points a b u s U).card ≤
      288*(U:ℝ)^4/(R:ℝ)^2 + 288*(U:ℝ)^3/R + 36*(U:ℝ)^2*r/(R*(L:ℝ)^2) := by
  obtain ⟨M,hM⟩ := exists_minimum a b u hs
  have hcmp := (TwinMinima.compare hr hs hR hD ha hb hdet hL hM).1
  have hpos := minimum_pos hL
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hcmp' : (R:ℝ)*L / (4*r) ≤ M := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm (M:ℝ)]
    exact_mod_cast hcmp
  have hdet' : (R:ℝ)^2/2 ≤ (r:ℝ)*s := by
    rw [← hD] at hdet
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm _ (2:ℝ)]
    exact_mod_cast hdet
  have hprod := LowerTwinBound.product_explicit (U := 4*(U:ℝ)) (by positivity)
    (by exact_mod_cast hR) (by exact_mod_cast hr) (by exact_mod_cast hs)
    hdet' (by exact_mod_cast hrR) hL1 hcmp'
  have hc := scaled hp hr hU hL
  have hd := scaled hp hs hU hM
  refine (mul_le_mul hc hd (by positivity) (le_trans (by positivity) hc)).trans ?_
  calc
    _ = (9/16:ℝ) * (((4*(U:ℝ))^2/r + (4*(U:ℝ))/L) *
        ((4*(U:ℝ))^2/s + (4*(U:ℝ))/M)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (show (0:ℝ) ≤ 9/16 by positivity)
    _ = _ := by ring

/-- The last term saves a factor K if r is small or the first minimum
is large. The parameter K need not be integral. -/
theorem product_tail (hp : Primitive a b u)
    (hr : 0 < r) (hs : 0 < s) (hR : 0 < R) (hU : 0 ≤ U)
    (hD : r*s = a*b-u^2) (ha : |a|+|u| ≤ 2*R) (hb : |b|+|u| ≤ 2*R)
    (hdet : R^2 ≤ 2*(a*b-u^2)) (hrR : r ≤ 2*R)
    (hL : IsMinimum a b u r L) {K : ℝ} (hK : 1 ≤ K)
    (hor : (r:ℝ) ≤ R/K ∨ K ≤ L) :
    ((points a b u r U).card : ℝ) * (points a b u s U).card ≤
      288*(U:ℝ)^4/(R:ℝ)^2 + 288*(U:ℝ)^3/R + 72*(U:ℝ)^2/K := by
  have hpos := minimum_pos hL
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have ht := LowerTwinBound.tail_factor (R := R) (r := r)
    (by exact_mod_cast hR) (by exact_mod_cast hrR) hL1 hK hor
  refine (product hp hr hs hR hU hD ha hb hdet hrR hL).trans (add_le_add le_rfl ?_)
  calc
    _ = 36*(U:ℝ)^2*((r:ℝ)/(R*(L:ℝ)^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 36*(U:ℝ)^2 by positivity)
    _ = _ := by ring

end GrossCrossings.Directional.ShortSliceTwin
