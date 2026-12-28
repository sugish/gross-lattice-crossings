import GrossCrossings.Directional.FullDFTTail
import GrossCrossings.Directional.FullDFTMoment
import Mathlib.Data.Int.Interval

/-!
# A fourth moment with a specified dual box

Only the primitive block, the two finite-difference bounds and one short
integer energy are needed. No coprimality of a diagonal entry is assumed.
-/

noncomputable section

namespace GrossCrossings.Directional.FullDFT

open Finset ReturnArithmetic

def box (V : ℝ) : Finset Vec :=
  Icc (-⌊V⌋) ⌊V⌋ ×ˢ Icc (-⌊V⌋) ⌊V⌋

theorem mem_box (V : ℝ) (v : Vec) :
    v ∈ box V ↔ height v ≤ V := by
  rw [box,mem_product,mem_Icc,mem_Icc,← abs_le,← abs_le,height,max_le_iff,
    Int.le_floor, Int.le_floor, Int.cast_abs, Int.cast_abs]

variable {D : ℕ} {a b u : ℤ} {R V : ℝ}

theorem form_nonneg (ha : 0 < a) (hm : minor a b u = D) (x y : ℤ) :
    0 ≤ form a b u x y := by
  have he : a * form a b u x y = (a*y-u*x)^2 + (D:ℤ)*x^2 := by
    unfold form
    unfold minor at hm
    linear_combination x^2 * hm
  apply nonneg_of_mul_nonneg_right _ ha
  rw [he]
  positivity

private theorem term_le {x y z : ℝ} (hx : |x| ≤ V) (hy : |y| ≤ V) (hz : |z| ≤ R) :
    |z*x*y| ≤ R*V^2 := by
  have hv := (abs_nonneg _).trans hx
  have hr := (abs_nonneg _).trans hz
  rw [abs_mul,abs_mul,pow_two,← mul_assoc]
  exact mul_le_mul (mul_le_mul hz hx (abs_nonneg _) hr) hy (abs_nonneg _) (by positivity)

theorem small_form (ha : 0 < a) (hm : minor a b u = D) (hR : SmallBlock a b u R)
    (hV : 8*R*V^2 < D) (v : Vec) (hv : v ∈ box V) :
    0 ≤ form a b u v.1 v.2 ∧ 2 * form a b u v.1 v.2 < (D:ℤ) := by
  refine ⟨form_nonneg ha hm _ _, ?_⟩
  obtain ⟨hx,hy⟩ := max_le_iff.mp ((mem_box V v).mp hv)
  have hb := (le_abs_self _).trans (term_le hx hx hR.2.1)
  have ha' := (le_abs_self _).trans (term_le hy hy hR.1)
  have hu := (neg_le_abs _).trans (term_le hx hy hR.2.2)
  have hs : (2:ℝ) * (form a b u v.1 v.2 : ℝ) < D := by
    unfold form
    push_cast
    linarith only [ha',hb,hu,hV]
  exact_mod_cast hs

variable [NeZero D]

/-- The fourfold orthogonality bound for the original coefficient,
with a completely explicit finite-difference remainder. -/
theorem box_fourth (S : Finset Vec) (w : Vec → ℂ)
    (ho : Odd D) (hm : minor a b u = D) (hp : BlockUnit.Primitive a b u)
    (ha : 0 < a) (hR : SmallBlock a b u R) (hR' : 0 < R)
    (hV : 0 < V) (hs : 8*R*V^2 < D)
    {B L : ℝ} {N : ℕ} (hw : ∑ v ∈ S, ‖w v‖ ≤ B)
    (hx : DifferenceBound S w N L (2,0)) (hy : DifferenceBound S w N L (0,2)) :
    (∑ j : (ZMod D)ˣ, ‖coefficient S (quadratic D a b u) w (twoUnit ho) j‖^4) ≤
      8 * ((B / D)^4 * (energy a b u (box V) : ℝ) +
        (L * (R / (2*V))^N)^4) / D := by
  obtain ⟨i,l,he⟩ := BlockUnit.exists_unit hp ho
  let T := univ.filter (fun r : ZMod D => lift a b u i l r ∈ box V)
  refine coefficient_fourth S w ho hm he T _ ?_ ?_
    (fun _ hr => (mem_filter.mp hr).2) (small_form ha hm hR hs)
  · intro r _
    rw [div_eq_inv_mul]
    exact (packet_norm_le _ _ _ _).trans (mul_le_mul_of_nonneg_left hw (by positivity))
  · apply tail_bound hm hR hR' hV hx hy
    intro r hr
    exact le_of_not_ge fun h => (mem_sdiff.mp hr).2
      (mem_filter.mpr ⟨mem_univ _, (mem_box V _).mpr h⟩)

end GrossCrossings.Directional.FullDFT
