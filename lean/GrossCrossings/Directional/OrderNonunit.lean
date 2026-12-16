import GrossCrossings.Directional.GrossBridge
import GrossCrossings.Directional.RelatedReduction

/-!
# Excluding trace determinant one by short-axis reduction

At determinant two the centered axis would have 3k² ≤ d and
3d² ≤ 16k, impossible for a positive integer k.
-/

namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderPresentation OrderSubring Matrix

private theorem impossible_axis {d g k t : ℤ} (hk : 0 < k)
    (hd : 3*k^2 ≤ d) (hg : d ≤ g) (ht : 0 ≤ t) (ht' : 2*t ≤ d)
    (he : d*g = 4*k+t^2) : False := by
  have h₁ : 3*k ≤ d := by nlinarith
  have h₂ : 4*t^2 ≤ d^2 := by nlinarith
  have h₃ : 3*d^2 ≤ 16*k := by
    linarith only [he,h₂,mul_le_mul_of_nonneg_left hg (by omega : 0 ≤ d)]
  have h₄ : 3 ≤ d := by omega
  nlinarith

theorem no_admissible_one {M : Mat} (hm : Admissible 1 M) : False := by
  obtain ⟨c,k,W,b,v,u,hdet,_,hk,hkb,hw,hw',ht,ht',_,hg⟩ :=
    related_centered (by decide) hm
  refine impossible_axis hk ?_ hg ht ht' ?_
  · nlinarith
  · simp only [polar,det_fin_three,Matrix.of_apply,Matrix.cons_val,Nat.cast_one] at hdet
    linear_combination 2*k*hdet

theorem no_order_basis_one (O : IntegralOrderBasis 1) : False := by
  obtain ⟨_,hm,_⟩ := polar_exists (by decide) O
  exact no_admissible_one hm

theorem no_discriminant_one {S : Subring H} (h : TraceBasis 1 S) : False :=
  no_order_basis_one h.toOrderBasis

end GrossCrossings.Directional.GrossBridge
