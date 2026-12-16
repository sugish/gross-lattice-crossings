import GrossCrossings.Directional.PrimitiveAxisRelated
import GrossCrossings.Directional.RelatedReduction

/-!
# Rigidity at the primitive axis of norm eleven

Center both lifts after reducing the binary block. The only possible
block is (1,3,1). The equality of determinants fixes the residue v-2u
up to sign modulo 11. Centering and orienting it fixes its actual value.
Centering the other lift then determines both v and u uniquely.
The common-axis argument needs only p > 0.
-/

open Matrix
namespace GrossCrossings.Directional
namespace Eleven

variable {p : ℕ} {M N : Mat} {k b W c v u C V U : ℤ}

/-- The oriented, doubly centered model. -/
def Model (p : ℕ) (M : Mat) : Prop :=
  ∃ c v u : ℤ, (polar c 1 1 3 v u).det = 2*(p:ℤ) ∧
    Related (polar c 1 1 3 v u) M ∧
    0 ≤ v-2*u ∧ v-2*u ≤ 5 ∧ -5 ≤ u-6*v ∧ u-6*v ≤ 5

theorem model (hdet : (polar c k W b v u).det = 2*(p:ℤ))
    (hrel : Related (polar c k W b v u) M) (hk : 0 < k) (he : 4*k*b-W^2 = 11) :
    Model p M := by
  obtain ⟨C,K,T,B,V,U,hD,hR,hA,hK,hB,hT,hT',ht,ht',hu⟩ :=
    Related.reduced_axis_polar hdet hrel hk he (by decide)
  have hred : 3*K^2 ≤ 11 := by
    linarith only [hA,pow_le_pow_left₀ hT hT' 2,mul_le_mul_of_nonneg_left hB hK.le]
  have h₁ : K = 1 := by
    by_contra! hn
    nlinarith only [hred,show 2 ≤ K by omega]
  subst K
  have h₂ : T = 1 := by
    by_contra! hn
    rw [show T = 0 by omega] at hA
    norm_num at hA
    omega
  subst T
  have h₃ : B = 3 := by norm_num at hA; omega
  subst B
  norm_num at ht ht' hu
  refine ⟨C,V,U,hD,hR,by omega,by omega,?_,?_⟩ <;>
    by_contra! h <;> nlinarith only [hu,h]

theorem model_of_occurs (hp : 0 < p) (hm : Admissible p M) (ho : WitnessBridge.occurs M 11) :
    Model p M := by
  obtain ⟨_,_,_,_,_,_,hdet,hrel,hk,hd⟩ := Related.primitiveAxis hp hm ho
  exact model hdet hrel hk hd

/-- On the interval from zero to five the square is injective modulo 11. -/
private theorem residue {x y : ℤ} (hx : 0 ≤ x) (hx' : x ≤ 5) (hy : 0 ≤ y) (hy' : y ≤ 5)
    (h : (11:ℤ) ∣ x^2-y^2) : x = y := by
  have hp : Prime (11:ℤ) := by norm_num; decide
  rw [show x^2-y^2 = (x-y)*(x+y) by ring] at h
  rcases hp.dvd_or_dvd h with h|h <;> omega

theorem Model.related (hm : Model p M) (hn : Model p N) : Related M N := by
  obtain ⟨c,v,u,hc,hm,ht,ht',hr,hr'⟩ := hm
  obtain ⟨C,V,U,hC,hn,hT,hT',hR,hR'⟩ := hn
  simp only [polar,det_fin_three,Matrix.cons_val,Matrix.of_apply] at hc hC
  have he : v-2*u = V-2*U := by
    apply residue ht ht' hT hT'
    exact ⟨(4*c-v^2)-(4*C-V^2),by linarith only [hc,hC]⟩
  have ev : v = V := by omega
  have eu : u = U := by omega
  subst V U
  have ec : c = C := by linarith only [hc,hC]
  subst C
  exact hm.symm.trans hn

end Eleven

/-- Two primitive occurrences of eleven already force an integral
isometry. Neither occurrence needs to be known to be shortest. -/
theorem sharp_axis11_common {p : ℕ} (hp : 0 < p) {M N : Mat}
    (hm : Admissible p M) (hn : Admissible p N)
    (ho : WitnessBridge.occurs M 11) (ho' : WitnessBridge.occurs N 11) :
    Related M N :=
  (Eleven.model_of_occurs hp hm ho).related (Eleven.model_of_occurs hp hn ho')

theorem sharp_axis11_related_of_pos {p : ℕ} (hp : 0 < p) {N : Mat} {c k W b v u : ℤ}
    (hn : Admissible p N) (hm : (polar c k W b v u).det = 2*(p:ℤ))
    (hk : 0 < k) (hd : 4*k*b-W^2 = 11) (ho : WitnessBridge.occurs N 11) :
    Related (polar c k W b v u) N :=
  (Eleven.model hm (Related.refl _) hk hd).related (Eleven.model_of_occurs hp hn ho)

/-- Interface for the list of exceptional reduced axes. -/
theorem sharp_axis11_related {p : ℕ} (hp : p.Prime) (_hp11 : 11 < p)
    {N : Mat} {c k W b v u : ℤ}
    (hn : Admissible p N) (hm : (polar c k W b v u).det = 2*(p:ℤ))
    (hk : 0 < k) (_hb : k ≤ b) (_hw : W^2 ≤ k^2)
    (hd : 4*k*b-W^2 = 11) (ho : WitnessBridge.occurs N (4*k*b-W^2)) :
    Related (polar c k W b v u) N := by
  rw [hd] at ho
  exact sharp_axis11_related_of_pos hp.pos hn hm hk hd ho

end GrossCrossings.Directional
