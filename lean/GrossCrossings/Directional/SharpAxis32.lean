import GrossCrossings.Directional.PrimitiveAxisRelated
import GrossCrossings.Directional.RelatedReduction

/-!
# The candidate at squared norm 32

For the block (3,3,2) interchange the axes to make v even and
center both cross terms. Orient the last vector so L = u - 3v
is nonnegative. The determinant fixes L among 1,3,5,7 and then
fixes v - 3u as well. Thus the whole form is unique up to isometry.
-/

open Matrix
namespace GrossCrossings.Directional
namespace Axis32

variable {p k b W c v u C V U : ℤ}

private theorem det_eq (hm : (polar c 3 2 3 v u).det = 2*p) :
    p = 32*c - 3*(u-v)^2 - 4*u*v := by
  simp only [polar, det_fin_three, Matrix.cons_val, Matrix.of_apply] at hm
  linarith only [hm]

private theorem opposite (hp : ¬ 2 ∣ p) (hm : (polar c 3 2 3 v u).det = 2*p) :
    ¬ 2 ∣ u-v := by
  rintro ⟨a,ha⟩
  have h := det_eq hm
  rw [ha] at h
  exact hp ⟨16*c-6*a^2-2*u*v,by linarith only [h]⟩

private theorem negate (c v u : ℤ) :
    (polar c 3 2 3 (-v) (-u)).det = (polar c 3 2 3 v u).det ∧
    Related (polar c 3 2 3 (-v) (-u)) (polar c 3 2 3 v u) := by
  obtain ⟨h₁,e₁⟩ := Related.flip0 c 3 2 3 v u
  obtain ⟨h₂,e₂⟩ := Related.swap01 c 3 (-2) 3 (-v) u
  obtain ⟨h₃,e₃⟩ := Related.flip0 c 3 (-2) 3 u (-v)
  obtain ⟨h₄,e₄⟩ := Related.swap01 c 3 2 3 (-u) (-v)
  rw [neg_neg] at h₃ e₃
  exact ⟨h₄.trans (h₃.trans (h₂.trans h₁)),e₄.trans (e₃.trans (e₂.trans e₁))⟩

private def Normal (p c v u : ℤ) : Prop :=
  (polar c 3 2 3 v u).det = 2*p ∧ 2 ∣ v ∧
  0 ≤ u-3*v ∧ u-3*v ≤ 8 ∧ -8 ≤ v-3*u ∧ v-3*u ≤ 8

private theorem normalize (hp : ¬ 2 ∣ p) (hm : (polar c 3 2 3 v u).det = 2*p) :
    ∃ C V U, Normal p C V U ∧ Related (polar C 3 2 3 V U) (polar c 3 2 3 v u) := by
  obtain ⟨a,x,y,hdet,hr,h₁,h₂,h₃⟩ := center_two_lifts_related c 3 2 3 v u (by decide)
  have ha := hdet.trans hm
  have hxy := opposite hp ha
  have h₄ : -8 ≤ y-3*x ∧ y-3*x ≤ 8 := by constructor <;> nlinarith only [h₃]
  by_cases h : 2 ∣ x
  · rcases le_or_gt 0 (y-3*x) with e|e
    · exact ⟨a,x,y,⟨ha,h,e,h₄.2,by omega,by omega⟩,hr⟩
    · obtain ⟨hn,he⟩ := negate a x y
      exact ⟨a,-x,-y,⟨hn.trans ha,by omega,by omega,by omega,by omega,by omega⟩,he.trans hr⟩
  · obtain ⟨hs,he⟩ := Related.swap01 a 3 2 3 x y
    exact ⟨a,y,x,⟨hs.trans ha,by omega,by omega,by omega,h₄.1,h₄.2⟩,he.trans hr⟩

private theorem invariant (hp : ¬ 2 ∣ p) (h : Normal p c v u) :
    32 ∣ p+3*(u-3*v)^2 ∧ (u-3*v = 1 ∨ u-3*v = 3 ∨ u-3*v = 5 ∨ u-3*v = 7) := by
  obtain ⟨hm,hv,hl,hr,_⟩ := h
  have ho := opposite hp hm
  constructor
  · obtain ⟨x,rfl⟩ := hv
    exact ⟨c-u*x+3*x^2,by linarith only [det_eq hm]⟩
  · omega

private theorem residue (hp : ¬ 2 ∣ p) (h : Normal p c v u) : p % 8 = 5 := by
  obtain ⟨ha,hb⟩ := invariant hp h
  rcases hb with h|h|h|h <;> rw [h] at ha <;> norm_num at ha <;> omega

private theorem unique (hp : ¬ 2 ∣ p) (h : Normal p c v u) (h' : Normal p C V U) :
    c = C ∧ v = V ∧ u = U := by
  have hl : u-3*v = U-3*V := by
    obtain ⟨ha,hb⟩ := invariant hp h
    obtain ⟨ha',hb'⟩ := invariant hp h'
    rcases hb with h₁|h₁|h₁|h₁ <;> rcases hb' with h₂|h₂|h₂|h₂ <;>
      rw [h₁] at ha <;> rw [h₂] at ha' <;> norm_num at ha ha' <;> omega
  obtain ⟨hm,hv,_,_,ha,hb⟩ := h
  obtain ⟨hn,hV,_,_,hA,hB⟩ := h'
  have ho := opposite hp hm
  obtain ⟨rfl,rfl⟩ : v = V ∧ u = U := by omega
  exact ⟨by linarith only [det_eq hm,det_eq hn],rfl,rfl⟩

private theorem block (hp : ¬ 2 ∣ p)
    (hk : 0 < k) (hb : k ≤ b) (hw : 0 ≤ W) (hw' : W ≤ k)
    (hd : 32 = 4*k*b-W^2) (hm : (polar c k W b v u).det = 2*p) (hr : p%8 = 5) :
    k = 3 ∧ b = 3 ∧ W = 2 := by
  have h3 : k ≤ 3 := by
    have hs : 3*k^2 ≤ 32 := by
      linarith only [hd,mul_le_mul_of_nonneg_left hb hk.le,pow_le_pow_left₀ hw hw' 2]
    nlinarith only [hs]
  rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl
  · obtain ⟨rfl,rfl⟩ : W = 0 ∧ b = 8 := by
      rcases (show W=0 ∨ W=1 by omega) with rfl|rfl <;> norm_num at hd <;> omega
    have he : p = 32*c-u^2-8*v^2 := by
      simp only [polar,det_fin_three,Matrix.cons_val,Matrix.of_apply] at hm
      linarith only [hm]
    have hs : u^2%4 = 0 ∨ u^2%4 = 1 := by
      rw [pow_two, Int.mul_emod]
      rcases (show u%4=0 ∨ u%4=1 ∨ u%4=2 ∨ u%4=3 by omega) with h|h|h|h <;>
        rw [h] <;> decide
    omega
  · obtain ⟨rfl,rfl⟩ : W = 0 ∧ b = 4 := by
      rcases (show W=0 ∨ W=1 ∨ W=2 by omega) with rfl|rfl|rfl <;> norm_num at hd <;> omega
    simp only [polar,det_fin_three,Matrix.cons_val,Matrix.of_apply] at hm
    exact (hp ⟨16*c-u^2-2*v^2,by linarith only [hm]⟩).elim
  · rcases (show W=0 ∨ W=1 ∨ W=2 ∨ W=3 by omega) with rfl|rfl|rfl|rfl <;>
      norm_num at hd ⊢ <;> omega

theorem compare (hp : ¬ 2 ∣ p)
    (hM : (polar c 3 2 3 v u).det = 2*p)
    (hk : 0 < k) (hb : k ≤ b) (hw : 0 ≤ W) (hw' : W ≤ k)
    (hd : 32 = 4*k*b-W^2) (hN : (polar C k W b V U).det = 2*p) :
    Related (polar c 3 2 3 v u) (polar C k W b V U) := by
  obtain ⟨a,x,y,ha,hr⟩ := normalize hp hM
  obtain ⟨rfl,rfl,rfl⟩ := block hp hk hb hw hw' hd hN (residue hp ha)
  obtain ⟨A,X,Y,hA,hR⟩ := normalize hp hN
  obtain ⟨rfl,rfl,rfl⟩ := unique hp ha hA
  exact hr.symm.trans hR

end Axis32

/-- An axis of norm 32 with projected minimum three cannot be shared
by a different type. A primitive occurrence suffices on the right. -/
theorem sharp_axis32_related {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {N : Mat} {c k W b v u : ℤ} (hn : Admissible p N)
    (hm : (polar c k W b v u).det = 2*(p:ℤ))
    (hk : 0 < k) (hb : k ≤ b) (hw : W^2 ≤ k^2)
    (hd : 4*k*b-W^2 = 32) (hk3 : k = 3)
    (ho : WitnessBridge.occurs N (4*k*b-W^2)) : Related (polar c k W b v u) N := by
  have hodd : ¬ 2 ∣ (p:ℤ) := by have := hp.eq_two_or_odd; omega
  rw [hd] at ho
  obtain ⟨C₀,K₀,T₀,B₀,V₀,U₀,hdet,hrel,hK₀,he₀⟩ := Related.primitiveAxis hp.pos hn ho
  obtain ⟨C,K,T,B,V,U,hdet',hrel',hD,hK,hB,hT₀,hT,_⟩ :=
    Related.reduced_axis_polar hdet hrel hK₀ he₀ (by decide)
  subst k
  have hb' : b = 3 := by nlinarith only [hd,hw,hb]
  subst b
  have hw' : W = 2 ∨ W = -2 := by
    have : W^2 = 2^2 := by linarith only [hd]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp this
  apply Related.trans _ hrel'
  rcases hw' with rfl|rfl
  · exact Axis32.compare hodd hm hK hB hT₀ hT hD hdet'
  · obtain ⟨ht,hr⟩ := Related.flip0 c 3 (-2) 3 v u
    rw [neg_neg] at ht hr
    exact hr.symm.trans (Axis32.compare hodd (ht.trans hm) hK hB hT₀ hT hD hdet')

end GrossCrossings.Directional
