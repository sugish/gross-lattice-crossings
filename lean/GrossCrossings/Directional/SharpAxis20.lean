import GrossCrossings.Directional.PrimitiveAxisRelated
import GrossCrossings.Directional.RelatedReduction

/-!
# The short axis of squared norm twenty

For the reduced block (2,3,2), the determinant fixes v - 2u modulo
ten up to sign. A reflection toggles the parity of u while preserving
that residue. These two data determine the column modulo the binary
block. The other reduced block is excluded modulo four.
-/

open Matrix
namespace GrossCrossings.Directional

namespace SharpAxis20

variable {p c v u C V U : ℤ}

private theorem det_eq (h : (polar c 2 2 3 v u).det = 2*p) :
    2*p = 40*c - (v-2*u)^2 - 5*v^2 := by
  simp only [polar, det_fin_three, Matrix.cons_val, Matrix.of_apply] at h
  linarith only [h]

private theorem odd_v (h : (polar c 2 2 3 v u).det = 2*p) (hp : ¬2 ∣ p) :
    ¬2 ∣ v := by
  rintro ⟨a,ha⟩
  have e := det_eq h
  rw [ha] at e
  exact hp ⟨10*c-6*a^2+2*a*u-u^2, by linarith only [e]⟩

private theorem odd_sq {a : ℤ} (h : ¬2 ∣ a) : a^2%8=1 := by
  have hd : 8 ∣ a^2-1 := by
    rcases (show a%4=1 ∨ a%4=3 by omega) with he | he
    · have hb : ∃ b, a=4*b+1 := ⟨a/4, by omega⟩
      obtain ⟨b,rfl⟩ := hb
      exact ⟨2*b^2+b, by ring⟩
    · have hb : ∃ b, a=4*b-1 := ⟨a/4+1, by omega⟩
      obtain ⟨b,rfl⟩ := hb
      exact ⟨2*b^2-b, by ring⟩
  omega

private theorem sq_four (a : ℤ) : a^2%4=0 ∨ a^2%4=1 := by
  by_cases h : 2 ∣ a
  · obtain ⟨b,rfl⟩ := h
    left
    exact Int.emod_eq_zero_of_dvd ⟨b^2,by ring⟩
  · have := odd_sq h
    omega

/-- The two reduced blocks of determinant twenty are in different genera. -/
theorem exclude_one (hp : ¬2 ∣ p)
    (h : (polar c 2 2 3 v u).det = 2*p)
    (h' : (polar C 1 0 5 V U).det = 2*p) : False := by
  have hv := odd_v h hp
  have hv' := odd_sq hv
  have ht := odd_sq (a:=v-2*u) (by omega)
  have he := det_eq h
  have h₁ : p%4=1 := by omega
  have h₂ : p = 20*C-5*V^2-U^2 := by
    simp only [polar, det_fin_three, Matrix.cons_val, Matrix.of_apply] at h'
    linarith only [h']
  have hV := sq_four V
  have hU := sq_four U
  omega

/-- Translate the third basis vector by a combination of the first two. -/
private theorem translate (h : (polar c 2 2 3 v u).det = (polar C 2 2 3 V U).det)
    (ht : 10 ∣ (v-2*u)-(V-2*U)) (hu : 2 ∣ U-u) :
    Related (polar c 2 2 3 v u) (polar C 2 2 3 V U) := by
  obtain ⟨t,he⟩ := ht
  obtain ⟨a,ha⟩ := hu
  let s := a-3*t
  have hU : U = u+2*s+6*t := by dsimp only [s]; omega
  have hV : V = v+4*s+2*t := by dsimp only [s]; omega
  subst U V
  have hc : C = c+v*s+u*t+2*s^2+2*s*t+3*t^2 := by
    simp only [polar,det_fin_three,Matrix.cons_val,Matrix.of_apply] at h
    linarith only [h]
  rw [hc]
  apply Related.symm
  apply (Related.polar_count (S:=!![1,0,0;0,1,0;s,t,1]) (by simp [det_fin_three]) ?_).2
  ext i j
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
    simp only [polar,Matrix.mul_apply,Fin.sum_univ_three,transpose_apply,
      Matrix.cons_val,Matrix.of_apply] <;> ring

private theorem reflect (c v u : ℤ) :
    (polar c 2 2 3 (-v) (u-v)).det = (polar c 2 2 3 v u).det ∧
    Related (polar c 2 2 3 (-v) (u-v)) (polar c 2 2 3 v u) := by
  apply Related.polar_count (S:=!![-1,0,0;-1,1,0;0,0,1])
  · simp [det_fin_three]
  ext i j
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
    simp only [polar,Matrix.mul_apply,Fin.sum_univ_three,transpose_apply,
      Matrix.cons_val,Matrix.of_apply] <;> ring

private theorem negate (c v u : ℤ) :
    (polar c 2 2 3 (-v) (-u)).det = (polar c 2 2 3 v u).det ∧
    Related (polar c 2 2 3 (-v) (-u)) (polar c 2 2 3 v u) := by
  apply Related.polar_count (S:=!![1,0,0;0,1,0;0,0,-1])
  · simp [det_fin_three]
  ext i j
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
    simp only [polar,Matrix.mul_apply,Fin.sum_univ_three,transpose_apply,
      Matrix.cons_val,Matrix.of_apply] <;> ring

private theorem match_residue (h : (polar c 2 2 3 v u).det = (polar C 2 2 3 V U).det)
    (hv : ¬2 ∣ v) (ht : 10 ∣ (v-2*u)-(V-2*U)) :
    Related (polar c 2 2 3 v u) (polar C 2 2 3 V U) := by
  by_cases hu : 2 ∣ U-u
  · exact translate h ht hu
  obtain ⟨hd,hr⟩ := reflect c v u
  exact hr.symm.trans (translate (hd.trans h) (by omega) (by omega))

theorem same_block (hp : ¬2 ∣ p)
    (h : (polar c 2 2 3 v u).det = 2*p)
    (h' : (polar C 2 2 3 V U).det = 2*p) :
    Related (polar c 2 2 3 v u) (polar C 2 2 3 V U) := by
  have hv := odd_v h hp
  have hV := odd_v h' hp
  have h5 : (5 : ℤ) ∣ ((v-2*u)-(V-2*U))*((v-2*u)+(V-2*U)) := by
    exact ⟨8*(c-C)-v^2+V^2, by linarith only [det_eq h,det_eq h']⟩
  have hp5 : Prime (5:ℤ) := by norm_num; decide
  rcases hp5.dvd_or_dvd h5 with ht | ht
  · exact match_residue (h.trans h'.symm) hv (by omega)
  obtain ⟨hd,hr⟩ := negate c v u
  exact hr.symm.trans (match_residue (hd.trans (h.trans h'.symm)) (by omega) (by omega))

private theorem reduced {K B T : ℤ} (hK : 0<K) (hB : K≤B)
    (hT : T^2≤K^2) (hT0 : 0≤T) (hd : 4*K*B-T^2=20) :
    (K=1 ∧ B=5 ∧ T=0) ∨ (K=2 ∧ B=3 ∧ T=2) := by
  have hred : 3*K^2≤20 := by
    linarith only [hd,hT,mul_le_mul_of_nonneg_left hB hK.le]
  have hK2 : K≤2 := by nlinarith only [hred]
  have hT2 : T≤2 := by nlinarith only [hT,hK,hK2]
  rcases (show K=1 ∨ K=2 by omega) with rfl|rfl <;>
    rcases (show T=0 ∨ T=1 ∨ T=2 by omega) with rfl|rfl|rfl <;>
    norm_num at hd <;> omega

end SharpAxis20

/-- A primitive representation at 20 determines the type of the
reduced left block with projected minimum two. -/
theorem sharp_axis20_related {p : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    {N : Mat} {c k W b v u : ℤ} (hn : Admissible p N)
    (hm : (polar c k W b v u).det = 2*(p:ℤ))
    (hk : 0 < k) (hb : k ≤ b) (hw : W^2 ≤ k^2)
    (hd : 4*k*b-W^2=20) (hk2 : k=2)
    (ho : WitnessBridge.occurs N (4*k*b-W^2)) :
    Related (polar c k W b v u) N := by
  have hp' : ¬ (2:ℤ) ∣ (p:ℤ) := by have := hp.eq_two_or_odd; omega
  obtain ⟨C₀,K₀,T₀,B₀,V₀,U₀,hdet,hrel,hK₀,he₀⟩ := Related.primitiveAxis hp.pos hn ho
  obtain ⟨C,K,T,B,V,U,hdet',hrel',hD,hK,hB,hT₀,hT,_⟩ :=
    Related.reduced_axis_polar hdet hrel hK₀ he₀ (by omega)
  have ht2 : T^2 ≤ K^2 := by nlinarith only [mul_self_le_mul_self hT₀ hT]
  have aux {w x : ℤ} (hw' : w^2 = W^2) (hw0 : 0≤w)
      (hm' : (polar c k w b x u).det = 2*(p:ℤ)) :
      Related (polar c k w b x u) N := by
    rcases SharpAxis20.reduced hk hb (hw'.trans_le hw) hw0
      (show 4*k*b-w^2=20 by rwa [hw']) with ⟨he,_,_⟩ | ⟨rfl,rfl,rfl⟩
    · omega
    rcases SharpAxis20.reduced hK hB ht2 hT₀ (hD.symm.trans hd)
      with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact (SharpAxis20.exclude_one hp' hm' hdet').elim
    exact (SharpAxis20.same_block hp' hm' hdet').trans hrel'
  rcases le_or_gt 0 W with h|h
  · exact aux rfl h hm
  obtain ⟨hdetf,hf⟩ := Related.flip0 c k W b v u
  exact hf.symm.trans (aux (neg_sq W) (by omega) (hdetf.trans hm))

end GrossCrossings.Directional
