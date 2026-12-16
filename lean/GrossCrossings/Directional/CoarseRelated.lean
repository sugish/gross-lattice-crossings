import GrossCrossings.Directional.CoarseHalf
import GrossCrossings.Directional.Related
import GrossCrossings.Directional.SmallAxisRelatedBridge

/-!
# One-sided comparison up to half the prime

The two marked bases cannot be congruent when the original forms are
unrelated. Thus the one-sided inequalities below H already force 2H ≤ p.
No strict inequality at H or at any later shell is needed.
-/

open Matrix
namespace GrossCrossings.Directional
open WitnessBridge

/-- The reduced short-axis comparison, retaining the integral isometry. -/
def SmallAxisRelated (p : ℕ) : Prop :=
  ∀ (N : Mat) (c k W b v u : ℤ), Admissible p N →
    (polar c k W b v u).det = 2*(p:ℤ) → 0 < k → k ≤ b → W^2 ≤ k^2 →
    (let d := 4*k*b-W^2
     d = 3 ∨ d = 4 ∨ d = 7 ∨ d = 8 ∨ (d = 15 ∧ k = 2)) →
    occurs N (4*k*b-W^2) → Related (polar c k W b v u) N

theorem SmallAxisRelated.of_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    SmallAxisRelated p := by
  intro N c k W b v u hn hm hk hb hw he ho
  exact small_axis_related hp hp3 hn hm hk hb hw he ho

namespace Centered

variable {p : ℕ} {N : Mat} {s c k W b v u d g t : ℤ}

/-- Reverse the axes and choose the sign of the middle basis vector. -/
private theorem reverse_related (hs : s = 1 ∨ s = -1) :
    (polar k c (s*u) b v (s*W)).det = (polar c k W b v u).det ∧
    Related (polar k c (s*u) b v (s*W)) (polar c k W b v u) := by
  rcases hs with rfl|rfl
  · simpa using Related.swap02 c k W b v u
  · simp only [neg_one_mul]
    obtain ⟨h₁,e₁⟩ := Related.swap02 c k W b v u
    obtain ⟨h₂,e₂⟩ := Related.swap01 k c u b v W
    obtain ⟨h₃,e₃⟩ := Related.flip0 k b u c W v
    obtain ⟨h₄,e₄⟩ := Related.swap01 k b (-u) c (-W) v
    exact ⟨h₄.trans (h₃.trans (h₂.trans h₁)),e₄.trans (e₃.trans (e₂.trans e₁))⟩

/-- A congruence of marked bases would compose with the change of basis
on each side to give an integral isometry of the original forms. -/
theorem extension_input_of_unrelated (hp : 0 < p) (hs : SaturatedExtension p)
    (hn : Admissible p N) (hm : (polar c k W b v u).det = 2*(p:ℤ))
    (hd : d = 4*k*b-W^2) (hg : g = 4*k*c-v^2) (ht : t = W*v-2*k*u)
    (harea : 0 < d*g-t^2) (he : ¬ Related (polar c k W b v u) N) :
    ExtensionInput p N d g t := by
  intro V Y a hv hy ha e hfree
  have hd' : norm N V = d := hv.2
  have hg' : norm N Y = g := hy.2
  have hpos : 0 < norm N V * norm N Y - a^2 := by
    rw [hd',hg']
    rcases e with rfl|rfl <;> linarith only [harea]
  obtain ⟨i,A,B,C,x,y,R,hdet,hmark,hiso⟩ := hs N hn V Y a hv.1 hy.1 ha hpos hfree
  rw [hd',hg'] at hmark
  obtain ⟨s,hsign,ea⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ a = s*t := by
    rcases e with rfl|rfl
    · exact ⟨1,Or.inl rfl,by ring⟩
    · exact ⟨-1,Or.inr rfl,by ring⟩
  obtain ⟨hrev,hleft⟩ := reverse_related (c:=c) (k:=k) (W:=W) (b:=b) (v:=v) (u:=u) hsign
  refine ⟨k,i,c,s*u,b,v,s*W,A,B,C,x,y,hrev.trans hm,hdet,?_,hmark,?_⟩
  · rw [ea,hd,hg,ht]
    rcases hsign with rfl|rfl <;> simp only [entries,Prod.mk.injEq] <;>
      refine ⟨?_,?_,?_⟩ <;> ring
  · rintro ⟨Q,hq,heq⟩
    have hright : Related N (polar i A B C x y) :=
      ⟨R,Int.isUnit_iff.mpr (adjugate_isometry_det hp hn.1 hdet hiso),hiso⟩
    have hmid : Related (polar k c (s*u) b v (s*W)) (polar i A B C x y) :=
      ⟨Q,by rw [hq]; exact isUnit_one,heq⟩
    exact he (hleft.symm.trans (hmid.trans hright.symm))

end Centered

namespace CoarseHalf

variable {d k b W g l t c u v : ℤ}

set_option maxHeartbeats 1000000 in
theorem related {P H : ℕ} {N : Mat} (hp : P.Prime) (hbig : 138240 ≤ P)
    (hs : SaturatedExtension P) (hr : ShortBasisRigidity P) (hu : SmallAxisRelated P)
    (hn : Admissible P N) (hm : (polar c k W b v u).det = 2*(P:ℤ))
    (hk : 0<k) (hb : k≤b) (hw : W^2≤k^2)
    (hd : d=4*k*b-W^2) (hg : g=4*k*c-v^2) (hl : l=4*b*c-u^2)
    (ht : t=W*v-2*k*u) (ht₀ : 0≤t) (ht' : 2*t≤d) (ha : 4*(W*u-2*b*v)^2≤d^2)
    (hmin : d≤g)
    (before : Before (polar c k W b v u) N H)
    (he : ¬ Related (polar c k W b v u) N) : 2*H ≤ P := by
  by_contra! hlate
  have hpos : (0:ℤ)<P := by exact_mod_cast hp.pos
  have hodd : ¬ (2:ℤ) ∣ (P:ℤ) := by
    have := hp.eq_two_or_odd
    omega
  have hd₀ : 0<d := by
    nlinarith only [hd,hw,mul_le_mul_of_nonneg_left hb hk.le,sq_pos_of_pos hk]
  have hc : d*c=(P:ℤ)+k*u^2-W*u*v+b*v^2 := by
    have h := hm
    simp only [polar,det_fin_three,Matrix.cons_val,Matrix.of_apply] at h
    rw [hd]
    linarith only [h]
  have hg' : d*g=4*(P:ℤ)*k+t^2 := by
    rw [hg,ht]
    linarith only [congrArg (fun z:ℤ => 4*k*z) hc,congrArg (fun z:ℤ => v^2*z) hd]
  have hl' : d*l=4*(P:ℤ)*b+(W*u-2*b*v)^2 := by
    rw [hl]
    linarith only [congrArg (fun z:ℤ => 4*b*z) hc,congrArg (fun z:ℤ => u^2*z) hd]
  obtain ⟨hd24,hg2,hl2⟩ := short_bounds (by exact_mod_cast hbig)
    hk hb hw hd hg' hl' ht₀ ht' ha hmin
  let M := polar c k W b v u
  have hx : M.adjugate 2 2 = d := by
    simp only [M,polar,Matrix.adjugate_fin_three,Matrix.cons_val,Matrix.of_apply]
    linarith only [hd]
  have hy : M.adjugate 1 1 = g := by
    simp only [M,polar,Matrix.adjugate_fin_three,Matrix.cons_val,Matrix.of_apply]
    linarith only [hg]
  have hz : M.adjugate 0 0 = l := by
    simp only [M,polar,Matrix.adjugate_fin_three,Matrix.cons_val,Matrix.of_apply]
    linarith only [hl]
  have hM : Admissible P M :=
    ⟨hm,⟨c,k,W,b,v,u,rfl⟩, Or.inl ⟨by change 0<2*k; omega, by omega⟩⟩
  have noiso : ¬∃ R : Mat, N.adjugate = Rᵀ * M.adjugate * R := by
    rintro ⟨R,hR⟩
    exact he ⟨R,Int.isUnit_iff.mpr (adjugate_isometry_det hp.pos hm hn.1 hR),hR⟩
  have transfer (n : ℤ) (hn₀ : 0 < n) (hn₁ : n < (H : ℤ))
      (w : Point) (hw₁ : sixPrimitive w) (hw₂ : norm M w = n) : occurs N n := by
    by_contra h
    have := before.by_missing (fun a _ => shell_finite hp.pos hM a) hn₀ hw₁ hw₂ h
    omega
  have ax : norm M (0,0,1) = d := by simpa [WitnessBridge.norm,Glue.value] using hx
  have rd := transfer d hd₀ (by omega) (0,0,1) (by simp [sixPrimitive]) ax
  rcases small_cases hodd hk hb hw hd hc with h9 | hsmall
  · have hsum := hg2 h9
    have rg := transfer g (by omega) (by omega) (0,1,0) (by simp [sixPrimitive])
      (by simpa [WitnessBridge.norm,Glue.value] using hy)
    have hExt := Centered.extension_input_of_unrelated hp.pos hs hn hm hd hg ht
      (by linarith only [hg',mul_pos hpos hk]) he
    rcases matched (Nat.prime_iff_prime_int.mp hp) hpos hodd
      (right_of_admissible hp.pos hn) hExt hk ht₀ ht' hg' (by omega) rd rg with
      ⟨_,hmiss⟩ | h6
    · exact hmiss (transfer _ (by omega) (by omega) (0,1,-1) (by simp [sixPrimitive]) (by
        simp only [M,polar,WitnessBridge.norm,Glue.value,Matrix.adjugate_fin_three,
          Matrix.cons_val, Matrix.of_apply]
        linarith only [hd,hg,ht]))
    · obtain ⟨hposl,hsmalll⟩ := hl2 h6
      have rl := transfer l hposl (by omega) (1,0,0) (by simp [sixPrimitive])
        (by simpa [WitnessBridge.norm,Glue.value] using hz)
      apply noiso
      apply hr M N hM hn
      intro i
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
      · rw [hz]
        exact ⟨by omega,rl.ordinary⟩
      · rw [hy]
        exact ⟨by omega,rg.ordinary⟩
      · rw [hx]
        exact ⟨by omega,rd.ordinary⟩
  · rw [hd] at hsmall rd
    exact he (hu N c k W b v u hn hm hk hb hw hsmall rd)

end CoarseHalf
end GrossCrossings.Directional
