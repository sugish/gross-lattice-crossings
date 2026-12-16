import GrossCrossings.Directional.UpperEight
import GrossCrossings.Directional.CoarseRelated
import GrossCrossings.Directional.SharpAxis11
import GrossCrossings.Directional.SharpAxis20
import GrossCrossings.Directional.SharpAxis32

/-!
# Upper bound for a centered maximum

An excess beyond the sharp bound would force a small common axis.
Every exceptional block then gives an integral isometry, contrary to
the strict excess of primitive counts. This direction uses no lower
estimate for the maximum.
-/

open Matrix
namespace GrossCrossings.Directional
open WitnessBridge

theorem CenteredMaximum.sharp_ceiling {p H : ℕ} (h : CenteredMaximum p H)
    (hp : p.Prime) (hbig : 138240 ≤ p) (hs : SaturatedExtension p)
    (hr : ShortBasisRigidity p) (hh : 2*H ≤ p) (hlate : 8*p ≤ 23*H) :
    ∃ t : ℤ, 1 ≤ t ∧ t ≤ 11 ∧ 23 ∣ 8*(p:ℤ)+t^2 ∧ 23*(H:ℤ) ≤ 8*(p:ℤ)+t^2 := by
  obtain ⟨N,c,k,W,b,v,u,hn,hm,hk,hb,hw,ht₀,ht',ha,hmin,before,he⟩ := h
  let M := polar c k W b v u
  let d := 4*k*b-W^2
  have hd : 0 < d := by
    dsimp only [d]
    nlinarith only [hw,mul_le_mul_of_nonneg_left hb hk.le,sq_pos_of_pos hk]
  have hx : M.adjugate 2 2 = d := by
    simp only [M,d,polar,Matrix.adjugate_fin_three,Matrix.cons_val,Matrix.of_apply]
    ring
  have hM : Admissible p M :=
    ⟨hm,⟨c,k,W,b,v,u,rfl⟩,Or.inl ⟨by change 0 < 2*k; omega,by omega⟩⟩
  have a := Centered.entrance hp (by omega) hs hr hn hm hk hb hw
    (d:=d) rfl rfl rfl rfl ht₀ ht' ha hmin (by exact_mod_cast hh) before he
  have hbig' : 138240 ≤ (p : ℤ) := by exact_mod_cast hbig
  have h24 := (CoarseHalf.short_bounds hbig' a.pos a.red a.cross a.det a.first a.second
    a.t_nonneg a.t_le a.u_le a.minimum).1
  have hc : d*c = (p:ℤ)+k*u^2-W*v*u+b*v^2 := by
    have hdet := hm
    simp only [polar,det_fin_three,Matrix.cons_val,Matrix.of_apply] at hdet
    dsimp only [d]
    linarith only [hdet]
  have hprim := block_primitive_of_prime hp a.det hd (by omega) hc
  rcases eight_block_or_short a hbig' hd hprim (by exact_mod_cast hlate) with
    ⟨hd23,hk₂,hg⟩ | hshort
  · have ht := a.t_le
    have ht₀' := a.t_nonneg
    have eq := a.first
    let t := W*v-2*k*u
    have eq' : 8*(p:ℤ)+t^2 = 23*(4*k*c-v^2) := by
      rw [hd23] at eq
      have hp₂ := congrArg (fun y : ℤ => 4*(p:ℤ)*y) hk₂
      dsimp only [t]
      linarith only [eq,hp₂]
    have hdiv : 23 ∣ 8*(p:ℤ)+t^2 := ⟨_,eq'⟩
    refine ⟨t,?_,by dsimp only [t]; omega,hdiv,by omega⟩
    have ht0 : 0 ≤ t := ht₀'
    by_contra! ht1
    have heq : t = 0 := by omega
    rw [heq] at hdiv
    norm_num at hdiv
    have hdv : 23 ∣ p := by omega
    have := hp.eq_one_or_self_of_dvd 23 hdv
    omega
  exfalso
  have ho : occurs N d := by
    by_contra ho'
    have hnorm : norm M (0,0,1) = d := by simpa [WitnessBridge.norm,Glue.value] using hx
    have := before.by_missing (fun n _ => shell_finite hp.pos hM n) hd
      (show sixPrimitive (0,0,1) by simp [sixPrimitive]) hnorm ho'
    omega
  have hrel : Related M N := by
    by_cases h₀ : d = 3 ∨ d = 4 ∨ d = 7 ∨ d = 8 ∨ (d = 15 ∧ k = 2)
    · exact small_axis_related hp (by omega) hn hm hk hb hw h₀ ho
    rcases (show d = 11 ∨ (d = 20 ∧ k = 2) ∨ (d = 32 ∧ k = 3) by tauto) with
      h₁ | ⟨h₂,hk₂⟩ | ⟨h₃,hk₃⟩
    · exact sharp_axis11_related hp (by omega) hn hm hk hb hw h₁ ho
    · exact sharp_axis20_related hp (by omega) hn hm hk hb hw h₂ hk₂ ho
    · exact sharp_axis32_related hp (by omega) hn hm hk hb hw h₃ hk₃ ho
  exact (ne_of_lt he) (congrFun hrel.count.symm _)

theorem CenteredMaximum.sharp_upper {p H : ℕ} (h : CenteredMaximum p H)
    (hp : p.Prime) (hbig : 138240 ≤ p) (hs : SaturatedExtension p)
    (hr : ShortBasisRigidity p) (hh : 2*H ≤ p) : 23*H ≤ 8*p+121 := by
  by_cases hlate : 8*p ≤ 23*H
  · obtain ⟨t,ht,ht',_,hmax⟩ := h.sharp_ceiling hp hbig hs hr hh hlate
    have hsquare : t^2 ≤ 121 := by nlinarith only [ht,ht']
    omega
  omega

end GrossCrossings.Directional
