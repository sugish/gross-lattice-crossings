import GrossCrossings.Directional.AxisWitnessBridge
import GrossCrossings.Directional.AxisObstruction
import GrossCrossings.Directional.OffPlane
import GrossCrossings.Directional.IsometricCounts
import GrossCrossings.Directional.PlanePigeonhole

/-!
# From a centered extremal pair to the shape theorem

The data below specify an actual strict excess with no earlier one.
A single basis-extension input works both for the small-index obstruction
and for the cancellation of a common plane at indices six and seven.
Neither a bound on a projected norm nor a local symbol is assumed.
-/

open Matrix Filter Topology

namespace GrossCrossings.Directional

open WitnessBridge

/-- In any admissible model, extending a pair which is primitive modulo
its first vector yields a marked polar matrix in the new basis. -/
def SaturatedExtension (p : ℕ) : Prop :=
  ∀ N : Mat, Admissible p N → ∀ v w a,
    sixPrimitive v → sixPrimitive w → restriction N v w a →
    0 < norm N v * norm N w - a^2 → ¬ defect v w →
    ∃ (i A B C x y : ℤ) (R : Mat),
      (polar i A B C x y).det = 2*(p:ℤ) ∧
      markedGram (polar i A B C x y) = (norm N w,norm N v,a) ∧
      (polar i A B C x y).adjugate = Rᵀ * N.adjugate * R

/-- One-sided rigidity, in terms of ordinary representations of basis
norms. The representatives in N do not have to be a basis a priori. -/
def ShortBasisRigidity (p : ℕ) : Prop :=
  ∀ M N : Mat, Admissible p M → Admissible p N →
    (∀ i : Fin 3, M.adjugate i i < (p:ℤ) ∧ represents N (M.adjugate i i)) →
    ∃ R : Mat, N.adjugate = Rᵀ * M.adjugate * R

namespace Centered

private def shuffle (s : ℤ) : Mat := !![0,0,1;0,s,0;1,0,0]

private def rev (i A B C x y s : ℤ) := polar A i (s*y) C x (s*B)

variable {p H : ℕ} {M N : Mat} {i A B C x y s k b W c u v d g l t : ℤ}

private theorem rev_det (hs : s = 1 ∨ s = -1) :
    (rev i A B C x y s).det = (polar i A B C x y).det := by
  rcases hs with rfl | rfl <;>
    simp only [rev,polar,det_fin_three,Matrix.cons_val,Matrix.of_apply] <;> ring

private theorem rev_mark (hs : s = 1 ∨ s = -1) :
    markedGram (rev i A B C x y s) =
      (4*A*i-x^2,4*A*C-B^2,s*(B*x-2*A*y)) := by
  rcases hs with rfl | rfl <;> simp only [rev,entries,Prod.mk.injEq] <;>
    refine ⟨?_,?_,?_⟩ <;> ring

set_option maxHeartbeats 1200000 in
private theorem rev_count (i A B C x y : ℤ) (hs : s = 1 ∨ s = -1) :
    count (polar i A B C x y) = count (rev i A B C x y s) := by
  apply count_eq_of_isometry (Q := shuffle s)
  · have hd : (shuffle s).det = -s := by
      simp [shuffle,det_fin_three]
    rw [hd,Int.isUnit_iff]
    omega
  · ext j r
    rcases hs with rfl | rfl <;>
      rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
      rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl <;>
      simp only [rev,polar,shuffle,Matrix.mul_apply,Fin.sum_univ_three,transpose_apply,
        adjugate_fin_three,Matrix.cons_val,Matrix.of_apply] <;> ring

private theorem same_counts {R : Mat} (hp : 0 < p) (hM : M.det = 2*(p:ℤ))
    (hN : N.det = 2*(p:ℤ)) (h : N.adjugate = Rᵀ * M.adjugate * R) : count M = count N :=
  count_eq_of_isometry (Int.isUnit_iff.mpr (adjugate_isometry_det hp hM hN h)) h

private theorem sign {a t : ℤ} (h : a = t ∨ a = -t) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ a = s*t ∧ t = s*a := by
  rcases h with rfl | rfl
  · exact ⟨1,Or.inl rfl,by ring,by ring⟩
  · exact ⟨-1,Or.inr rfl,by ring,by ring⟩

/-- A strict difference excludes congruence of the two marked models,
even when the right representatives are chosen independently of H. -/
theorem extension_input (hp : 0 < p) (hs : SaturatedExtension p)
    (hn : Admissible p N) (hm : (polar c k W b v u).det = 2*(p:ℤ))
    (hd : d = 4*k*b-W^2) (hg : g = 4*k*c-v^2) (ht : t = W*v-2*k*u)
    (harea : 0 < d*g-t^2)
    (he : count N H < count (polar c k W b v u) H) :
    ExtensionInput p N d g t := by
  intro V Y a hv hy ha e hfree
  have hd' : norm N V = d := hv.2
  have hg' : norm N Y = g := hy.2
  have hpos : 0 < norm N V * norm N Y - a^2 := by
    rw [hd',hg']
    rcases e with rfl|rfl <;> linarith only [harea]
  obtain ⟨i,A,B,C,x,y,R,hdet,hmark,hiso⟩ := hs N hn V Y a hv.1 hy.1 ha hpos hfree
  rw [hd',hg'] at hmark
  obtain ⟨s,hs,e',_⟩ := sign e
  refine ⟨k,i,c,s*u,b,v,s*W,A,B,C,x,y, (rev_det (i:=c) (A:=k) (B:=W) (C:=b) (x:=v) (y:=u) hs).trans hm, hdet,?_,hmark,?_⟩
  · change markedGram (rev c k W b v u s) = _
    rw [rev_mark hs, e',hd,hg,ht]
  · rintro ⟨Q,hq,heq⟩
    have h₁ := same_counts hp hn.1 hdet hiso
    have hu : IsUnit Q.det := by rw [hq]; exact isUnit_one
    have h₂ := count_eq_of_isometry (M:=rev c k W b v u s) (N:=polar i A B C x y) hu heq
    apply ne_of_lt he
    rw [h₁, rev_count c k W b v u hs]
    exact congrFun h₂.symm _

/-- At index 6 or 7 every transferred pair is saturated, since no
square greater than 1 divides the index. Its marked basis therefore
supplies the right-hand count in the shared-plane argument. -/
theorem shared (hp : p.Prime) (hs : SaturatedExtension p)
    (hn : Admissible p N) (hh : k = 6 ∨ k = 7)
    (hd : 0<d) (hg : d≤g) (ht : 0≤t) (ht' : 2*t≤d)
    (he : d*g = 4*(p:ℤ)*k+t^2) (hsmall : d+g<(p:ℤ))
    (hv : occurs N d) (hw : occurs N g) (J : ℤ) :
    SharedPlaneAt p d k t N J := by
  have hpos : (0:ℤ)<p := by exact_mod_cast hp.pos
  have h := right_of_admissible hp.pos hn
  obtain ⟨V,hv⟩ := hv
  obtain ⟨Y,hw⟩ := hw
  have hd' : norm N V = d := hv.2
  have hg' : norm N Y = g := hw.2
  obtain ⟨a,ha,had⟩ := h.area V Y
  rw [hd',hg'] at had
  have hass : a=t ∨ a= -t := by
    apply short_sign (Nat.prime_iff_prime_int.mp hp) hpos
      (h.small_pair ha (by omega) (by omega)) (by omega)
    rw [show a^2-t^2=4*(p:ℤ)*k - (d*g-a^2) by linarith only [he]]
    exact dvd_sub (dvd_mul_right _ _) had
  have he' : d*g-a^2 = 4*(p:ℤ)*k := by
    rcases hass with e|e <;> rw[e] <;> linarith only [he]
  have hk : 0<k := by omega
  have hfree : ¬ defect V Y := by
    rintro ⟨m,j,z,hm,hz⟩
    have hsq := index_square h ha hpos (k:=k) (by rw [hd',hg',he']) hz
    have hle := Int.le_of_dvd hk hsq
    have h₂ : m=2 := by nlinarith only [hle,hm,show k≤7 by omega]
    rw [h₂] at hsq
    norm_num at hsq
    omega
  obtain ⟨i,A,B,C,x,y,R,hdet,hmark,hiso⟩ := hs N hn V Y a hv.1 hw.1 ha
    (by rw [hd',hg',he']; exact mul_pos (by omega) hk) hfree
  rw [hd',hg'] at hmark
  have harea : area (polar i A B C x y) = 4*(p:ℤ)*k := by
    have hm := hmark
    simp only [markedGram,Prod.mk.injEq] at hm
    rw [area,hm.1,hm.2.1,hm.2.2,he']
  rw [area_polar,hdet] at harea
  have hi : i=k := mul_left_cancel₀ (show 4*(p:ℤ)≠0 by omega)
    (by linarith only [harea] : 4*(p:ℤ)*i=4*(p:ℤ)*k)
  subst i
  obtain ⟨s,hsig,_,ha'⟩ := sign hass
  have hc := (same_counts hp.pos hn.1 hdet hiso).trans (rev_count k A B C x y hsig)
  simp only [entries,Prod.mk.injEq] at hmark
  refine ⟨C,s*y,x,s*B,A,?_,?_,?_,congrFun hc.symm J⟩
  · rcases hsig with rfl|rfl <;> linarith only [hmark.2.1]
  · simp only [polar,det_fin_three,Matrix.cons_val,Matrix.of_apply] at hdet
    rw [← hmark.2.1]
    rcases hsig with rfl|rfl <;> linarith only [hdet]
  · rw [ha',←hmark.2.2]
    ring

private theorem three (hp : 0 < p) (hr : ShortBasisRigidity p)
    (hm : Admissible p M) (hn : Admissible p N) (hv : BasisValues M d g l t)
    (he : count N H < count M H) :
    ThreeNorms p N d g l := by
  intro hdp hgp hlp rd rg rl
  have hx : M.adjugate 0 0=d := by simpa [WitnessBridge.norm,Glue.value] using hv.axis
  have hy : M.adjugate 1 1=g := by simpa [WitnessBridge.norm,Glue.value] using hv.first
  have hz : M.adjugate 2 2=l := by simpa [WitnessBridge.norm,Glue.value] using hv.second
  have hall : ∀ i : Fin 3, M.adjugate i i < (p:ℤ) ∧ represents N (M.adjugate i i) := by
    intro i
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl
    · rw [hx]
      exact ⟨hdp,rd⟩
    · rw [hy]
      exact ⟨hgp,rg⟩
    · rw [hz]
      exact ⟨hlp,rl⟩
  obtain ⟨Q,hq⟩ := hr M N hm hn hall
  exact (ne_of_lt he) (congrFun (same_counts hp hm.1 hn.1 hq).symm _)

set_option maxHeartbeats 800000 in
/-- The two lower bounds, the missing-shell alternatives, and the
equal-index obstruction all follow from the same first excess. -/
theorem entrance (hp : p.Prime) (hp₂ : 2<p) (hs : SaturatedExtension p)
    (hr : ShortBasisRigidity p) (hn : Admissible p N)
    (hm : (polar c k W b v u).det=2*(p:ℤ))
    (hk : 0<k) (hb : k≤b) (hw : W^2≤k^2)
    (hd : d=4*k*b-W^2) (hg : g=4*k*c-v^2) (hl : l=4*b*c-u^2)
    (ht : t=W*v-2*k*u) (ht₀ : 0≤t) (ht' : 2*t≤d) (ha : 4*(W*u-2*b*v)^2≤d^2)
    (hmin : d≤g) (hh : 2*(H:ℤ)≤p)
    (before : Before (polar c k W b v u) N H)
    (he : count N H<count (polar c k W b v u) H) :
    EntranceData p H d k b W g l t (W*u-2*b*v) := by
  have hd₀ : 0<d := by
    nlinarith only [hd,hw,mul_le_mul_of_nonneg_left hb hk.le,sq_pos_of_pos hk]
  have hc : d*c=(p:ℤ)+k*u^2-W*u*v+b*v^2 := by
    have h := hm
    simp only [polar,det_fin_three,Matrix.cons_val,Matrix.of_apply] at h
    rw [hd]
    linarith only [h]
  have hg' : d*g=4*(p:ℤ)*k+t^2 := by
    rw [hg,ht]
    linarith only [congrArg (fun z:ℤ => 4*k*z) hc,congrArg (fun z:ℤ => v^2*z) hd]
  have hl' : d*l=4*(p:ℤ)*b+(W*u-2*b*v)^2 := by
    rw [hl]
    linarith only [congrArg (fun z:ℤ => 4*b*z) hc,congrArg (fun z:ℤ => u^2*z) hd]
  have hpos : (0:ℤ)<p := by exact_mod_cast hp.pos
  have hext := extension_input hp.pos hs hn hm hd hg ht
    (by linarith only [hg',mul_pos hpos hk]) he
  let M := rev c k W b v u 1
  have hcount : count (polar c k W b v u) = count M := rev_count c k W b v u (Or.inl rfl)
  have hv : BasisValues M d g l t := by
    constructor <;> simp only [M,rev,polar,WitnessBridge.norm,Glue.value,adjugate_fin_three,
      Matrix.cons_val,Matrix.of_apply] <;> linarith only [hd,hg,hl,ht]
  have hM : Admissible p M := by
    refine ⟨(rev_det (i:=c) (A:=k) (B:=W) (C:=b) (x:=v) (y:=u) (s:=1)
      (Or.inl rfl)).trans hm,⟨k,c,1*u,b,v,1*W,rfl⟩,Or.inr ⟨?_,?_⟩⟩
    · change 0<2*k
      omega
    · simp only [M,rev,polar,adjugate_fin_three,Matrix.cons_val,Matrix.of_apply]
      linarith only [hd,hd₀]
  have hbefore : Before M N H := by
    unfold Before at before ⊢
    rwa [←hcount]
  have hthree := three hp.pos hr hM hn hv (H:=H) (by rwa [←hcount])
  have hwit := axisWitness_of_admissible hp hp₂ hM hn hext hthree hv hbefore
    hd₀ hmin hk ht₀ ht' hg' hh
  refine EntranceData.of_counts hpos hk hb hw hd₀ hd hc hg' hl' ht₀ ht' ha hmin hwit he ?_
  intro hgap hk67
  have hf := fun n (_:0<n) => shell_finite hp.pos hM n
  have rd : occurs N d := by
    by_contra h
    have hu := hbefore.by_missing hf hd₀ (by simp [sixPrimitive]) hv.axis h
    omega
  have rg : occurs N g := by
    by_contra h
    have hu := hbefore.by_missing hf (hd₀.trans_le hmin) (by simp [sixPrimitive]) hv.first h
    omega
  rw [←ht]
  exact shared hp hs hn hk67 hd₀ hmin ht₀ ht' hg' (by omega) rd rg _

end Centered

/-- An extremal pair in centered coordinates. The criterion uses only one
comparison between the axis norm and another basis norm. It requires no
choice of a particular representative in the right lattice. -/
def CenteredMaximum (p H : ℕ) : Prop :=
  ∃ (N : Mat) (c k W b v u : ℤ),
    Admissible p N ∧ (polar c k W b v u).det = 2*(p:ℤ) ∧
    0 < k ∧ k ≤ b ∧ W^2 ≤ k^2 ∧
    0 ≤ W*v-2*k*u ∧ 2*(W*v-2*k*u) ≤ 4*k*b-W^2 ∧
    4*(W*u-2*b*v)^2 ≤ (4*k*b-W^2)^2 ∧ 4*k*b-W^2 ≤ 4*k*c-v^2 ∧
    Before (polar c k W b v u) N H ∧ count N H < count (polar c k W b v u) H

theorem CenteredMaximum.refined {p H : ℕ} [Fact p.Prime]
    (h : CenteredMaximum p H) (hp₂ : 2 < p) (hs : SaturatedExtension p)
    (hr : ShortBasisRigidity p) (hh : 2*H ≤ p) :
    RefinedExtremal p H := by
  obtain ⟨N,c,k,W,b,v,u,hn,hm,hk,hb,hw,ht₀,ht',ha,hmin,before,he⟩ := h
  let d := (4*k*b-W^2).toNat
  have hpos : 0 < 4*k*b-W^2 := by
    nlinarith only [hw,mul_le_mul_of_nonneg_left hb hk.le,sq_pos_of_pos hk]
  have hd : (d:ℤ) = 4*k*b-W^2 := Int.toNat_of_nonneg hpos.le
  rw [←hd] at ht' ha hmin
  have a := Centered.entrance (Fact.out : p.Prime) hp₂ hs hr hn hm hk hb hw
    hd rfl rfl rfl ht₀ ht' ha hmin (by exact_mod_cast hh) before he
  exact refined_of_entrance_matrix (d:=d) (by omega) a hm

/-- Conditional shape theorem. In addition to class supply one needs
coverage by the maximum, centered coordinates for a maximizing ordered
pair, the coarse upper bound, extension of saturated pairs, and rigidity
when all three short basis norms are represented. -/
theorem shape_of_centered_geometry {h B : ℕ → ℕ}
    (large : ∀ᶠ p in throughPrimes, 15488 ≤ h p)
    (classes : ∀ᶠ p in throughPrimes, ∃ T : Finset (ℤ × ℤ × ℤ),
      h p ≤ 8*T.card ∧ ∀ t ∈ T, Reduced23 p t)
    (geometry : ∀ᶠ p in throughPrimes,
      WeakCovers p (B p) ∧ CenteredMaximum p (B p) ∧
      2*B p ≤ p ∧ SaturatedExtension p ∧ ShortBasisRigidity p) :
    liminf (primeRatio B) throughPrimes = 1/6 ∧
    (primeSpectrum (primeRatio B)).Infinite ∧
    (primeSpectrum (primeRatio B)).Countable ∧
    (∀ t : ℝ, 1/6 < t → Set.Finite (primeSpectrum (primeRatio B) ∩ Set.Ici t)) ∧
    (∀ x : ℝ, 1/6 < x → x ∈ primeSpectrum (primeRatio B) → AxisSlope x) ∧
    (∀ x : ℝ, AccPt x (𝓟 (primeSpectrum (primeRatio B))) ↔ x = 1/6) := by
  obtain ⟨P,hP⟩ := eventually_atTop.mp (eventually_inf_principal.mp geometry)
  refine shape_of_class_count large classes ⟨max P 3,?_⟩
  intro p hp h
  obtain ⟨cover,pair,hh,hs,hr⟩ := hP p (by omega) h.out
  exact ⟨cover.covers h.out.pos,pair.refined (by omega) hs hr hh⟩

end GrossCrossings.Directional
