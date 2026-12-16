import GrossCrossings.Directional.GeometryShape
import GrossCrossings.Directional.Related
import GrossCrossings.Directional.RelatedDoubleShear

/-!
# Centering an admissible matrix by integral isometries

First minimize the last squared norm in the adjugate among congruent
models with two positive leading minors. For that norm, or for a
prescribed marked norm, minimize the trace of the leading binary block.
Every move retains an actual integral isometry. The original matrix
need not participate in a strict representation-count comparison.
-/

open Matrix

namespace GrossCrossings.Directional

namespace RelatedReduction

variable {p : ℕ} {N : Mat} {d c k W b v u : ℤ}

/-- The last coordinate of the adjugate has norm d. -/
def Candidate (p : ℕ) (N : Mat) (d c k W b v u : ℤ) : Prop :=
  (polar c k W b v u).det = 2*(p:ℤ) ∧ Related (polar c k W b v u) N ∧
  d = 4*k*b-W^2 ∧ 0 < d ∧ 0 < k

def Available (p : ℕ) (N : Mat) (d : ℤ) : Prop :=
  ∃ c k W b v u : ℤ, Candidate p N d c k W b v u

private theorem least {P : ℤ → Prop} (ex : ∃ n, P n) (pos : ∀ n, P n → 0 < n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  have en : ∃ a : ℕ, P (a:ℤ) := by
    obtain ⟨n,hn⟩ := ex
    exact ⟨n.toNat,by rwa [Int.toNat_of_nonneg (pos n hn).le]⟩
  refine ⟨Nat.find en, Nat.find_spec en, ?_⟩
  intro n hn
  have he := Int.toNat_of_nonneg (pos n hn).le
  have ht := Nat.find_min' en (m:=n.toNat) (by rwa [he])
  omega

private theorem Candidate.bpos (h : Candidate p N d c k W b v u) : 0 < b := by
  obtain ⟨_,_,he,hd,hk⟩ := h
  by_contra! hb
  have hx := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*k by omega) hb
  linarith only [hx,he,hd,sq_nonneg W]

private def Cost (p : ℕ) (N : Mat) (d n : ℤ) : Prop :=
  ∃ c k W b v u : ℤ, Candidate p N d c k W b v u ∧ n = k+b

private theorem ordered (h : Available p N d) :
    ∃ c k W b v u : ℤ, Candidate p N d c k W b v u ∧ k≤b ∧
      ∀ n, Cost p N d n → k+b ≤ n := by
  have hx : ∃ n, Cost p N d n := by
    obtain ⟨c,k,W,b,v,u,h⟩ := h
    exact ⟨k+b,c,k,W,b,v,u,h,rfl⟩
  have hp : ∀ n, Cost p N d n → 0 < n := by
    rintro _ ⟨c,k,W,b,v,u,hc,rfl⟩
    exact add_pos hc.2.2.2.2 hc.bpos
  obtain ⟨_,⟨c,k,W,b,v,u,hc,rfl⟩,hmin⟩ := least hx hp
  rcases le_total k b with hkb | hbk
  · exact ⟨c,k,W,b,v,u,hc,hkb,hmin⟩
  obtain ⟨hs,he⟩ := Related.swap01 c k W b v u
  refine ⟨c,b,W,k,u,v,⟨hs.trans hc.1,he.trans hc.2.1,?_,hc.2.2.2.1,hc.bpos⟩,hbk,?_⟩
  · rw [hc.2.2.1]
    ring
  · rwa [add_comm b k]

private theorem reduced (h : Available p N d) :
    ∃ c k W b v u : ℤ, Candidate p N d c k W b v u ∧ k≤b ∧ 0≤W ∧ W≤k := by
  obtain ⟨c,k,W,b,v,u,hc,hkb,hmin⟩ := ordered h
  have hw : ¬(k < W ∨ W < -k) := by
    intro hw
    obtain ⟨B,w,t,_,hB,he,hdet,hrel⟩ :=
      Related.shorten01 (c:=c) (u:=u) (v:=v) hc.2.2.2.2
        (hc.2.2.1 ▸ hc.2.2.2.1) hw
    have hnew : Candidate p N d c k w B v t :=
      ⟨hdet.trans hc.1,hrel.trans hc.2.1,hc.2.2.1.trans he.symm,
        hc.2.2.2.1,hc.2.2.2.2⟩
    exact (not_le_of_gt (add_lt_add_right hB k)) (hmin (k+B) ⟨c,k,w,B,v,t,hnew,rfl⟩)
  by_cases hs : 0≤W
  · exact ⟨c,k,W,b,v,u,hc,hkb,hs,by omega⟩
  obtain ⟨hf,he⟩ := Related.flip0 c k W b v u
  exact ⟨c,k,-W,b,-v,u,⟨hf.trans hc.1,he.trans hc.2.1,
    by simpa only [neg_sq] using hc.2.2.1,hc.2.2.2⟩,hkb,by omega,by omega⟩

theorem centered (h : Available p N d) :
    ∃ c k W b v u : ℤ, (polar c k W b v u).det = 2*(p:ℤ) ∧
      Related (polar c k W b v u) N ∧ d = 4*k*b-W^2 ∧
      0<k ∧ k≤b ∧ 0≤W ∧ W≤k ∧ 0≤W*v-2*k*u ∧ 2*(W*v-2*k*u)≤d ∧
      4*(W*u-2*b*v)^2≤d^2 := by
  obtain ⟨c,k,W,b,v,u,⟨hd,hc,he,hpos,hk⟩,hb,hw,hw'⟩ := reduced h
  obtain ⟨C,V,U,hD,hC,ht,ht',hT⟩ := center_two_lifts_related c k W b v u (he ▸ hpos)
  exact ⟨C,k,W,b,V,U,hD.trans hd,hC.trans hc,he,hk,hb,hw,hw',ht,
    by rwa [he],by rwa [he]⟩

private theorem first (h : Admissible p N) : ∃ d, Available p N d := by
  obtain ⟨hdet,⟨c,k,W,b,v,u,rfl⟩,hpos⟩ := h
  rcases hpos with ⟨hk,hd⟩ | ⟨hc,hd⟩
  · refine ⟨4*k*b-W^2,c,k,W,b,v,u,hdet,Related.refl _,rfl,?_,?_⟩
    · simp only [polar,adjugate_fin_three,Matrix.of_apply,Matrix.cons_val] at hd
      linarith only [hd]
    · change 0 < 2*k at hk
      omega
  · obtain ⟨hs,he⟩ := Related.swap02 c k W b v u
    refine ⟨4*c*b-u^2,k,c,u,b,v,W,hs.trans hdet,he,rfl,?_,?_⟩
    · simp only [polar,adjugate_fin_three,Matrix.of_apply,Matrix.cons_val] at hd
      linarith only [hd]
    · change 0 < 2*c at hc
      omega

theorem minimal (h : Admissible p N) :
    ∃ d, Available p N d ∧ ∀ e, Available p N e → d ≤ e := by
  apply least (first h)
  rintro _ ⟨_,_,_,_,_,_,hc⟩
  exact hc.2.2.2.1

end RelatedReduction

theorem Related.reduced_axis_polar {p : ℕ} {N : Mat} {d c k W b v u : ℤ}
    (hdet : (polar c k W b v u).det = 2*(p:ℤ))
    (hc : Related (polar c k W b v u) N)
    (hk : 0 < k) (he : 4*k*b-W^2=d) (hpos : 0 < d) :
    ∃ c k W b v u : ℤ, (polar c k W b v u).det = 2*(p:ℤ) ∧
      Related (polar c k W b v u) N ∧ d = 4*k*b-W^2 ∧
      0<k ∧ k≤b ∧ 0≤W ∧ W≤k ∧ 0≤W*v-2*k*u ∧ 2*(W*v-2*k*u)≤d ∧
      4*(W*u-2*b*v)^2≤d^2 :=
  RelatedReduction.centered ⟨c,k,W,b,v,u,hdet,hc,he.symm,hpos,hk⟩

theorem Related.reduced_axis {p : ℕ} {N : Mat} {d : ℤ}
    (hn : Admissible p N) (hd : N.adjugate 2 2 = d) (hk : 0 < N 0 0) (hpos : 0 < d) :
    ∃ c k W b v u : ℤ, (polar c k W b v u).det = 2*(p:ℤ) ∧
      Related (polar c k W b v u) N ∧ d = 4*k*b-W^2 ∧
      0<k ∧ k≤b ∧ 0≤W ∧ W≤k ∧ 0≤W*v-2*k*u ∧ 2*(W*v-2*k*u)≤d ∧
      4*(W*u-2*b*v)^2≤d^2 := by
  obtain ⟨hdet,⟨c,k,W,b,v,u,rfl⟩,_⟩ := hn
  change 0 < 2*k at hk
  simp only [polar,adjugate_fin_three,Matrix.of_apply,Matrix.cons_val] at hd
  exact Related.reduced_axis_polar hdet (Related.refl _) (by omega) (by linarith only [hd]) hpos

/-- A positive determinant and an admissible model suffice for centering.
No excess, comparison or prior choice of a shortest vector is required. -/
theorem related_centered {p : ℕ} {N : Mat} (hp : 0 < p) (hn : Admissible p N) :
    ∃ c k W b v u : ℤ, (polar c k W b v u).det = 2*(p:ℤ) ∧
      Related (polar c k W b v u) N ∧ 0<k ∧ k≤b ∧ 0≤W ∧ W≤k ∧
      0≤W*v-2*k*u ∧ 2*(W*v-2*k*u)≤4*k*b-W^2 ∧
      4*(W*u-2*b*v)^2≤(4*k*b-W^2)^2 ∧ 4*k*b-W^2≤4*k*c-v^2 := by
  obtain ⟨d,hd,hmin⟩ := RelatedReduction.minimal hn
  have hd₀ : 0 < d := by
    obtain ⟨_,_,_,_,_,_,h⟩ := hd
    exact h.2.2.2.1
  obtain ⟨c,k,W,b,v,u,hdet,hc,hd,hk,hkb,hw,hw',ht,ht',hT⟩ := RelatedReduction.centered hd
  have harea : d*(4*k*c-v^2) = 4*(p:ℤ)*k+(W*v-2*k*u)^2 := by
    simp only [polar,det_fin_three,Matrix.of_apply,Matrix.cons_val] at hdet
    rw [hd]
    linear_combination 2*k*hdet
  have hg : 0 < 4*k*c-v^2 := by
    apply pos_of_mul_pos_right _ hd₀.le
    rw [harea]
    exact add_pos_of_pos_of_nonneg (mul_pos (by omega) hk) (sq_nonneg _)
  obtain ⟨hs,heq⟩ := Related.swap12 c k W b v u
  have hleast := hmin (4*k*c-v^2) ⟨b,k,v,c,W,u,hs.trans hdet,heq.trans hc,rfl,hg,hk⟩
  exact ⟨c,k,W,b,v,u,hdet,hc,hk,hkb,hw,hw',ht,
    hd ▸ ht',hd ▸ hT,hd ▸ hleast⟩

/-- Transfer the whole first-excess comparison along the isometry. -/
theorem centered_maximum {p H : ℕ} {M N : Mat} (hp : 0 < p)
    (hm : Admissible p M) (hn : Admissible p N)
    (hb : WitnessBridge.Before M N H) (he : count N H < count M H) :
    CenteredMaximum p H := by
  obtain ⟨c,k,W,b,v,u,hdet,hr,hk,hkb,hw,hw',ht,ht',hT,hmin⟩ := related_centered hp hm
  refine ⟨N,c,k,W,b,v,u,hn,hdet,hk,hkb,pow_le_pow_left₀ hw hw' 2,ht,ht',hT,hmin,?_,?_⟩
  · unfold WitnessBridge.Before at hb ⊢
    rwa [hr.count]
  · rwa [hr.count]

end GrossCrossings.Directional
