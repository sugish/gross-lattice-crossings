import GrossCrossings.Directional.EarlySaturation
import GrossCrossings.Directional.GeometryShape

/-!
# One late direction at the growing cutoff

For K = p^(1/30), H = p/K, A = p^(1/6) and K > 2, a first excess
after 2H on a side whose axis norm exceeds A forces k < K and a
saturated common plane. The lower bound k ≥ 6 additionally uses the
extension of saturated pairs and a strict excess. Neither the opposite
first excess nor a choice of shortest vectors on the right is required.
-/

open Matrix

namespace GrossCrossings.Directional.WitnessBridge

variable {P : ℕ} {M N : Mat} {d g l k t h a : ℤ} {v w : Point} {K : ℝ}

/-- A realized, saturated binary Gram matrix. Both signs have already
been aligned, so the two sides use exactly the same t. -/
def SaturatedPair (M : Mat) (d g t : ℤ) : Prop :=
  ∃ v w, v ∈ shell M d ∧ w ∈ shell M g ∧ restriction M v w t ∧ ¬ defect v w

theorem BasisValues.saturatedPair (basis : BasisValues M d g l t)
    (hm : Admissible P M) : SaturatedPair M d g t := by
  obtain ⟨r,hr,_⟩ := restrictions_of_admissible hm (1,0,0) (0,1,0)
  have ht := hr.pm.2
  rw [basis.axis,basis.first] at ht
  change norm M (1,-1,0) = _ at ht
  rw [basis.diff] at ht
  refine ⟨(1,0,0),(0,1,0),⟨by simp [sixPrimitive],basis.axis⟩,
    ⟨by simp [sixPrimitive],basis.first⟩,by rwa [show t = r by omega],?_⟩
  rintro ⟨m,i,z,hm,he⟩
  have h₁ := congrArg (fun x : Point => x.2.1) he
  simp only [Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,
    mul_zero,zero_add] at h₁
  have := Int.le_of_dvd (by decide : (0:ℤ)<1) (show m ∣ 1 from ⟨z.2.1,h₁⟩)
  omega

private theorem orient (hv : v ∈ shell N d) (hw : w ∈ shell N g)
    (hr : restriction N v w a) (ha : a = t ∨ a = -t) (hs : ¬ defect v w) :
    SaturatedPair N d g t := by
  rcases ha with rfl|e
  · exact ⟨v,w,hv,hw,hr,hs⟩
  have hw' : norm N w = g := hw.2
  refine ⟨v,-w,hv,⟨?_,?_⟩,?_,?_⟩
  · simpa [sixPrimitive] using hw.1
  · have h := hr 0 (-1)
    simp only [zero_smul,zero_add,neg_smul,one_smul] at h
    linarith only [h,hw']
  · intro i j
    rw [smul_neg,←neg_smul,hr,e]
    have h := hr 0 (-1)
    simp only [zero_smul,zero_add,neg_smul,one_smul] at h
    rw [h]
    ring
  · rintro ⟨m,i,z,hm,he⟩
    apply hs
    refine ⟨m,-i,-z,hm,?_⟩
    rw [neg_smul,smul_neg,←neg_add,←he,neg_neg]

private theorem transported {A B Q : Mat} (hp : 0 < P) (hA : A.det = 2*(P:ℤ))
    (hB : B.det = 2*(P:ℤ)) (he : B.adjugate = Qᵀ * A.adjugate * Q) :
    count A = count B :=
  count_eq_of_isometry (Int.isUnit_iff.mpr (adjugate_isometry_det hp hA hB he)) he

/-- A strict count difference rules out congruence of the two marked
models obtained by extending the two saturated pairs. -/
theorem SaturatedPair.marked (left : SaturatedPair M d g t) (right : SaturatedPair N d g t)
    (hp : 0 < P) (hm : Admissible P M) (hn : Admissible P N)
    (hext : SaturatedExtension P) (harea : 0 < d*g-t^2)
    (he : count N h < count M h) : MarkedBases P d g t := by
  obtain ⟨V,W,hV,hW,hL,hLs⟩ := left
  obtain ⟨v,w,hv,hw,hR,hRs⟩ := right
  have hd : norm M V = d := hV.2
  have hg : norm M W = g := hW.2
  have hd' : norm N v = d := hv.2
  have hg' : norm N w = g := hw.2
  obtain ⟨i,A,B,C,x,y,R,hi,hmark,hiso⟩ := hext M hm V W t hV.1 hW.1 hL
    (by rwa [hd,hg]) hLs
  obtain ⟨j,D,E,F,u,z,S,hj,hmark',hiso'⟩ := hext N hn v w t hv.1 hw.1 hR
    (by rwa [hd',hg']) hRs
  rw [hd,hg] at hmark
  rw [hd',hg'] at hmark'
  refine ⟨i,j,A,B,C,x,y,D,E,F,u,z,hi,hj,hmark,hmark',?_⟩
  rintro ⟨Q,_,hq⟩
  apply ne_of_lt he
  rw [transported hp hm.1 hi hiso,transported hp hn.1 hj hiso',transported hp hi hj hq]

theorem SaturatedPair.index_ge_six (left : SaturatedPair M d g t)
    (right : SaturatedPair N d g t) (hp : P.Prime) (hp₂ : 2 < P)
    (hm : Admissible P M) (hn : Admissible P N) (hext : SaturatedExtension P)
    (a₀ : PairProjection P d g l k t) (he : count N h < count M h) :
    6 ≤ k := by
  have hpos : (0:ℤ) < P := by exact_mod_cast hp.pos
  have hodd : ¬ (2:ℤ) ∣ (P:ℤ) := by
    have h := hp.eq_two_or_odd
    omega
  have harea : d*g-t^2 = 4*(P:ℤ)*k := by linarith only [a₀.first]
  have ha : 0 < d*g-t^2 := by
    rw [harea]
    exact mul_pos (by omega) a₀.index_pos
  exact (left.marked right hp.pos hm hn hext ha he).lower hpos hodd a₀.index_pos harea

/-- The numerical part of the growing-cutoff argument in the
parameterization p = K^30, H = K^29 and A = K^5. The bound on g
after transfer has the improved exponent 13/15. -/
theorem deep_pair_scaled (hp : P.Prime) (hm : Admissible P M) (hn : Admissible P N)
    (a₀ : PairProjection P d g l k t) (basis : BasisValues M d g l t)
    (rigid : ThreeNorms P N d g l) (before : Before M N h)
    (hK : 2 < K) (hP : (P:ℝ) = K^30) (hd : K^5 < d) (hh : 2*K^29 < h) :
    (k:ℝ) < K ∧ 3*(g:ℝ) < 16*K^26 ∧ (k:ℝ)*g < 2*K^29 ∧
      SaturatedPair M d g t ∧ SaturatedPair N d g t := by
  have hK₀ : 0 < K := by linarith only [hK]
  have hsmall : 2*K^29 < P := by
    rw [hP]
    linarith only [mul_lt_mul_of_pos_right hK (show 0 < K^29 by positivity)]
  have hsize : 27*(P:ℝ)^2 ≤ (2*K^29)^3 := by
    have hpow : 4 ≤ K^27 :=
      le_trans (by norm_num : (4:ℝ) ≤ 2^27) (pow_le_pow_left₀ (by norm_num) hK.le 27)
    rw [hP]
    linarith only [mul_le_mul_of_nonneg_right hpow (show 0 ≤ K^60 by positivity),
      show 0 ≤ K^60 by positivity]
  have hg₀ : (0:ℝ) < g := by exact_mod_cast a₀.pos.trans_le a₀.minimum
  have hg : (g:ℝ) < 4*K^28 := by
    have hv : 27*(d:ℝ)*g^2 ≤ 256*(P:ℝ)^2 := by exact_mod_cast a₀.volume
    rw [hP] at hv
    by_contra! h
    have hgsq := pow_le_pow_left₀ (by positivity) h 2
    have hmul := mul_le_mul hd.le hgsq (by positivity) (show (0:ℝ) ≤ d from
      (show 0 < K^5 by positivity).le.trans hd.le)
    linarith only [hv,hmul,mul_lt_mul_of_pos_right hK (show 0 < K^60 by positivity),
      show 0 < K^60 by positivity]
  have hgH : (g:ℝ) < 2*K^29 := by
    linarith only [hg,mul_lt_mul_of_pos_right hK (show 0 < K^28 by positivity)]
  obtain ⟨_,_,hh'⟩ := pair_tail hp hm hn a₀ basis rigid before hsize hsmall hh
  obtain ⟨_,plane,_,_,_,hk⟩ := hh'.resolve_left (fun q => (not_lt.mpr hgH.le) q.1)
  have hkK : (k:ℝ) < K := by
    rw [hP] at hk
    apply lt_of_lt_of_eq hk
    rw [div_eq_iff (by positivity : 2*K^29 ≠ 0)]
    ring
  have hg' : 3*(g:ℝ) < 16*K^26 := by
    have h₁ : 3*d*g ≤ 16*(P:ℤ)*k := by
      linarith only [a₀.first,a₀.centered,mul_le_mul_of_nonneg_left a₀.minimum a₀.pos.le]
    have h₂ : 3*(d:ℝ)*g ≤ 16*(P:ℝ)*k := by exact_mod_cast h₁
    rw [hP] at h₂
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ K^5 by positivity)
    linarith only [h₂,mul_lt_mul_of_pos_right hd hg₀,
      mul_lt_mul_of_pos_left hkK (show 0 < K^30 by positivity)]
  have hkg : (k:ℝ)*g < 2*K^29 := by
    have hpow : 4 ≤ K^2 := by nlinarith only [hK]
    linarith only [mul_lt_mul_of_pos_right hkK hg₀, mul_lt_mul_of_pos_left hg' hK₀,
      mul_le_mul_of_nonneg_right hpow (show 0 ≤ K^27 by positivity),
      show 0 < K^27 by positivity]
  obtain ⟨v,w,r,hv,hw,hr,ha,_,hs⟩ := plane.saturated hp hm hn a₀ basis before
    hsmall hh (by linarith only [hkg,show 0 < K^29 by positivity])
  exact ⟨hkK,hg',hkg,basis.saturatedPair hm,orient hv hw hr ha hs⟩

/-- The growing cutoff with the powers of p as in the moment estimate.
The strict inequality at h and extension of saturated pairs enter only
in the lower bound on k and its consequence 4g < p. -/
theorem deep_pair (hp : P.Prime) (hm : Admissible P M) (hn : Admissible P N)
    (a₀ : PairProjection P d g l k t) (basis : BasisValues M d g l t)
    (rigid : ThreeNorms P N d g l) (before : Before M N h)
    (hext : SaturatedExtension P) (he : count N h < count M h)
    (hP : 2^30 < P) (hd : (P:ℝ)^(1/6:ℝ) < d)
    (hh : 2*((P:ℝ)/((P:ℝ)^(1/30:ℝ))) < h) :
    6 ≤ k ∧ (k:ℝ) < (P:ℝ)^(1/30:ℝ) ∧ 3*(g:ℝ) < 16*(P:ℝ)^(13/15:ℝ) ∧
      k*g < (P:ℤ) ∧ 4*g < (P:ℤ) ∧ SaturatedPair M d g t ∧ SaturatedPair N d g t := by
  let K := (P:ℝ)^(1/30:ℝ)
  have h₀ : (0:ℝ) ≤ P := by positivity
  have hK₀ : 0 < K := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have h₃₀ : (P:ℝ) = K^30 := by
    unfold K
    rw [← Real.rpow_mul_natCast h₀]
    norm_num
  have hK : 2 < K := by
    by_contra! hu
    have hP' : (2:ℝ)^30 < P := by exact_mod_cast hP
    exact not_le.mpr hP' (h₃₀.le.trans (pow_le_pow_left₀ hK₀.le hu 30))
  have h₅ : K^5 = (P:ℝ)^(1/6:ℝ) := by
    unfold K
    rw [← Real.rpow_mul_natCast h₀]
    norm_num
  have h₂₆ : K^26 = (P:ℝ)^(13/15:ℝ) := by
    unfold K
    rw [← Real.rpow_mul_natCast h₀]
    norm_num
  have h₂₉ : (P:ℝ)/K = K^29 := by
    rw [h₃₀,div_eq_iff hK₀.ne']
    ring
  change 2*((P:ℝ)/K) < h at hh
  rw [h₂₉] at hh
  obtain ⟨hk,hg,hkg,left,right⟩ := deep_pair_scaled hp hm hn a₀ basis rigid before
    hK h₃₀ (h₅.trans_lt hd) hh
  have hk₆ := left.index_ge_six right hp (by omega) hm hn hext a₀ he
  have hkg' : k*g < (P:ℤ) := by
    have hlt : (k:ℝ)*g < P := by
      rw [h₃₀]
      linarith only [hkg,mul_lt_mul_of_pos_right hK (show 0 < K^29 by positivity)]
    exact_mod_cast hlt
  have hg₄ := mul_le_mul_of_nonneg_right (show 4 ≤ k by omega)
    (a₀.pos.trans_le a₀.minimum).le
  rw [h₂₆] at hg
  exact ⟨hk₆,hk,hg,hkg',hg₄.trans_lt hkg',left,right⟩

end GrossCrossings.Directional.WitnessBridge
