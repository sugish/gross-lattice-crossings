import GrossCrossings.Directional.GeometryShape

/-!
# A preliminary upper bound from centered coordinates

For a late first excess, the first two norms and their difference
vector are short as soon as d ≥ 9k. The only remaining axes have
squared norm 3, 4, 7, 8 or 15, with k = 2 required at 15.
Their count identity is isolated as a separate input.
-/

open Matrix
namespace GrossCrossings.Directional
open WitnessBridge

/-- The short-axis comparison uses the reduced left model.
At norm 15 only the block with projected minimum two is needed. -/
def SmallAxisRigidity (p : ℕ) : Prop :=
  ∀ (N : Mat) (c k W b v u : ℤ), Admissible p N →
    (polar c k W b v u).det = 2*(p:ℤ) → 0 < k → k ≤ b → W^2 ≤ k^2 →
    (let d := 4*k*b-W^2
     d = 3 ∨ d = 4 ∨ d = 7 ∨ d = 8 ∨ (d = 15 ∧ k = 2)) →
    occurs N (4*k*b-W^2) → count (polar c k W b v u) = count N

namespace CoarseHalf

variable {p d k b W g l t z c u v : ℤ}

/-- The two even blocks at k = 2 would force p even. -/
theorem small_cases (hodd : ¬ 2 ∣ p) (hk : 0 < k) (hb : k ≤ b)
    (hw : W^2 ≤ k^2) (hd : d = 4*k*b - W^2)
    (hc : d*c = p+k*u^2-W*u*v+b*v^2) :
    9*k ≤ d ∨ d = 3 ∨ d = 4 ∨ d = 7 ∨ d = 8 ∨ (d = 15 ∧ k = 2) := by
  have hred : 3*k^2 ≤ d := by
    linarith only [hd, hw, mul_le_mul_of_nonneg_left hb hk.le]
  rcases le_or_gt (9*k) d with h | h
  · exact Or.inl h
  right
  have hk2 : k ≤ 2 := by
    by_contra! h'
    nlinarith only [h',hred,h,mul_nonneg hk.le (show 0 ≤ k-3 by omega)]
  rcases show k = 1 ∨ k = 2 by omega with rfl | rfl
  · have hW : W = -1 ∨ W = 0 ∨ W = 1 := by
      have : -1 ≤ W ∧ W ≤ 1 := by constructor <;> nlinarith only [hw]
      omega
    rcases hW with rfl|rfl|rfl <;> norm_num at hd h hb <;> omega
  · have hW : W = -2 ∨ W = -1 ∨ W = 0 ∨ W = 1 ∨ W = 2 := by
      have : -2 ≤ W ∧ W ≤ 2 := by constructor <;> nlinarith only [hw]
      omega
    have hb2 : b = 2 := by linarith only [hd,hw,h,hb]
    subst b
    rcases hW with rfl|rfl|rfl|rfl|rfl
    · exfalso
      apply hodd
      refine ⟨6*c-u^2-u*v-v^2,?_⟩
      rw [hd] at hc
      linarith only [hc]
    · norm_num at hd
      omega
    · exfalso
      apply hodd
      refine ⟨8*c-u^2-v^2,?_⟩
      rw [hd] at hc
      linarith only [hc]
    · norm_num at hd
      omega
    · exfalso
      apply hodd
      refine ⟨6*c-u^2+u*v-v^2,?_⟩
      rw [hd] at hc
      linarith only [hc]

theorem short_bounds (hp : 138240 ≤ p) (hk : 0 < k) (hb : k ≤ b)
    (hw : W^2 ≤ k^2) (hd : d = 4*k*b-W^2) (hg : d*g = 4*p*k+t^2)
    (hl : d*l = 4*p*b+z^2) (ht : 0≤t) (ht' : 2*t≤d)
    (hz : 4*z^2≤d^2) (hmin : d≤g) :
    24*d ≤ p ∧ (9*k ≤ d → 2*(d+g) < p) ∧ (6 ≤ k → 0 < l ∧ 2*l < p) := by
  have hp' : 0 < p := by omega
  have hd' : 0 < d := by
    nlinarith only [hd,hw,mul_le_mul_of_nonneg_left hb hk.le,sq_pos_of_pos hk]
  have h24 : 24*d ≤ p := by
    by_cases h : 300 ≤ d
    · have a : AxisData p d k b W g l t z :=
        ⟨hp',h,hk,hb,hw,hd,hg,hl,ht,ht',hz⟩
      exact a.dilution hmin (by decide) (by norm_num; omega)
    · omega
  refine ⟨h24,?_,?_⟩
  · intro hd9
    have ht2 : 4*t^2 ≤ d^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ d+2*t by omega)]
    apply lt_of_mul_lt_mul_left _ hd'.le
    linarith only [hg, ht2, mul_le_mul_of_nonneg_left hd9 hp'.le,
      mul_le_mul_of_nonneg_left h24 hd'.le, mul_pos hd' hp']
  · intro hk6
    have h18 : 18*b ≤ d := by
      linarith only [hd, hw, mul_le_mul_of_nonneg_left hb hk.le,
        mul_le_mul_of_nonneg_right hk6 (show 0 ≤ b by omega)]
    constructor
    · by_contra! h
      linarith only [hl, mul_nonpos_of_nonneg_of_nonpos hd'.le h,
        mul_pos hp' (show 0 < b by omega), sq_nonneg z]
    · apply lt_of_mul_lt_mul_left _ hd'.le
      linarith only [hl,hz,mul_le_mul_of_nonneg_left h18 hp'.le,
        mul_le_mul_of_nonneg_left h24 hd'.le,mul_pos hd' hp']

set_option maxHeartbeats 1000000 in
theorem centered {P H : ℕ} {N : Mat} (hp : P.Prime) (hbig : 138240 ≤ P)
    (hs : SaturatedExtension P) (hr : ShortBasisRigidity P) (hu : SmallAxisRigidity P)
    (hn : Admissible P N) (hm : (polar c k W b v u).det = 2*(P:ℤ))
    (hk : 0<k) (hb : k≤b) (hw : W^2≤k^2)
    (hd : d=4*k*b-W^2) (hg : g=4*k*c-v^2) (hl : l=4*b*c-u^2)
    (ht : t=W*v-2*k*u) (ht₀ : 0≤t) (ht' : 2*t≤d) (ha : 4*(W*u-2*b*v)^2≤d^2)
    (hmin : d≤g)
    (before : Before (polar c k W b v u) N H)
    (he : count N H<count (polar c k W b v u) H) : 2*H ≤ P := by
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
    have hu' := Int.isUnit_iff.mpr (adjugate_isometry_det hp.pos hm hn.1 hR)
    exact (ne_of_lt he) (congrFun (count_eq_of_isometry hu' hR).symm _)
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
    have hExt := Centered.extension_input hp.pos hs hn hm hd hg ht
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
    have hEq := hu N c k W b v u hn hm hk hb hw hsmall rd
    exact (ne_of_lt he) (congrFun hEq.symm _)

end CoarseHalf

/-- A centered strict excess cannot start after p/2 once p is large. -/
theorem CenteredMaximum.coarse_half {p H : ℕ} (h : CenteredMaximum p H)
    (hp : p.Prime) (hbig : 138240 ≤ p) (hs : SaturatedExtension p)
    (hr : ShortBasisRigidity p) (hu : SmallAxisRigidity p) : 2*H ≤ p := by
  obtain ⟨N,c,k,W,b,v,u,hn,hm,hk,hb,hw,ht₀,ht',ha,hmin,before,he⟩ := h
  exact CoarseHalf.centered hp hbig hs hr hu hn hm hk hb hw
    rfl rfl rfl rfl ht₀ ht' ha hmin before he

end GrossCrossings.Directional
