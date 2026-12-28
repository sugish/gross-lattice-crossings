import GrossCrossings.Directional.SourceMassPatch
import GrossCrossings.Directional.FullDFTSupport

/-!
# Concrete integer scales on the selected source rows

For U enclosing the sum and difference support and L = ceil(R^(1/8)),
the shear strip of width 2HL² is o(R^(4/7)). The bounds apply to
the whole fibre, including any sign changes and exchanges that occur
outside the chosen patch.
-/

open Finset Filter
namespace GrossCrossings.Directional.SourceMass

open CriticalDensity PartnerSieve
open FullDFT (Vec height)
open TwinMinima (size)
noncomputable section

def coeff (R : ℝ) := ⌈2*R⌉₊
def spanU (K R : ℝ) := ⌈K * width R⌉₊
def spanH (K R : ℝ) := ⌈K * side R⌉₊
def threshold (R : ℝ) := ⌈R^(1/8:ℝ)⌉₊

variable {K R J : ℝ} {Ω χ : Rect} {D : ℕ}

theorem span_bounds (hK : 1 ≤ K) (hr : 1 ≤ R) :
    width R ≤ (spanU K R:ℝ) ∧ (spanU K R:ℝ) ≤ (K+1) * width R ∧
    (spanH K R:ℝ) ≤ (K+1) * side R ∧ (threshold R:ℝ) ≤ 2 * R^(1/8:ℝ) := by
  have hw : 1 ≤ width R := Real.one_le_rpow hr (by norm_num)
  have hs : 1 ≤ side R := Real.one_le_rpow hr (by norm_num)
  have ht : 1 ≤ R^(1/8:ℝ) := Real.one_le_rpow hr (by norm_num)
  have hw' := zero_le_one.trans hw
  have hs' := zero_le_one.trans hs
  have hk := zero_le_one.trans hK
  refine ⟨(le_mul_of_one_le_left hw' hK).trans (Nat.le_ceil _),?_,?_,?_⟩
  · unfold spanU
    linarith only [hw,Nat.ceil_lt_add_one (mul_nonneg hk hw')]
  · unfold spanH
    linarith only [hs,Nat.ceil_lt_add_one (mul_nonneg hk hs')]
  unfold threshold
  linarith only [ht,Nat.ceil_lt_add_one (zero_le_one.trans ht)]

theorem scale_box (hK : 1 ≤ K) (hr : 1 ≤ R) (hd : R^2 / 2 ≤ (D:ℝ))
    (hd' : (D:ℝ) ≤ 2*R^2) :
    Box (2*(K+1)) R D (coeff R) (spanU K R) (spanH K R) (threshold R) := by
  obtain ⟨_,hu,hh,hl⟩ := span_bounds hK hr
  have hs : side R ≤ width R := Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have hC : 3 ≤ 2*(K+1) := by linarith
  refine ⟨(div_le_div_of_nonneg_left (sq_nonneg R) (by norm_num) (by linarith)).trans hd,
    hd'.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R)),?_,?_,?_,?_⟩
  · unfold coeff
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (zero_le_one.trans hr))
    linarith only [hr,Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*R)]
  · change (spanU K R:ℝ)+spanH K R ≤ 2*(K+1) * width R
    linarith only [hu,hh,mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ K+1)]
  · exact (div_le_self (Real.rpow_nonneg (zero_le_one.trans hr) _) (by linarith)).trans
      (Nat.le_ceil _)
  exact hl.trans (mul_le_mul_of_nonneg_right (by linarith)
    (Real.rpow_nonneg (zero_le_one.trans hr) _))

theorem short (hr : 0 < R) (hJ : 2*J ≤ K) {V : Finset Vec}
    (hv : ∀ v ∈ V, height v ≤ J * width R) : Short V (spanU K R) := by
  have hw : 0 ≤ width R := by unfold width; positivity
  have hh : 2*J * width R ≤ (spanU K R:ℝ) :=
    (mul_le_mul_of_nonneg_right hJ hw).trans (Nat.le_ceil _)
  have hcoord (a b : ℤ) (ha : |(a:ℝ)| ≤ J * width R) (hb : |(b:ℝ)| ≤ J * width R) :
      |a-b| ≤ (spanU K R:ℤ) ∧ |a+b| ≤ (spanU K R:ℤ) := by
    have ht : |(a:ℝ)| + |(b:ℝ)| ≤ (spanU K R:ℝ) := by linarith only [ha,hb,hh]
    have h := (abs_sub (a:ℝ) b).trans ht
    have h' := (abs_add_le (a:ℝ) b).trans ht
    exact ⟨by exact_mod_cast h,by exact_mod_cast h'⟩
  intro v hv' t ht
  obtain ⟨ha,hb⟩ := max_le_iff.mp (hv v hv')
  obtain ⟨hc,hd⟩ := max_le_iff.mp (hv t ht)
  obtain ⟨h₁,h₂⟩ := hcoord _ _ ha hc
  obtain ⟨h₃,h₄⟩ := hcoord _ _ hb hd
  exact ⟨max_le h₁ h₃,max_le h₂ h₄⟩

theorem strip_small (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, (spanH K R:ℝ) * (2*(threshold R:ℝ)^2) < δ * width R := by
  have ht := (PartnerScale.Subpower.const (8*(K+1))).decay (by norm_num : (0:ℝ)<5/28)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (gt_mem_nhds hδ)]
    with R hr he
  obtain ⟨_,_,hh,hl⟩ := span_bounds hK hr
  have hr' := zero_lt_one.trans_le hr
  have hs : 0 < side R := by unfold side; positivity
  have hw : 0 < width R := by unfold width; positivity
  calc
    _ ≤ (K+1) * side R * (2*(2*R^(1/8:ℝ))^2) := mul_le_mul hh
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2) (by norm_num))
      (by positivity) ((Nat.cast_nonneg _).trans hh)
    _ = 8*(K+1) * R^(-(5/28):ℝ) * width R := by
      rw [mul_pow,← Real.rpow_mul_natCast hr'.le,side,width]
      have hx : R^(1/7:ℝ) * R^((1/8:ℝ)*((2:ℕ):ℝ)) = R^(-(5/28):ℝ) * R^(4/7:ℝ) := by
        rw [← Real.rpow_add hr',← Real.rpow_add hr']
        norm_num
      linear_combination 8*(K+1)*hx
    _ < _ := mul_lt_mul_of_pos_right he hw

theorem row_full (h : Patch Ω χ) (hK : 1 ≤ K)
    (hk : 2*spread Ω ≤ K) (hu : radius Ω.u₀ Ω.u₁ ≤ K) :
    ∀ᶠ R in atTop, ∀ D ∈ rows Ω χ R,
      Row (fibre (Ω.blocks R) D) D (coeff R) (spanU K R) (spanH K R) (threshold R) ∧
      (fibre (Ω.blocks R) D).card ≤ 4 ∧
      Box (2*(K+1)) R D (coeff R) (spanU K R) (spanH K R) (threshold R) := by
  obtain ⟨δ,hδ,hsh⟩ := h.shear
  filter_upwards [eventually_ge_atTop (1:ℝ),narrow Ω,Ω.signed_bounds,strip_small hK hδ]
    with R hr hn hb hs
  have hr' := zero_lt_one.trans_le hr
  intro D hD
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hD
  obtain ⟨hm,hg⟩ := mem_sdiff.mp hx
  have hxχ := (mem_filter.mp hm).1
  have hxΩ := h.sub hr' hxχ
  obtain ⟨_,_,_,_,hd,hd'⟩ := hb _ hxΩ
  refine ⟨?_,card_image_le.trans (fibre_card hn hxΩ hg),scale_box hK hr hd hd'⟩
  intro p hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  obtain ⟨ha,hb,hc,hd,_,_⟩ := hb _ hy
  have hM : 2*R ≤ (coeff R:ℝ) := Nat.le_ceil _
  have h₁ (a : ℤ) (ha : R/2 ≤ (a:ℝ) ∧ (a:ℝ) ≤ 2*R) :
      |a| + |y.2| ≤ 2 * (coeff R:ℤ) := by
    have ht : |(a:ℝ)| + |(y.2:ℝ)| ≤ 2 * (coeff R:ℝ) := by
      rw [abs_of_nonneg (by linarith [ha.1] : (0:ℝ) ≤ a)]
      linarith only [hr',hM,ha.2,hc]
    exact_mod_cast ht
  obtain ⟨hxy,hsign⟩ := orbit hn hxΩ hg hy he
  have hne : y.1.1 ≠ y.1.2 := by
    rcases hxy with hxy | hxy
    · rw [hxy]; exact h.distinct hr' hxχ
    rw [hxy]
    exact (h.distinct hr' hxχ).symm
  rw [he] at hd
  refine ⟨hd,primitive_equiv.mpr (mem_filter.mp hy).2,h₁ _ ha,h₁ _ hb,?_,?_,hne,?_⟩
  · have hs' : 0 ≤ side R := by unfold side; positivity
    obtain ⟨hc,hd⟩ := diag_spread hr' hy
    have he : |(y.1.2:ℝ) - y.1.1| ≤ (spanH K R:ℝ) := by
      refine le_trans ?_ (Nat.le_ceil _)
      obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
      obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
      rw [abs_le]
      constructor <;> linarith only [hc₁,hc₂,hd₁,hd₂,mul_le_mul_of_nonneg_right hk hs']
    exact_mod_cast he
  · have hw : |(y.2:ℝ)| ≤ (spanU K R:ℝ) :=
      (Ω.shear_dist hr' hy).trans ((mul_le_mul_of_nonneg_right hu
        (by unfold width; positivity : 0 ≤ width R)).trans (Nat.le_ceil _))
    exact_mod_cast hw
  have hw : (spanH K R:ℝ) * (2*(threshold R:ℝ)^2) < |(y.2:ℝ)| := by
    rcases hsign with hy | hy
    · rw [hy]; exact hs.trans_le (hsh R hr' x hxχ)
    rw [hy,Int.cast_neg,abs_neg]
    exact hs.trans_le (hsh R hr' x hxχ)
  exact_mod_cast hw

end
end GrossCrossings.Directional.SourceMass
