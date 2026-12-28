import GrossCrossings.Directional.PartnerSieveBounds

/-!
# An integer box covering the full real-parameter rectangle
-/

open Finset Filter

namespace GrossCrossings.Directional.PartnerSieve
open PartnerScale CriticalDensity

noncomputable section

theorem integer_interval {a : ℤ} {v : ℕ} {z A : ℝ} (hz : |z-v| ≤ 1)
    (ha : |(a:ℝ)-z| ≤ A) : a ∈ PartnerMultiplicity.interval v ⌈A+1⌉₊ := by
  have hx : |(a:ℝ)-v| ≤ (⌈A+1⌉₊:ℝ) := by
    rw [← sub_add_sub_cancel (a:ℝ) z (v:ℝ)]
    exact (abs_add_le _ _).trans ((add_le_add ha hz).trans (Nat.le_ceil _))
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  rw [PartnerMultiplicity.interval,mem_Icc]
  exact ⟨by exact_mod_cast (show (v:ℝ)-⌈A+1⌉₊ ≤ a by linarith),
    by exact_mod_cast (show (a:ℝ) ≤ v + (⌈A+1⌉₊:ℝ) by linarith)⟩

theorem int_width {v F : ℝ} (hv : 1 ≤ v) (hf : 0 ≤ F) :
    1 ≤ ⌈F*v+1⌉₊ ∧ (⌈F*v+1⌉₊:ℝ) ≤ (F+2)*v := by
  have h : 0 ≤ F*v := mul_nonneg hf (by linarith)
  refine ⟨Nat.ceil_pos.mpr (by linarith),?_⟩
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ F*v+1 by linarith),hv]

def toDiag (C : Block) : DiagonalTrace.Block := (C.1.1,C.1.2,C.2)

theorem toDiag_injective : Function.Injective toDiag := by
  rintro ⟨⟨a,b⟩,u⟩ ⟨⟨c,d⟩,v⟩
  simp only [toDiag,Prod.mk.injEq]
  tauto

namespace Rect

variable (Ω : Rect)

def extent := radius Ω.a₀ Ω.a₁ + radius Ω.b₀ Ω.b₁ + radius Ω.u₀ Ω.u₁

theorem extent_nn : 0 ≤ Ω.extent :=
  add_nonneg (add_nonneg (radius_nonneg _ _) (radius_nonneg _ _)) (radius_nonneg _ _)

def diagWidth (R : ℝ) := ⌈Ω.extent * side R + 1⌉₊

def shearWidth (R : ℝ) := ⌈Ω.extent * width R + 1⌉₊

def image (R : ℝ) := (Ω.blocks R).image toDiag

theorem image_subset {R : ℝ} (hr : 0 < R) :
    Ω.image R ⊆ PartnerMultiplicity.box ⌊R⌋₊ (Ω.diagWidth R) (Ω.shearWidth R) := by
  have hf : |R - (⌊R⌋₊:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hr.le))]
    linarith only [Nat.lt_floor_add_one R]
  rintro _ h
  obtain ⟨C,hc,rfl⟩ := mem_image.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_product.mp (mem_filter.mp hc).1).1
  have h₁ := radius_nonneg Ω.a₀ Ω.a₁
  have h₂ := radius_nonneg Ω.b₀ Ω.b₁
  have h₃ := radius_nonneg Ω.u₀ Ω.u₁
  have he : 0 ≤ side R := by unfold side; positivity
  have hw : 0 ≤ width R := by unfold width; positivity
  have hu : |(C.2:ℝ)-0| ≤ Ω.extent * width R := by
    rw [sub_zero]
    exact (Ω.shear_dist hr hc).trans
      (mul_le_mul_of_nonneg_right (by unfold extent; linarith) hw)
  refine mem_product.mpr ⟨integer_interval hf ((diag_dist hr ha).trans ?_),mem_product.mpr
    ⟨integer_interval hf ((diag_dist hr hb).trans ?_),integer_interval (by norm_num) hu⟩⟩
  · exact mul_le_mul_of_nonneg_right (by unfold extent; linarith) he
  · exact mul_le_mul_of_nonneg_right (by unfold extent; linarith) he

theorem envelope :
    ∀ᶠ R in atTop, Ω.diagWidth R < ⌊R⌋₊ ∧ 1 ≤ Ω.diagWidth R ∧ 1 ≤ Ω.shearWidth R ∧
      (Ω.diagWidth R:ℝ) ≤ (Ω.extent+2) * side R ∧
      (Ω.shearWidth R:ℝ) ≤ (Ω.extent+2) * width R := by
  filter_upwards [eventually_gt_atTop (2:ℝ),
    small_mul (c := Ω.extent+2) (by norm_num : (1/7:ℝ) < 1)] with R hr hc
  have he : 1 ≤ R := by linarith
  have h₁ := int_width (show 1 ≤ side R from Real.one_le_rpow he (by norm_num)) Ω.extent_nn
  have h₂ := int_width (show 1 ≤ width R from Real.one_le_rpow he (by norm_num)) Ω.extent_nn
  refine ⟨?_,h₁.1,h₂.1,h₁.2,h₂.2⟩
  have h : (Ω.diagWidth R:ℝ) ≤ R/2 := h₁.2.trans hc
  exact_mod_cast (show (Ω.diagWidth R:ℝ) < (⌊R⌋₊:ℝ) by
    linarith only [Nat.lt_floor_add_one R,hr,h])

theorem image_mult :
    ∀ᶠ R in atTop, ∀ E, Ω.mult R E = PartnerMultiplicity.mult (Ω.image R) E := by
  filter_upwards [Ω.signed_bounds] with R hs
  intro E
  rw [mult,PartnerMultiplicity.mult,image,filter_image]
  have h : ((Ω.blocks R).filter fun p => DiagonalTrace.det (toDiag p) = (E:ℤ)) =
      ((Ω.blocks R).filter fun p => detAbs p = E) := by
    ext p
    simp only [mem_filter]
    refine and_congr_right fun hp => ?_
    change p.1.1*p.1.2-p.2^2 = (E:ℤ) ↔ _
    rw [(hs _ hp).2.2.2.1, Int.natCast_inj]
  rw [h,card_image_of_injective _ toDiag_injective]

end Rect
end
end GrossCrossings.Directional.PartnerSieve
