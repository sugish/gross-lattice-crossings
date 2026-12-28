import GrossCrossings.Directional.FullDFTInvariant

/-!
# Constant changes of the critical normalization

Writing h = c R^(-6/7) scales the diagonal interval lengths by c and
the shear and vector scales by √c. Both changes are absorbed by fixed
data when c is fixed. The test is composed with the inverse dilation.
-/

noncomputable section

namespace GrossCrossings.Directional.FullDFT

open Finset PartnerSieve BlockUnit
open scoped ContDiff

def scaledSide (c R : ℝ) := R * (c * PartnerScale.h R)

def scaledWidth (c R : ℝ) := R * Real.sqrt (c * PartnerScale.h R)

def dilate (Ω : Rect) (c : ℝ) (hc : 0 < c) : Rect where
  a₀ := Ω.a₀*c
  a₁ := Ω.a₁*c
  b₀ := Ω.b₀*c
  b₁ := Ω.b₁*c
  u₀ := Ω.u₀*Real.sqrt c
  u₁ := Ω.u₁*Real.sqrt c
  ha := mul_lt_mul_of_pos_right Ω.ha hc
  hb := mul_lt_mul_of_pos_right Ω.hb hc
  hu := mul_lt_mul_of_pos_right Ω.hu (Real.sqrt_pos.mpr hc)

/-- Pull back by the inverse homothety on the vector coordinates. -/
def rescale (φ : Plane → ℝ) (c : ℝ) (x : Plane) : ℝ := φ ((Real.sqrt c)⁻¹ • x)

variable {φ : Plane → ℝ} {c R : ℝ}

theorem rescale_nonneg (c : ℝ) (hf : ∀ x, 0 ≤ φ x) : ∀ x, 0 ≤ rescale φ c x :=
  fun _ => hf _

theorem rescale_hit (hc : 0 < c) (φ : Plane → ℝ) (x : Plane) :
    rescale φ c (Real.sqrt c • x) = φ x := by
  rw [rescale,inv_smul_smul₀ (Real.sqrt_pos.mpr hc).ne']

theorem rescale_ne (hc : 0 < c) (hf : φ ≠ 0) : rescale φ c ≠ 0 := by
  intro he
  apply hf
  funext x
  rw [← rescale_hit hc φ x,he]
  rfl

theorem rescale_smooth (c : ℝ) (hf : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (rescale φ c) :=
  hf.comp (show ContDiff ℝ ∞ (fun x : Plane => (Real.sqrt c)⁻¹ • x) by fun_prop)

theorem rescale_compact (hc : 0 < c) (hf : HasCompactSupport φ) :
    HasCompactSupport (rescale φ c) := by
  have hK : IsCompact (tsupport φ) := hf
  refine HasCompactSupport.intro (hK.image
    (show Continuous (fun x : Plane => Real.sqrt c • x) by fun_prop))
    (fun x hx => ?_)
  by_contra hn
  exact hx ⟨(Real.sqrt c)⁻¹ • x,subset_tsupport φ hn,
    smul_inv_smul₀ (Real.sqrt_pos.mpr hc).ne' x⟩

theorem scaledSide_eq (c : ℝ) (hr : 0 < R) : scaledSide c R = c * side R := by
  have he (r : ℝ) : R * R^r = R^(1+r) := by rw [Real.rpow_add hr, Real.rpow_one]
  rw [scaledSide,PartnerScale.h,side,mul_left_comm R,he]
  norm_num

theorem scaledWidth_eq (hc : 0 < c) (hr : 0 < R) :
    scaledWidth c R = Real.sqrt c * width R := by
  rw [scaledWidth,Real.sqrt_mul hc.le,mul_left_comm R,PartnerScale.h,width,
    Real.sqrt_eq_rpow (R^(-(6/7):ℝ)),← Real.rpow_mul hr.le]
  have he (r : ℝ) : R * R^r = R^(1+r) := by rw [Real.rpow_add hr, Real.rpow_one]
  rw [he]
  norm_num

theorem rescale_sample (hc : 0 < c) (hr : 0 < R) (φ : Plane → ℝ) (ρ : Parity)
    (v : Vec) : sample (rescale φ c) ρ (width R) v = sample φ ρ (scaledWidth c R) v := by
  have he : (Real.sqrt c)⁻¹ • point (width R) v = point (scaledWidth c R) v := by
    rw [scaledWidth_eq hc hr]
    ext <;> simp [point,div_eq_mul_inv] <;> ring
  simp only [sample,rescale,he]

def scaledDiag (x y c R : ℝ) : Finset ℤ :=
  progression (R+x*scaledSide c R) (R+y*scaledSide c R) 2 0

/-- The same parity and primitivity conditions in the original box,
using the physical scales R h and R √h. -/
def scaledBlocks (Ω : Rect) (c R : ℝ) : Finset CriticalDensity.Block :=
  (((scaledDiag Ω.a₀ Ω.a₁ c R ×ˢ scaledDiag Ω.b₀ Ω.b₁ c R) ×ˢ
    progression (Ω.u₀*scaledWidth c R) (Ω.u₁*scaledWidth c R) 2 1)).filter
      fun C => (C.1.1.natAbs.gcd C.1.2.natAbs).Coprime C.2.natAbs

theorem dilate_blocks (Ω : Rect) (hc : 0 < c) (hr : 0 < R) :
    (dilate Ω c hc).blocks R = scaledBlocks Ω c R := by
  simp only [Rect.blocks,Rect.pairs,PartnerSieve.diag,dilate,scaledBlocks,scaledDiag,scaledSide_eq c hr,
    scaledWidth_eq hc hr,mul_assoc]

/-- The normalization h = P^(-2/7) at R = (2P)^(1/3). -/
theorem manuscript_h {P : ℝ} (hp : 0 < P) :
    (2:ℝ)^(2/7:ℝ) * PartnerScale.h ((2*P)^(1/3:ℝ)) = P^(-(2/7):ℝ) := by
  rw [PartnerScale.h, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ 2*P),
    show (1/3:ℝ) * -(6/7) = -(2/7) by norm_num,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le, ← mul_assoc,
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2),add_neg_cancel,Real.rpow_zero,one_mul]

end GrossCrossings.Directional.FullDFT
