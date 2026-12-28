import GrossCrossings.Directional.FullDFTDilate

/-!
# Equality of the critical laws after a fixed dilation

All quantities on the physical side are defined using R h and R √h.
The identities preserve every source row and every target multiplicity,
with no asymptotic errors or changes of the observation window.
-/

noncomputable section

namespace GrossCrossings.Directional.FullDFT

open Filter Finset PartnerSieve
open CriticalDensity (detAbs)
open PartnerScale (probability)
open PartnerIncidence (K)
open scoped Topology

def scaledSupport (Ω : Rect) (c R : ℝ) : Finset ℕ := (scaledBlocks Ω c R).image detAbs

def scaledMult (Ω : Rect) (c R : ℝ) (D : ℕ) : ℕ :=
  ((scaledBlocks Ω c R).filter fun x => detAbs x = D).card

def scaledIntrinsic (Ω : Rect) (φ : Plane → ℝ) (ρ : Parity) (c R : ℝ)
    {D : ℕ} [NeZero D] (j : ZMod D) : ℂ :=
  (∑ b ∈ SourceMass.fibre (scaledBlocks Ω c R) D, ∑' v : Vec,
    (sample φ ρ (scaledWidth c R) v : ℂ) *
      ZMod.stdAddChar (CriticalEnergy.phase D (pack (b,v)).form * j)) / D

def scaledWeight (Ω : Rect) (φ : Plane → ℝ) (ρ : Parity) (c R : ℝ) (D j : ℕ) : ℝ :=
  if h : D = 0 then 0 else
    letI : NeZero D := ⟨h⟩
    if IsUnit (j : ZMod D) then
      (D:ℝ) * ‖scaledIntrinsic Ω φ ρ c R (j : ZMod D)‖^2 else 0

def scaledProbability (Ω : Rect) (φ : Plane → ℝ) (ρ : Parity) (c R a b X : ℝ) : ℝ :=
  probability (scaledSupport Ω c R)
    (K (scaledSupport Ω c R) (scaledMult Ω c R) a b X)
    (scaledWeight Ω φ ρ c R)

variable {c R : ℝ} (Ω : Rect) (φ : Plane → ℝ) (ρ : Parity)

theorem dilate_support (hc : 0 < c) (hr : 0 < R) :
    (dilate Ω c hc).support R = scaledSupport Ω c R := by
  rw [Rect.support,dilate_blocks Ω hc hr,scaledSupport]

theorem dilate_mult (hc : 0 < c) (hr : 0 < R) :
    (dilate Ω c hc).mult R = scaledMult Ω c R := by
  funext D
  rw [Rect.mult,dilate_blocks Ω hc hr,scaledMult]

theorem dilate_intrinsic (hc : 0 < c) (hr : 0 < R)
    {D : ℕ} [NeZero D] (j : ZMod D) :
    intrinsic (dilate Ω c hc) (rescale φ c) ρ R j = scaledIntrinsic Ω φ ρ c R j := by
  simp only [intrinsic,dilate_blocks Ω hc hr,rescale_sample hc hr,scaledIntrinsic]

theorem dilate_weight (hc : 0 < c) (hr : 0 < R) :
    intrinsicWeight (dilate Ω c hc) (rescale φ c) ρ R = scaledWeight Ω φ ρ c R := by
  funext D j
  by_cases hd : D = 0
  · simp only [intrinsicWeight,scaledWeight,dif_pos hd]
  let : NeZero D := ⟨hd⟩
  simp only [intrinsicWeight,scaledWeight,dif_neg hd,dilate_intrinsic Ω φ ρ hc hr]

theorem dilate_probability (hc : 0 < c) (hr : 0 < R) (a b X : ℝ) :
    probability ((dilate Ω c hc).support R)
      (K ((dilate Ω c hc).support R) ((dilate Ω c hc).mult R) a b X)
      (intrinsicWeight (dilate Ω c hc) (rescale φ c) ρ R) =
      scaledProbability Ω φ ρ c R a b X := by
  rw [dilate_support Ω hc hr,dilate_mult Ω hc hr,dilate_weight Ω φ ρ hc hr,
    scaledProbability]

/-- No growth or regularity assumption on the window is used to transport
a previously proved probability limit. -/
theorem tendsto_scaled (hc : 0 < c) {a b p : ℝ} {X : ℝ → ℝ}
    (h : Tendsto (fun R => probability ((dilate Ω c hc).support R)
      (K ((dilate Ω c hc).support R) ((dilate Ω c hc).mult R) a b (X R))
      (intrinsicWeight (dilate Ω c hc) (rescale φ c) ρ R)) atTop (𝓝 p)) :
    Tendsto (fun R => scaledProbability Ω φ ρ c R a b (X R)) atTop (𝓝 p) := by
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  exact dilate_probability Ω φ ρ hc hr a b (X R)

/-- The original parameter P also tends to infinity through the same law. -/
theorem tendsto_manuscript {a b p : ℝ} {X : ℝ → ℝ}
    (h : Tendsto (fun R => scaledProbability Ω φ ρ ((2:ℝ)^(2/7:ℝ)) R a b (X R))
      atTop (𝓝 p)) :
    Tendsto (fun P => scaledProbability Ω φ ρ ((2:ℝ)^(2/7:ℝ))
      ((2*P)^(1/3:ℝ)) a b (X ((2*P)^(1/3:ℝ)))) atTop (𝓝 p) := by
  have hp : Tendsto (fun P : ℝ => 2*P) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  exact h.comp ((tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).comp hp)

end GrossCrossings.Directional.FullDFT
