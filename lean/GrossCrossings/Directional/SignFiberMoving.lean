import GrossCrossings.Directional.SignFiberRadius
import GrossCrossings.Directional.SignFiberTransfer
import GrossCrossings.Directional.SignFiberSynthesis
import GrossCrossings.Directional.SignFiberOuter

/-!
# Two observed limits from displaced Haar rows and smooth discrepancies

The two tests are evaluated at the same cutoff in units of their own
radii. No approximation of an unsmoothed arithmetic average is assumed.
The quantifiers in SignFiberMovingLaw.Uniform permit a moving cutoff.
-/

namespace GrossCrossings.Directional.SignFiberMoving

open MeasureTheory Filter Topology Real Set SignFiberGridMoment SignFiberExperiment
  SignFiberTransfer SignFiberClipped SignFiberRadius SignFiberEdgeRatio

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {m r : ℕ}
  {μ ν : Measure Ω} {κ : Ω → Measure Ω} {E L U : Sample Ω m}
  {R C D : Set Ω} {a Q τ d e tail δ ε : ℝ}

def full (r : ℕ) (Q t : ℝ) : ℝ :=
  exp (2 * r * t) + exp (4 * t) * (Q * ((r : ℝ) / (r - 3 : ℝ)))

def part (r : ℕ) (Q a t : ℝ) : ℝ := exp (4 * t) * (Q * K r a)

/-- The measures are taken after determinant conditioning and before
retention. Only the displaced tests need Haar moment estimates. -/
structure Inputs (μ ν : Measure Ω) (κ : Ω → Measure Ω) (E L U : Sample Ω m)
    (R C D : Set Ω) (r : ℕ) (Q τ d e tail δ a : ℝ) : Prop where
  support : Support μ κ E L U R C D
  constant : Test μ ν κ (C.indicator (fun _ => (1 : ℝ))) e
  mass : ν.real Cᶜ + e ≤ δ
  small : δ < 1
  nonneg : 0 ≤ δ
  omitted : (∫ y in Cᶜ, weight (Y L) r y ∂ν) ≤ tail
  low : ∀ S ∈ ({Iic a, univ} : Set (Set ℝ)), Test μ ν κ (C.indicator (value L r S)) e
  high : ∀ S ∈ ({Iic a, univ} : Set (Set ℝ)), Test μ ν κ (D.indicator (value U r S)) e
  lowerH : full r Q (-τ) - d ≤ total ν (Y L) r
  upperH : total ν (Y U) r ≤ full r Q τ + d
  lowerB : part r Q a (-τ) - d ≤ truncated ν (Y L) (Z L) r a
  upperB : truncated ν (Y U) (Z U) r a ≤ part r Q a τ + d

def cost (r : ℕ) (Q τ d e tail δ : ℝ) : ℝ :=
  (d + loss r Q τ + e + tail + δ * (1 + 4 * Q)) / (1 - δ)

theorem compare [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ x, IsProbabilityMeasure (κ x)] (hr : 3 < r) (ha : 0 ≤ a) (hq : 0 ≤ Q)
    (ht : 0 ≤ τ) (hsmall : 2 * r * τ ≤ 1)
    (h : Inputs μ ν κ E L U R C D r Q τ d e tail δ a) :
    IsProbabilityMeasure (retained μ R) ∧
    |truncated (retained μ R) (Y E) (Z E) r a - Q * K r a| ≤ cost r Q τ d e tail δ ∧
    |total (retained μ R) (Y E) r - (1 + Q * ((r : ℝ) / (r - 3 : ℝ)))| ≤
      cost r Q τ d e tail δ := by
  have hl := movement hr ha hq (t := -τ) (by rw [abs_neg, abs_of_nonneg ht]) hsmall
  have hu := movement hr ha hq (t := τ) (abs_of_nonneg ht).le hsmall
  have hb : Bracket μ ν κ L U C D r (Iic a) (Q * K r a) (d + loss r Q τ) e := by
    refine ⟨h.low _ (by simp), h.high _ (by simp), ?_, ?_⟩
    · rw [integral_value_Iic]
      have hh := h.lowerB
      unfold part at hh
      linarith [(abs_le.mp hl.1).1]
    · rw [integral_value_Iic]
      have hh := h.upperB
      unfold part at hh
      linarith [(abs_le.mp hu.1).2]
  have hf : Bracket μ ν κ L U C D r univ (1 + Q * ((r : ℝ) / (r - 3 : ℝ)))
      (d + loss r Q τ) e := by
    refine ⟨h.low _ (by simp), h.high _ (by simp), ?_, ?_⟩
    · rw [value_univ]
      have hh := h.lowerH
      unfold full at hh
      unfold total at hh
      linarith [(abs_le.mp hl.2).1]
    · rw [value_univ]
      have hh := h.upperH
      unfold full at hh
      unfold total at hh
      linarith [(abs_le.mp hu.2).2]
  obtain ⟨hp,h₁,h₂⟩ := moments h.support h.constant h.mass h.small h.omitted hb hf
  obtain ⟨h₃,h₄⟩ := size hr ha hq
  have h₅ : |1 + Q * ((r : ℝ) / (r - 3 : ℝ))| ≤ 1 + 4 * Q :=
    (abs_add_le _ _).trans (add_le_add (by simp) h₄)
  have bd (x : ℝ) (hx : |x| ≤ 1 + 4 * Q) :
      (d + loss r Q τ + e + tail + δ * |x|) / (1 - δ) ≤ cost r Q τ d e tail δ :=
    div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx h.nonneg))
      (sub_nonneg.mpr h.small.le)
  exact ⟨hp,h₁.trans (bd _ (by linarith)),h₂.trans (bd _ h₅)⟩

end
end GrossCrossings.Directional.SignFiberMoving
