import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Exponents for the thin strip

This certificate checks the arithmetic of the proposed powers, the
absorption of the cubic logarithm, and the ranges of the sieve inputs.
The analytic estimates and the lower bound for the sieve integral are
separate arguments.
-/

open Filter
open scoped Topology

namespace GrossCrossings.Directional.StripPower
noncomputable section

/-- Exponent of the Type I error factor before subpower losses. -/
def typeIExponent (t a : ℝ) : ℝ :=
  -1 / 4 + max t (a + t - 1 / 2) + max 0 (a + 3 * t - 1) / 2

/-- Here t controls the width. The sieve uses the triple (γ, θ, ν)
with Type II upper endpoint β. -/
structure Certificate (t θ ν β γ : ℝ) : Prop where
  width : 1 / 6 < t ∧ t < 3 / 16
  displacement : 5832 / 10000 < 3 / 4 - t ∧ 3 / 4 - t < 7 / 12
  boundary : (3 : ℝ) / 4 - 1668 / 10000 = 5832 / 10000 ∧
    (7 : ℝ) / 12 - 5832 / 10000 = 1 / 7500
  total : 9578 / 10000 < 13 / 8 - 4 * t ∧ 13 / 8 - 4 * t < 23 / 24
  mass : ∀ P : ℝ, 0 < P →
    P ^ (1 - t) * P ^ (1 / 8 : ℝ) * P ^ (1 / 2 - 2 * t) * P ^ (-t) =
      P ^ (13 / 8 - 4 * t)
  collision : 0 < 3 * t - 1 / 2 ∧ 3 * t - 1 / 2 < 1 / 2500
  absorption : Tendsto (fun P : ℝ => Real.log P ^ (3 : ℝ) / P ^ (3 * t - 1 / 2))
    atTop (𝓝 0)
  typeI : γ < 5 / 6 - 5 * t / 3
  typeI_uniform : ∀ a : ℝ, a ≤ γ → typeIExponent t a < -(31 / 2000)
  endpoint : θ + ν = β
  typeII : ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, θ - δ ≤ a → a ≤ β + δ →
    4 * t - 5 / 8 + δ < a ∧ a < 1 / 2 - 2 * t - δ
  small_blocks : 0 < θ ∧ θ < ν ∧ 2 * θ < β
  support : 1 / 2 + θ < γ
  block_count : 1 / 7 < β ∧ β < 1 / 6
  fragmentation : β < (1 - γ) / 2 ∧ (1 - β) / 2 < 1 - γ

/-- The open range is exact for this choice of sieve parameters. In
particular, at the right endpoint the Type II upper bound equals β.
The enlargement margin may depend on t. -/
theorem strip_powers (t : ℝ) :
    Certificate t (4225 / 100000) (12415 / 100000) (1664 / 10000) (545 / 1000) ↔
      1 / 6 < t ∧ t < 1668 / 10000 := by
  constructor
  · intro hc
    obtain ⟨δ, hδ, hab⟩ := hc.typeII
    have hb := (hab (1664 / 10000) (by linarith) (by linarith)).2
    exact ⟨hc.width.1, by linarith⟩
  rintro ⟨ht, hu⟩
  constructor
  · constructor <;> linarith
  · constructor <;> linarith
  · constructor <;> linarith
  · constructor <;> linarith
  · intro P hP
    rw [← Real.rpow_add hP, ← Real.rpow_add hP, ← Real.rpow_add hP]
    congr 1
    linarith
  · constructor <;> linarith
  · exact (isLittleO_log_rpow_rpow_atTop 3
      (show 0 < 3 * t - 1 / 2 by linarith)).tendsto_div_nhds_zero
  · linarith
  · intro a ha
    unfold typeIExponent
    have hm : max t (a + t - 1 / 2) ≤ 545 / 1000 + t - 1 / 2 :=
      max_le (by linarith) (by linarith)
    have hn : max 0 (a + 3 * t - 1) ≤ 545 / 1000 + 3 * t - 1 :=
      max_le (by linarith) (by linarith)
    linarith
  · linarith
  · refine ⟨(1668 / 10000 - t) / 4, by linarith, ?_⟩
    intro a h₁ h₂
    constructor <;> linarith
  · refine ⟨?_, ?_, ?_⟩ <;> linarith
  · linarith
  · constructor <;> linarith
  · constructor <;> linarith

end
end GrossCrossings.Directional.StripPower
