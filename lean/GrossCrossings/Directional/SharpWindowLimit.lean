import GrossCrossings.Directional.SharpWindowBracket
import GrossCrossings.Directional.SharpWindowRows
import Mathlib.Tactic.Positivity

/-!
# Passing from the fixed smooth estimates to sharp relative error

The two smooth functions depend only on a,b and the requested accuracy.
There is no uniform estimate over a variable family of smooth functions.
-/

namespace GrossCrossings.Directional.SharpWindow

open Set MeasureTheory Filter Finset
open scoped Topology
noncomputable section

variable {ι : Type*}


variable {α : Type*} {L : Filter α} {a b : ℝ} (S : α → Rows ι)

def UniformScale (L : Filter α) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ y in L, ∀ i ∈ (S y).labels, |(S y).scale i - 1| ≤ ε

def SmoothEstimate (L : Filter α) : Prop :=
  ∀ f : ℝ → ℝ, Good f →
    Tendsto (fun y => (S y).error f / (S y).mass) L (𝓝 0)

theorem sharp_limit (ha : 0 < a) (hab : a < b)
    (hp : ∀ᶠ y in L, 0 < (S y).mass) (hs : UniformScale S L) (he : SmoothEstimate S L) :
    Tendsto (fun y => (S y).sharpError a b / (S y).sharpMass a b) L (𝓝 0) := by
  have hb := ha.trans hab
  have hd := sub_pos.mpr hab
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let η := min (a/4) (min ((b-a)/8) (ε*(b-a)/32))
  have hη : 0 < η := by unfold η; positivity
  have h₁ : 2*η < a := by
    have : η ≤ a/4 := min_le_left _ _
    linarith
  have h₂ : 4*η < b-a := by
    have : η ≤ (b-a)/8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h₃ : 8*η < ε*((b-a)/2) := by
    have : η ≤ ε*(b-a)/32 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [mul_pos hε hd]
  obtain ⟨f,g,hf,hg,hfg⟩ := exists_tests ha hab hη h₁ h₂
  filter_upwards [hp, hs (η/b) (by positivity), hs (1/2) (by norm_num),
    (he f hf).eventually (gt_mem_nhds hη), (he g hg).eventually (gt_mem_nhds hη)]
    with y hy hy₁ hy₂ hfy hgy
  have hsc : ∀ i ∈ (S y).labels, 1/2 ≤ (S y).scale i := by
    intro i hi
    linarith [(abs_le.mp (hy₂ i hi)).1]
  have hm := (S y).sharpMass_lower hab hsc
  have hpos : 0 < (S y).sharpMass a b := lt_of_lt_of_le (by positivity) hm
  have hcmp := (S y).comparison hf.2.1 hg.2.1 (fun i hi => hfg _ (hy₁ i hi))
  have hfe : (S y).error f < η*(S y).mass := (div_lt_iff₀ hy).mp hfy
  have hge : (S y).error g < η*(S y).mass := (div_lt_iff₀ hy).mp hgy
  change dist ((S y).sharpError a b / (S y).sharpMass a b) 0 < ε
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg ((S y).sharpError_nonneg a b) hpos.le), div_lt_iff₀ hpos]
  linarith only [hcmp, hfe, hge, mul_lt_mul_of_pos_right h₃ hy,
    mul_le_mul_of_nonneg_left hm hε.le]

/-- Uniform inversion at one, for the observed determinant ratio D/R². -/
theorem reciprocal_error {r ε : ℝ} (hε : 0 < ε) (hr : |r - 1| ≤ min (1/2) (ε/2)) :
    |r⁻¹-1| ≤ ε := by
  obtain ⟨ha,hb⟩ := le_min_iff.mp hr
  have hlo := (abs_le.mp ha).1
  have hpos : 0 < r := by linarith
  rw [show r⁻¹-1 = (1-r)/r by rw [sub_div, one_div, div_self hpos.ne'],
    abs_div, abs_of_pos hpos, abs_sub_comm, div_le_iff₀ hpos]
  linarith [mul_le_mul_of_nonneg_left hlo hε.le]

end
end GrossCrossings.Directional.SharpWindow
