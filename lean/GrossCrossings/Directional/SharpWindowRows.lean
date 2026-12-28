import GrossCrossings.Directional.SharpWindowTest

/-!
# Weighted comparison on a finite set of labelled grids

A row represents a source numerator. Its evaluation functional need only
preserve order on compactly supported functions. In particular the list of partner points may depend on
the row and the cutoff parameter.
-/

namespace GrossCrossings.Directional.SharpWindow

open Set MeasureTheory Filter Finset
open scoped Topology
noncomputable section

variable {ι : Type*}


structure Rows (ι : Type*) where
  labels : Finset ι
  weight : ι → ℝ
  density : ι → ℝ
  scale : ι → ℝ
  eval : ι → (ℝ → ℝ) → ℝ
  weight_nonneg : ∀ i ∈ labels, 0 ≤ weight i
  density_nonneg : ∀ i ∈ labels, 0 ≤ density i
  eval_mono : ∀ i ∈ labels, ∀ {f g : ℝ → ℝ}, HasCompactSupport f →
    HasCompactSupport g → f ≤ g → eval i f ≤ eval i g

namespace Rows

variable (S : Rows ι)

def mass : ℝ := ∑ i ∈ S.labels, S.weight i * S.density i

def sharpMass (a b : ℝ) : ℝ :=
  ∑ i ∈ S.labels, S.weight i * ((b-a)*S.scale i*S.density i)

def error (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ S.labels, S.weight i * |S.eval i f - (∫ x : ℝ, f x)*S.density i|

def sharpError (a b : ℝ) : ℝ :=
  ∑ i ∈ S.labels, S.weight i *
    |S.eval i (cut a b (S.scale i)) - (b-a)*S.scale i*S.density i|

variable {a b η : ℝ} {f g : ℝ → ℝ}

theorem sharpMass_lower (hab : a < b) (hs : ∀ i ∈ S.labels, 1/2 ≤ S.scale i) :
    (b-a)/2 * S.mass ≤ S.sharpMass a b := by
  unfold mass sharpMass
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (S.weight_nonneg i hi)
  apply mul_le_mul_of_nonneg_right _ (S.density_nonneg i hi)
  linarith [mul_le_mul_of_nonneg_left (hs i hi) (sub_nonneg.mpr hab.le)]

theorem sharpError_nonneg (a b : ℝ) : 0 ≤ S.sharpError a b :=
  sum_nonneg fun i hi => mul_nonneg (S.weight_nonneg i hi) (abs_nonneg _)

theorem compact_cut (a b q : ℝ) : HasCompactSupport (cut a b q) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := a*q) (b := b*q))
  intro x hx
  exact Set.indicator_of_notMem (fun hy : x ∈ Set.Ioc (a*q) (b*q) => hx ⟨hy.1.le, hy.2⟩) _

theorem comparison (hf0 : HasCompactSupport f) (hg0 : HasCompactSupport g)
    (hs : ∀ i ∈ S.labels, f ≤ cut a b (S.scale i) ∧
    cut a b (S.scale i) ≤ g ∧
    (b-a)*S.scale i - 6*η ≤ (∫ x : ℝ, f x) ∧
    (∫ x : ℝ, g x) ≤ (b-a)*S.scale i + 6*η) :
    S.sharpError a b ≤ S.error f + S.error g + 6*η*S.mass := by
  unfold sharpError error mass
  rw [Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm (6*η), ← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (S.weight_nonneg i hi)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs i hi
  have hlo := S.eval_mono i hi hf0 (compact_cut _ _ _) h₁
  have hhi := S.eval_mono i hi (compact_cut _ _ _) hg0 h₂
  have hl := mul_le_mul_of_nonneg_right h₃ (S.density_nonneg i hi)
  have hu := mul_le_mul_of_nonneg_right h₄ (S.density_nonneg i hi)
  have hf := le_abs_self ((∫ x : ℝ, f x)*S.density i - S.eval i f)
  rw [abs_sub_comm] at hf
  have hg := le_abs_self (S.eval i g - (∫ x : ℝ, g x)*S.density i)
  rw [abs_le]
  constructor
  · linarith only [hlo, hl, hf,
      abs_nonneg (S.eval i g - (∫ x : ℝ, g x)*S.density i)]
  linarith only [hhi, hu, hg, abs_nonneg (S.eval i f - (∫ x : ℝ, f x)*S.density i)]

end Rows
end
end GrossCrossings.Directional.SharpWindow
