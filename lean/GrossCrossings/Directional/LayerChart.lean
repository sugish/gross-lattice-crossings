import GrossCrossings.Directional.MarkedArea
import GrossCrossings.Directional.MarkedRay
import GrossCrossings.Directional.MarkedRegion

/-!
# The two paired multiples at level 4ℓ

In a centered chart the two multiples are t and 2ℓ−t, up to signs.
This file connects the simultaneous minimum, the ratio, and the two
normalized chart integrals. Identifying the chart measure with the
prime limit is a separate equidistribution argument.
-/

open Real MeasureTheory

namespace GrossCrossings.Directional.LayerChart

open MarkedRay MarkedRegion

variable {L t x y : ℝ}

/-- Both classes have their horizontal minima on the same circular region. -/
theorem pair_iff (ht : 0 < t) (htL : t < L) (hx : |x| ≤ 1/2) :
    (Shortest (4*L) x y t ∧ Shortest (4*L) x y (2*L-t)) ↔
      |x| * (2 * ((2*L-t)/(4*L)) - |x|) ≤ y^2 := by
  have hL : 0 < L := ht.trans htL
  have hN : 0 < 4*L := by positivity
  have h₀ : 1/4 ≤ (2*L-t)/(4*L) := (le_div_iff₀ hN).mpr (by linarith)
  have h₁ : (2*L-t)/(4*L) ≤ 1/2 := (div_le_iff₀ hN).mpr (by linarith)
  rw [← shortest_max_iff ht (show 0 < 2*L-t by linarith),
    max_eq_right (show t ≤ 2*L-t by linarith), shortest_iff_shifts hN]
  exact all_shifts_iff h₀ h₁ hx

/-- The ratio of the actual two least values in the chart. -/
theorem ratio {s u : ℝ} (ht : 0 < t) (htL : t < L) (hx : |x| ≤ 1/2)
    (hy : |x| * (2 * ((2*L-t)/(4*L)) - |x|) ≤ y^2)
    (hs : Minimum (4*L) x y t s) (hu : Minimum (4*L) x y (2*L-t) u) :
    max s u / min s u = ((2*L-t)/t)^2 := by
  have ht' : 0 < 2*L-t := by linarith
  have h := (shortest_max_iff ht ht').mpr ((pair_iff ht htL hx).mpr hy)
  rw [minima_ratio ht ht' h hs hu, max_eq_right (show t ≤ 2*L-t by linarith),
      min_eq_left (show t ≤ 2*L-t by linarith), div_pow]

/-- Two chart areas divided by the volume π J₂(4ℓ)/6 = 2π(ℓ²−1)
for an odd prime ℓ. The formula for the integral holds for any real L>1. -/
noncomputable def weight (L t : ℝ) : ℝ :=
  (2 * (2 * (∫ u : ℝ in (0 : ℝ)..(1/2),
    1 / √(u * (2 * ((2*L-t)/(4*L)) - u))))) / (2 * π * (L^2-1))

theorem weight_eq (ht : 0 < t) (htL : t < L) :
    weight L t = 4 * arcsin √(L/(2*L-t)) / (π * (L^2-1)) := by
  have hL := ht.trans htL
  have hN : 0 < 4*L := by positivity
  have h₀ : 1/4 ≤ (2*L-t)/(4*L) := (le_div_iff₀ hN).mpr (by linarith)
  have h₁ : 1 / (4*((2*L-t)/(4*L))) = L/(2*L-t) := by
    have ht' : 0 < 2*L-t := by linarith
    field_simp
  unfold weight
  rw [area_eq h₀, h₁, mul_assoc 2 π, ← div_div]
  ring

theorem level_ten :
    weight 5 1 = arcsin √(5/9) / (6*π) ∧
    weight 5 3 = arcsin √(5/7) / (6*π) := by
  rw [weight_eq (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 5),
      weight_eq (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) < 5)]
  constructor <;> ring_nf

end GrossCrossings.Directional.LayerChart
