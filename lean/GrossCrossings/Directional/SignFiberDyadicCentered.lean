import GrossCrossings.Directional.SignFiberDyadicBlocks
import GrossCrossings.Directional.SignFiberDyadicRatio

/-!
# Adjacent ratios from an exact centering tilt

When the auxiliary mean is the requested integer and its variance diverges,
the two block masses follow from finite retilting and Chebyshev. No central
limit theorem or separate positivity hypothesis on the weights is needed.
-/

namespace GrossCrossings.Directional.SignFiberDyadicCentered

open Finset Filter SignFiberDyadicBand SignFiberDyadicBlocks SignFiberDyadicRatio
open SignFiberRetilt
open scoped Topology

/-- The ratio of the auxiliary weight to the dyadic weight determines the
inverse correction to the adjacent ratio in the dyadic law. -/
theorem centered_ratio {m k r : ℕ → ℕ} {v : ℕ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ)
    (hw : Tendsto (fun i => v i / 2^(r i-1)) atTop (𝓝 ρ))
    (ha : ∀ᶠ i in atTop, A univ (N (m i)) (v i) = (k i : ℝ))
    (hV : Tendsto (fun i => V univ (N (m i)) (v i)) atTop atTop) :
    Tendsto (fun i => tilted (m i) (r i) (k i + 1) / tilted (m i) (r i) (k i))
      atTop (𝓝 (1 / ρ)) := by
  let σ := fun i => Real.sqrt (V univ (N (m i)) (v i))
  let n := fun i => ⌊σ i⌋₊
  have hs : Tendsto σ atTop atTop := Real.tendsto_sqrt_atTop.comp hV
  have hn : Tendsto n atTop atTop := tendsto_nat_floor_atTop.comp hs
  have hn' : Tendsto (fun i => 10 * n i) atTop atTop :=
    tendsto_atTop_mono (fun i => by omega) hn
  have hv : ∀ᶠ i in atTop, 0 < v i := by
    filter_upwards [hw.eventually (lt_mem_nhds hρ)] with i hi
    simpa only [zero_mul] using
      (lt_div_iff₀ (by positivity : 0 < (2:ℝ)^(r i-1))).mp hi
  apply original_ratio_of_blocks hv hρ hw massFloor_pos hn'
  filter_upwards [ha, hv, hs.eventually (eventually_ge_atTop 4000),
    hV.eventually (eventually_ge_atTop 0)] with i hai hvi hsi hVi
  have he : V univ (N (m i)) (v i) = σ i ^ 2 := (Real.sq_sqrt hVi).symm
  apply blocks (N_pos _) hvi hai he hsi (Nat.floor_le (Real.sqrt_nonneg _))
  change σ i ≤ 101 / 100 * (⌊σ i⌋₊ : ℝ)
  linarith only [Nat.lt_floor_add_one (σ i), hsi]

end GrossCrossings.Directional.SignFiberDyadicCentered
