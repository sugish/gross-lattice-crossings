import GrossCrossings.Directional.SignFiberDyadicBridge

/-!
# Recentring the adjacent ratio by a second tilt

The auxiliary weight need not be dyadic. A window central after reweighting
can lie far from the original center. The ratio of the two weights is the
only correction in the adjacent ratio.
-/

namespace GrossCrossings.Directional.SignFiberDyadicRatio

open Finset Filter SignFiberDyadicTilt SignFiberDyadicBand
open SignFiberDyadicLocal SignFiberDyadicBridge
open scoped Topology

/-- Cancel the common untilted law. Outside the support both sides vanish. -/
theorem rescale {ι : Type*} [DecidableEq ι] {I : Finset ι} {A : ι → ℝ}
    {v w : ℝ} (hA : ∀ i ∈ I, 0 < A i) (hv : 0 < v) (hw : 0 < w) (k : ℕ) :
    q I A v (k+1) / q I A v k / (v / w) = q I A w (k+1) / q I A w k := by
  by_cases hk : k ≤ I.card
  · have h := (adjacent hA hw hk).symm.trans (adjacent hA hv hk)
    rw [div_div_eq_mul_div, ← div_mul_eq_mul_div, ← h, div_mul_cancel₀ _ hw.ne']
  · have hkv : q I A v k = 0 := law_zero _ (lt_of_not_ge hk)
    have hkw : q I A w k = 0 := law_zero _ (lt_of_not_ge hk)
    rw [hkv, hkw, div_zero, div_zero, zero_div]

variable {m k r n : ℕ → ℕ} {v : ℕ → ℝ} {c ρ : ℝ}

/-- The auxiliary ratio tends to one if the index is bracketed by blocks of
positive mass in the auxiliary law. -/
theorem auxiliary_ratio (hv : ∀ᶠ i in atTop, 0 < v i) (hc : 0 < c)
    (hn : Tendsto n atTop atTop)
    (hb : ∀ᶠ i in atTop, Blocks (q univ (N (m i)) (v i)) (k i) (n i) c) :
    Tendsto (fun i => q univ (N (m i)) (v i) (k i + 1) /
      q univ (N (m i)) (v i) (k i)) atTop (𝓝 1) := by
  apply ratio_tendsto (Q := fun i => q univ (N (m i)) (v i)) (K := k) hc hn
  filter_upwards [hb, hv] with i hi hvi
  obtain ⟨hq, ho, hm⟩ := q_props (I := univ) (N := N (m i))
    (fun j hj => (N_pos _ j hj).le) hvi
  exact ⟨hq, ho, hm, hi⟩

/-- Transfer any estimate giving an auxiliary ratio tending to one. -/
theorem original_ratio (hv : ∀ᶠ i in atTop, 0 < v i) (hρ : 0 < ρ)
    (hw : Tendsto (fun i => v i / 2^(r i-1)) atTop (𝓝 ρ))
    (hq : Tendsto (fun i => q univ (N (m i)) (v i) (k i + 1) /
      q univ (N (m i)) (v i) (k i)) atTop (𝓝 1)) :
    Tendsto (fun i => tilted (m i) (r i) (k i + 1) / tilted (m i) (r i) (k i))
      atTop (𝓝 (1 / ρ)) := by
  refine (hq.div hw hρ.ne').congr' ?_
  filter_upwards [hv] with i hi
  exact rescale (N_pos (m i)) hi (by positivity : 0 < (2:ℝ)^(r i-1)) (k i)

/-- It is enough to bound the two blocks under the auxiliary tilt. -/
theorem original_ratio_of_blocks (hv : ∀ᶠ i in atTop, 0 < v i) (hρ : 0 < ρ)
    (hw : Tendsto (fun i => v i / 2^(r i-1)) atTop (𝓝 ρ))
    (hc : 0 < c) (hn : Tendsto n atTop atTop)
    (hb : ∀ᶠ i in atTop, Blocks (q univ (N (m i)) (v i)) (k i) (n i) c) :
    Tendsto (fun i => tilted (m i) (r i) (k i + 1) / tilted (m i) (r i) (k i))
      atTop (𝓝 (1 / ρ)) :=
  original_ratio hv hρ hw (auxiliary_ratio hv hc hn hb)

end GrossCrossings.Directional.SignFiberDyadicRatio
