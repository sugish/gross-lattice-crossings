import GrossCrossings.Directional.ThreeSampling
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A necessary sample size for deterministic perfect scores

Section 5 of three-selection.md. If the perfect probability is asymptotic
to C * (x / κ)^2 * a for each fixed x > 0 and all atom weights are at
least c / p, then p * a tends to infinity. The finite sample may vary
with the index. No uniformity in x or independence of events is needed.
-/

namespace GrossCrossings.Directional.ThreeAtoms

open Filter Topology ThreeSampling

/-- A relative error strictly below one at just one scale already
forces a lower bound on the product of p and that scale. -/
theorem finite_obstruction {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (Y : Ω → ℕ) (M : ℕ)
    {p a c z B : ℝ} (hp : 0 < p) (ha : 0 < a) (hc : 0 < c) (hz : 0 < z)
    (hw : ∀ j, c / p ≤ w j) (hsmall : 2 * z * B ≤ c)
    (happrox : perfect w Y M / (z * a) ∈ Set.Ioo (0 : ℝ) 2) :
    B < p * a := by
  by_contra! hb
  have hs : z * a ≤ c / p / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ hp]
    calc
      _ = 2 * z * (p * a) := by ring
      _ ≤ 2 * z * B := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ c := hsmall
  have hq := mul_pos hz ha
  have hgap := perfect_relative (div_pos hc hp) hw Y M hq hs
  refine (not_lt_of_ge hgap) ((div_lt_iff₀ hq).mpr ?_)
  rw [one_mul]
  have hpos := (div_pos_iff_of_pos_right hq).mp happrox.1
  have hu := (div_lt_iff₀ hq).mp happrox.2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The scale is forced by pointwise perfect-score equivalents. Both
the finite population and the score function may change at every index. -/
theorem perfect_necessary {ι : Type*} {Ω : ι → Type*} [∀ i, Fintype (Ω i)] {l : Filter ι}
    {p a : ι → ℝ} {c C κ : ℝ} (w : ∀ i, Ω i → ℝ) (Y : ℝ → ∀ i, Ω i → ℕ) (M : ι → ℕ)
    (hc : 0 < c) (hC : 0 < C) (hκ : 0 < κ)
    (hp : ∀ᶠ i in l, 0 < p i) (ha : ∀ᶠ i in l, 0 < a i)
    (hw : ∀ᶠ i in l, ∀ j, c / p i ≤ w i j)
    (hperfect : ∀ x : ℝ, 0 < x →
      Tendsto (fun i => perfect (w i) (Y x i) (M i) / (C * (x / κ)^2 * a i)) l (𝓝 1)) :
    Tendsto (fun i => p i * a i) l atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  let L := max 1 B
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  let x := κ * Real.sqrt (c / (2 * C * L))
  have hx : 0 < x := by unfold x; positivity
  have hs : 2 * (C * (x / κ)^2) * L ≤ c := by
    unfold x
    rw [mul_div_cancel_left₀ _ hκ.ne', Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)
  have ht := (hperfect x hx).eventually
    (Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num))
  filter_upwards [hp, ha, hw, ht] with i hpi hai hwi hi
  exact (le_max_right 1 B).trans (finite_obstruction (Y x i) (M i) hpi hai hc
    (by positivity) hwi hs hi).le

end GrossCrossings.Directional.ThreeAtoms
