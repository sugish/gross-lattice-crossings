import GrossCrossings.Directional.SharpWindowGrid

/-!
# Transfer theorem for the arithmetic partner grids

The two inputs are uniform proximity of D/R² to one and the smooth
grid estimate for each fixed test with its own mean. Both hypotheses
refer to the given grids, with no moving smooth tests.
-/

namespace GrossCrossings.Directional.SharpWindow.Grid

open Filter MeasureTheory Finset
open scoped Topology
noncomputable section

variable {α : Type*} {𝓕 : Filter α} {a b : ℝ}

def smoothMass (G : Grid) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ G.sources, G.W i * ((∫ x : ℝ, f x)*(G.delta * G.total i.1))

def smoothError (G : Grid) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ G.sources, G.W i *
    |G.smoothed i f - (∫ x : ℝ, f x)*(G.delta * G.total i.1)|

theorem smoothMass_eq (G : Grid) (f : ℝ → ℝ) :
    G.smoothMass f = (∫ x : ℝ, f x)*G.rows.mass := by
  rw [smoothMass, Rows.mass, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm]
  rfl

variable (G : α → Grid)

def Close (𝓕 : Filter α) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓕, ∀ i ∈ (G y).sources, |(i.1:ℝ)/(G y).R^2 - 1| ≤ ε

def Smooth (𝓕 : Filter α) : Prop :=
  ∀ f : ℝ → ℝ, Good f →
    (∀ᶠ y in 𝓕, 0 < (G y).smoothMass f) ∧
    Tendsto (fun y => (G y).smoothError f / (G y).smoothMass f) 𝓕 (𝓝 0)

theorem uniformScale (h : Close G 𝓕) : UniformScale (fun y => (G y).rows) 𝓕 := by
  intro ε hε
  filter_upwards [h (min (1/2) (ε/2)) (by positivity)] with y hy
  intro i hi
  have hh := reciprocal_error hε (hy i hi)
  rw [inv_div] at hh
  exact hh

theorem smoothEstimate (h : Smooth G 𝓕) : SmoothEstimate (fun y => (G y).rows) 𝓕 := by
  intro f hf
  obtain ⟨hp, ht⟩ := h f hf
  have hu := ht.mul_const (∫ x : ℝ, f x)
  rw [zero_mul] at hu
  refine hu.congr' ?_
  filter_upwards [hp] with y hy
  rw [smoothMass_eq] at hy
  have hn := left_ne_zero_of_mul hy.ne'
  change ((G y).smoothError f / (G y).smoothMass f) * (∫ x : ℝ, f x) =
    (G y).smoothError f / (G y).rows.mass
  have hm := right_ne_zero_of_mul hy.ne'
  rw [smoothMass_eq]
  field_simp

theorem mass_pos (h : Smooth G 𝓕) :
    ∀ᶠ y in 𝓕, 0 < (G y).rows.mass := by
  obtain ⟨f, _, hf, _, _⟩ := exists_tests (a := 2) (b := 8) (η := 1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [(h f hf).1] with y hy
  rw [smoothMass_eq] at hy
  exact pos_of_mul_pos_right hy (integral_nonneg hf.2.2.2.1)

theorem denominator_pos (hab : a < b) (hc : Close G 𝓕) (h : Smooth G 𝓕) :
    ∀ᶠ y in 𝓕, 0 < (G y).denominator a b := by
  filter_upwards [mass_pos G h, uniformScale G hc (1/2) (by norm_num)] with y hp hs
  have hd : 0 < (b-a)/2 := by linarith
  rw [← denominator_eq]
  exact (mul_pos hd hp).trans_le ((G y).rows.sharpMass_lower hab (fun i hi => by
    linarith [(abs_le.mp (hs i hi)).1]))

/-- Above the transition, every fixed smooth test has negligible
relative error. This transfers that conclusion to the raw integer
counts with the moving half-open window, for each fixed 0 < a < b. -/
theorem relativeError_tendsto (ha : 0 < a) (hab : a < b) (hc : Close G 𝓕) (h : Smooth G 𝓕) :
    Tendsto (fun y => (G y).relativeError a b) 𝓕 (𝓝 0) := by
  simp_rw [relativeError_eq]
  exact sharp_limit (fun y => (G y).rows) ha hab (mass_pos G h)
    (uniformScale G hc) (smoothEstimate G h)

end
end GrossCrossings.Directional.SharpWindow.Grid
