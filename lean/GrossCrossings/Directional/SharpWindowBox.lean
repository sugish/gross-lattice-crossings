import GrossCrossings.Directional.SharpWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Determinant control for the sharp partner window

The absolute form of the box inequalities is sufficient. After dividing
by R² the bound is independent of R, so any shrinking h is allowed.
The final corollary uses R → ∞ and a power upper bound to obtain h → 0.
-/

namespace GrossCrossings.Directional.SharpWindow.Grid

open Filter
open scoped Topology
noncomputable section

/-- An explicit relative bound with no restriction on the aspect ratio. -/
theorem determinant_box_error {a b u R C h : ℝ} (hR : 0 < R) (hh : 0 ≤ h)
    (ha : |a-R| ≤ C*R*h) (hb : |b-R| ≤ C*R*h) (hu : |u| ≤ C*R*Real.sqrt h) :
    |(a*b-u^2)/R^2 - 1| ≤ 2*C*h + C^2*(h^2+h) := by
  have hR2 := pow_pos hR 2
  have hprod : |(a-R)*(b-R)| ≤ (C*R*h)^2 := by
    rw [abs_mul, sq]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hu2 : |u^2| ≤ (C*R)^2*h := by
    rw [abs_pow]
    calc
      _ ≤ (C*R*Real.sqrt h)^2 := by
        rw [sq, sq]
        exact mul_le_mul hu hu (abs_nonneg _) ((abs_nonneg _).trans hu)
      _ = _ := by rw [mul_pow, Real.sq_sqrt hh]
  have hlin : |R*((a-R)+(b-R))| ≤ R*(C*R*h+C*R*h) := by
    rw [abs_mul, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ha hb)) hR.le
  rw [div_sub_one hR2.ne', abs_div, abs_of_pos hR2, div_le_iff₀ hR2]
  calc
    _ = |R*((a-R)+(b-R))+(a-R)*(b-R)-u^2| := by ring_nf
    _ ≤ |R*((a-R)+(b-R))| + |(a-R)*(b-R)| + |u^2| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ R*(C*R*h+C*R*h)+(C*R*h)^2+(C*R)^2*h :=
      add_le_add (add_le_add hlin hprod) hu2
    _ = _ := by ring

/-- One realizing block per source suffices, independently of multiplicity. -/
def InBox (G : Grid) (C h : ℝ) : Prop :=
  0 ≤ h ∧ ∀ i ∈ G.sources, ∃ a b u : ℝ, (i.1:ℝ) = a*b-u^2 ∧
    |a-G.R| ≤ C*G.R*h ∧ |b-G.R| ≤ C*G.R*h ∧ |u| ≤ C*G.R*Real.sqrt h

variable {α : Type*} {𝓕 : Filter α} {a b C : ℝ} {h : α → ℝ}
variable (G : α → Grid)

theorem close_of_box (hh : Tendsto h 𝓕 (𝓝 0))
    (hbox : ∀ᶠ y in 𝓕, (G y).InBox C (h y)) : Close G 𝓕 := by
  have ht : Tendsto (fun y => 2*C*h y+C^2*(h y^2+h y)) 𝓕 (𝓝 0) := by
    simpa using (hh.const_mul (2*C)).add (((hh.pow 2).add hh).const_mul (C^2))
  intro ε hε
  filter_upwards [hbox, ht.eventually (gt_mem_nhds hε)] with y hy hbound
  intro i hi
  obtain ⟨x,z,u,he,hx,hz,hu⟩ := hy.2 i hi
  rw [he]
  exact (determinant_box_error (G y).R_pos hy.1 hx hz hu).trans (le_of_lt hbound)

theorem relativeError_of_box (ha : 0 < a) (hab : a < b)
    (hh : Tendsto h 𝓕 (𝓝 0)) (hbox : ∀ᶠ y in 𝓕, (G y).InBox C (h y))
    (hs : Smooth G 𝓕) :
    Tendsto (fun y => (G y).relativeError a b) 𝓕 (𝓝 0) :=
  relativeError_tendsto G ha hab (close_of_box G hh hbox) hs

/-- Apply the sharp-window theorem with h = R^(-β), including β = 6/7. -/
theorem relativeError_of_power_box (ha : 0 < a) (hab : a < b)
    {β : ℝ} (hβ : 0 < β) (hR : Tendsto (fun y => (G y).R) 𝓕 atTop)
    (hbox : ∀ᶠ y in 𝓕, (G y).InBox C ((G y).R ^ (-β)))
    (hs : Smooth G 𝓕) :
    Tendsto (fun y => (G y).relativeError a b) 𝓕 (𝓝 0) :=
  relativeError_of_box G ha hab ((tendsto_rpow_neg_atTop hβ).comp hR) hbox hs

/-- A fixed multiple of the power scale also suffices as an upper bound.
In particular, the comparison h ≍ R^(-6/7) need not be an equality. -/
theorem relativeError_of_bounded_power_box (ha : 0 < a) (hab : a < b)
    {β K : ℝ} (hβ : 0 < β) (hR : Tendsto (fun y => (G y).R) 𝓕 atTop)
    (hbox : ∀ᶠ y in 𝓕, (G y).InBox C (h y))
    (hh : ∀ᶠ y in 𝓕, h y ≤ K * (G y).R ^ (-β))
    (hs : Smooth G 𝓕) :
    Tendsto (fun y => (G y).relativeError a b) 𝓕 (𝓝 0) := by
  have hu := ((tendsto_rpow_neg_atTop hβ).comp hR).const_mul K
  rw [mul_zero] at hu
  have h₀ : ∀ᶠ y in 𝓕, 0 ≤ h y := hbox.mono (fun _ hy => hy.1)
  exact relativeError_of_box G ha hab (squeeze_zero' h₀ hh hu) hbox hs

end
end GrossCrossings.Directional.SharpWindow.Grid
