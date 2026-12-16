import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A central forbidden interval

With γ = θ and ν = 1 - 2θ, classify the possible lists with entries
at least ν and no subsum in [θ,1-θ]. Sublist refers to positions,
so repeated coordinates are permitted. The last calculation concerns
the rational expression only, not its use as an integral bound.
-/

namespace GrossCrossings.Directional.StripBalanced
noncomputable section

/-- A strict lower bound in the open triangle, including repeated entries. -/
theorem triangle_product {θ x y z : ℝ} (ht : θ ≤ 2 / 5)
    (hs : x + y + z = 1) (hx : x < θ) (hy : y < θ) (hz : z < θ) :
    (1 - 2 * θ) * θ ^ 2 < x * y * z := by
  have hp : 0 < θ := by linarith
  have hz' : 0 < z := by linarith
  have hu := mul_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)) hz'
  have hv := mul_pos (mul_pos hp (add_pos (sub_pos.mpr hx) (sub_pos.mpr hy)))
    (sub_pos.mpr hz)
  calc
    _ = (x + y + z - 2 * θ) * θ ^ 2 := by rw [hs]
    _ < (x + y + z - 2 * θ) * θ ^ 2 + ((θ - x) * (θ - y) * z +
        θ * ((θ - x) + (θ - y)) * (θ - z)) := lt_add_of_pos_right _ (add_pos hu hv)
    _ = _ := by ring

/-- If there were at least four coordinates, the first two and the
remaining ones would each have mass at least 2ν ≥ θ. Sorting is unnecessary. -/
theorem classify {θ : ℝ} (ht : 1 / 3 < θ) (hu : θ ≤ 2 / 5) (xs : List ℝ)
    (hl : 2 ≤ xs.length) (hs : xs.sum = 1)
    (hmin : ∀ x ∈ xs, 1 - 2 * θ ≤ x)
    (hgap : ∀ ys : List ℝ, ys.Sublist xs → ¬ (θ ≤ ys.sum ∧ ys.sum ≤ 1 - θ)) :
    (∃ x y : ℝ, xs = [x, y] ∧ ((x < θ ∧ 1 - θ < y) ∨ (y < θ ∧ 1 - θ < x))) ∨
    (∃ x y z : ℝ, xs = [x, y, z] ∧ x < θ ∧ y < θ ∧ z < θ ∧
      (1 - 2 * θ) * θ ^ 2 ≤ x * y * z) := by
  have hsingle : ∀ x ∈ xs, x < θ ∨ 1 - θ < x := by
    intro x hx
    have h := hgap [x] (List.singleton_sublist.mpr hx)
    rw [List.sum_singleton] at h
    rcases lt_or_ge x θ with h' | h'
    · exact Or.inl h'
    · exact Or.inr (lt_of_not_ge (fun hk => h ⟨h', hk⟩))
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, ys⟩⟩⟩⟩
  · simp at hl
  · simp at hl
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    left
    refine ⟨x, y, rfl, ?_⟩
    rcases hsingle x (by simp) with h | h
    · exact Or.inl ⟨h, by linarith⟩
    · exact Or.inr ⟨by linarith, h⟩
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    have hx₀ := hmin x (by simp)
    have hy₀ := hmin y (by simp)
    have hz₀ := hmin z (by simp)
    have hx := (hsingle x (by simp)).resolve_right (by linarith)
    have hy := (hsingle y (by simp)).resolve_right (by linarith)
    have hz := (hsingle z (by simp)).resolve_right (by linarith)
    exact Or.inr ⟨x, y, z, rfl, hx, hy, hz,
      (triangle_product hu (by linarith) hx hy hz).le⟩
  · have hx := hmin x (by simp)
    have hy := hmin y (by simp)
    have hz := hmin z (by simp)
    have hw := hmin w (by simp)
    have htail : 0 ≤ ys.sum := List.sum_nonneg (fun u h => by
      have h₀ := hmin u (by simp [h])
      linarith)
    have hxy := hgap [x,y] (((List.nil_sublist (z :: w :: ys)).cons_cons y).cons_cons x)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs hxy
    exact False.elim (hxy ⟨by linarith, by linarith⟩)

theorem numerical_bound :
    let θ : ℝ := 38 / 100
    let ν := 1 - 2 * θ
    1 - (3 * θ - 1)^2 / (6 * ν * θ^2) = 11771 / 12996 ∧
    905 / 1000 < 1 - (3 * θ - 1)^2 / (6 * ν * θ^2) := by
  norm_num

end
end GrossCrossings.Directional.StripBalanced
