import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two short directions with the same two-coordinate support

The alternating form identity computes the determinant after two columns are
changed. For coefficients in {1, -1}, distinct directions double its absolute
value. Hadamard therefore excludes this pair below the volume threshold 2.
-/

namespace GrossCrossings.Directional.WindowTwoColumns

open Function Module

variable {n : ℕ} {i j : Fin n} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two-column replacement multiplies every alternating form by the
determinant of its two-by-two coefficient matrix. -/
theorem two_update (D : AlternatingMap ℝ E ℝ (Fin n)) (v : Fin n → E) (hij : i ≠ j)
    (a b c d : ℝ) :
    D (update (update v i (a • v i + b • v j)) j (c • v i + d • v j)) =
      (a * d - b * c) * D v := by
  have hs : update (update v i (v j)) j (v i) = v ∘ Equiv.swap i j := by
    funext k
    by_cases hi : k = i
    · subst k
      simp [hij]
    by_cases hj : k = j
    · subst k
      simp
    simp [hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
  have h₁ (u : E) : D (update (update v i (a • v i + b • v j)) j u) =
      a * D (update (update v i (v i)) j u) + b * D (update (update v i (v j)) j u) := by
    rw [Function.update_comm hij, D.map_update_add, D.map_update_smul,
        D.map_update_smul, Function.update_comm hij.symm, Function.update_comm hij.symm,
        smul_eq_mul, smul_eq_mul]
  have hz (u : E) : D (update (update v i u) j u) = 0 := by
    exact D.map_eq_zero_of_eq _ (by simp [hij]) hij
  have he := D.map_swap v hij
  rw [D.map_update_add, D.map_update_smul, D.map_update_smul, smul_eq_mul, smul_eq_mul,
    h₁, h₁, hz, hz, hs, he, Function.update_eq_self, Function.update_eq_self]
  ring

/-- Distinct directions with two signed unit coefficients give an absolute
minor of two. -/
theorem abs_minor (x y : E) {a b c d : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1)
    (hne : a • x + b • y ≠ c • x + d • y) (hneg : a • x + b • y ≠ -(c • x + d • y)) :
    |a * d - b * c| = 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  all_goals first | (exfalso; exact hne rfl) | (exfalso; apply hneg; module) | norm_num

/-- A pair of different lines of this kind would double the absolute determinant. -/
theorem double_det (D : AlternatingMap ℝ E ℝ (Fin n)) (v : Fin n → E) (hij : i ≠ j)
    {a b c d : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1)
    (hne : a • v i + b • v j ≠ c • v i + d • v j)
    (hneg : a • v i + b • v j ≠ -(c • v i + d • v j)) :
    |D (update (update v i (a • v i + b • v j)) j (c • v i + d • v j))| = 2 * |D v| := by
  rw [two_update D v hij, abs_mul, abs_minor (v i) (v j) ha hb hc hd hne hneg]

/-- In the unimodular window of volume less than two, signed pairs on a common
support can contribute at most one additional short line. -/
theorem same_support (e : OrthonormalBasis (Fin n) ℝ E) (v : Fin n → E)
    (hdet : |e.toBasis.det v| = 1) (hij : i ≠ j)
    {a b c d r : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1)
    (hv : ∀ k, ‖v k‖ ≤ r) (hx : ‖a • v i + b • v j‖ ≤ r) (hy : ‖c • v i + d • v j‖ ≤ r)
    (hr : r ^ n < 2) :
    a • v i + b • v j = c • v i + d • v j ∨
    a • v i + b • v j = -(c • v i + d • v j) := by
  by_cases heq : a • v i + b • v j = c • v i + d • v j
  · exact Or.inl heq
  right
  by_contra hneg
  let w := update (update v i (a • v i + b • v j)) j (c • v i + d • v j)
  have hw : ∀ k, ‖w k‖ ≤ r := by
    intro k
    by_cases hkj : k = j
    · subst k
      simpa [w] using hy
    by_cases hki : k = i
    · subst k
      simpa [w, hij] using hx
    simpa [w, hki, hkj] using hv k
  let _ : Fact (finrank ℝ E = n) :=
    ⟨(finrank_eq_card_basis e.toBasis).trans (Fintype.card_fin n)⟩
  have he := e.toBasis.orientation.abs_volumeForm_apply_le w
  have hdetw : |e.toBasis.det w| = 2 * |e.toBasis.det v| :=
    double_det e.toBasis.det v hij ha hb hc hd heq hneg
  rw [e.toBasis.orientation.volumeForm_robust e rfl, hdetw, hdet, mul_one] at he
  have hprod : (∏ k, ‖w k‖) ≤ ∏ _k : Fin n, r :=
    Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => hw k)
  exact hr.not_ge (he.trans (by simpa using hprod))

end GrossCrossings.Directional.WindowTwoColumns
