import GrossCrossings.Directional.BlockUnitTripleCount
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Summing the boundary terms in the finite primitive block count

We use an elementary telescoping majorant for the inverse squares.
The estimate stops at the truncated odd Möbius series.
-/

namespace GrossCrossings.Directional.BlockUnit

open Finset
noncomputable section

variable {l r s t v w : ℝ} {M : ℕ}

theorem inverse_squares_bound (M : ℕ) :
    ∑ d ∈ Icc 1 M, 1/(d:ℝ)^2 ≤ 2 - 2/((M:ℝ)+1) := by
  induction M with
  | zero => simp
  | succ n ih =>
    have hs : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [hs, sum_insert (by simp)]
    push_cast
    have hstep : 1/((n:ℝ)+1)^2 ≤ 2/(n+1:ℝ) - 2/(n+1+1:ℝ) := by
      field_simp
      nlinarith
    linarith

theorem tripleError_bound {X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (M : ℕ) :
    ∑ d ∈ oddCutoff M, tripleError X Y Z d ≤
      (X*Y+X*Z+Y*Z)/2+(X+Y+Z)/2*(1+Real.log M)+M := by
  have hi : ∑ d ∈ Icc 1 M, 1/(d:ℝ)^2 ≤ 2 :=
    (inverse_squares_bound M).trans (sub_le_self _ (by positivity))
  have hj : ∑ d ∈ Icc 1 M, (d:ℝ)⁻¹ ≤ 1+Real.log M := by
    have h := harmonic_le_one_add_log M
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    exact h
  calc
    _ ≤ ∑ d ∈ Icc 1 M, tripleError X Y Z d := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro d _ _
      unfold tripleError
      positivity
    _ = (X*Y+X*Z+Y*Z)/4*(∑ d ∈ Icc 1 M, 1/(d:ℝ)^2)+
        (X+Y+Z)/2*(∑ d ∈ Icc 1 M, (d:ℝ)⁻¹)+M := by
      have hc : (M:ℝ) = ∑ _d ∈ Icc 1 M, (1:ℝ) := by simp [Nat.card_Icc]
      rw [hc, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro d _
      unfold tripleError
      ring
    _ ≤ (X*Y+X*Z+Y*Z)/4*2+(X+Y+Z)/2*(1+Real.log M)+M := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi (by positivity))
        (mul_le_mul_of_nonneg_left hj (by positivity))) le_rfl
    _ = _ := by ring

/-- The primitive-block main term has the truncated odd Möbius
density. The bound is explicit in the side lengths and cutoff. -/
theorem primitive_box_error (hl : l ≤ r) (hs : s ≤ t) (hv : v ≤ w)
    (hM : ∀ u ∈ progression v w 2 1, u.natAbs ≤ M) :
    |primitiveCount l r s t v w - (r-l)*(t-s)*(w-v)*oddDensity M| ≤
      ((r-l)*(t-s)+(r-l)*(w-v)+(t-s)*(w-v))/2+
      ((r-l)+(t-s)+(w-v))/2*(1+Real.log M)+M :=
  (primitiveCount_error hl hs hv hM).trans
    (tripleError_bound (sub_nonneg.mpr hl) (sub_nonneg.mpr hs) (sub_nonneg.mpr hv) _)

/-- For sides at most H,H,U, and |u| at most M, the error has
surface term 3HU/2 and harmonic term 3U(1 + log M)/2. -/
theorem primitive_box_scaled {H U : ℝ} (hl : l ≤ r) (hs : s ≤ t) (hv : v ≤ w)
    (hx : r-l ≤ H) (hy : t-s ≤ H) (hz : w-v ≤ U) (hHU : H ≤ U)
    (hm : 0 < M) (hvM : -(M:ℝ) ≤ v) (hwM : w ≤ M) :
    |primitiveCount l r s t v w - (r-l)*(t-s)*(w-v)*oddDensity M| ≤
      3*H*U/2+3*U/2*(1+Real.log M)+M := by
  have hM (u : ℤ) (hu : u ∈ progression v w 2 1) : u.natAbs ≤ M := by
    obtain ⟨⟨h₁, h₂⟩, _⟩ := mem_progression.mp hu
    have h₃ : -(M:ℤ) < u := by exact_mod_cast hvM.trans_lt h₁
    have h₄ : u ≤ (M:ℤ) := by exact_mod_cast h₂.trans hwM
    omega
  have hX := sub_nonneg.mpr hl
  have hY := sub_nonneg.mpr hs
  have hZ := sub_nonneg.mpr hv
  have hH := hX.trans hx
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hm)
  refine (primitive_box_error hl hs hv hM).trans (add_le_add (add_le_add ?_ ?_) le_rfl)
  · linarith [mul_le_mul hx (hy.trans hHU) hY hH, mul_le_mul hx hz hZ hH,
      mul_le_mul hy hz hZ hH]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end
end GrossCrossings.Directional.BlockUnit
