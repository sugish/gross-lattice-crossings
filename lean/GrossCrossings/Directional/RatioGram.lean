import GrossCrossings.Directional.RatioRegion
import GrossCrossings.Directional.RatioArea
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The shifted region in Gram coordinates

In a basis with first vector u, let S be its squared length, C the signed
inner product and D the Gram determinant.  The upper half-plane coordinates
are C / S and √D / S.  Clearing denominators gives a test using integers
alone for an integral Gram matrix.
-/

open Real Matrix

namespace GrossCrossings.Directional.RatioRegion

/-- Scalar form of the criterion, before any integrality assumption. -/
theorem gram_entries_iff {S C N : ℝ} (hS : 0 < S) (hD : 0 < S * N - C ^ 2)
    (hC : |C| ≤ S / 2) :
    (∀ m n : ℤ, 25 * S ≤ S * (5 + 12 * (m : ℝ)) ^ 2 +
      2 * C * (5 + 12 * (m : ℝ)) * (12 * (n : ℝ)) + N * (12 * (n : ℝ)) ^ 2) ↔
      |C| * (5 * S - 6 * |C|) ≤ 6 * (S * N - C ^ 2) := by
  have hx : |C / S| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]
    linarith
  have he (a b : ℝ) : S * a ^ 2 + 2 * C * a * b + N * b ^ 2 =
      ((a + b * (C / S)) ^ 2 + (b * (√(S * N - C ^ 2) / S)) ^ 2) * S := by
    rw [mul_pow b, div_pow, Real.sq_sqrt hD.le]
    field_simp
    ring
  refine Iff.trans ?_ ((all_shifts_iff (y := √(S * N - C ^ 2) / S) hx).trans ?_)
  · apply forall_congr'
    intro m
    apply forall_congr'
    intro n
    rw [he]
    exact mul_le_mul_iff_left₀ hS
  · rw [abs_div, abs_of_pos hS, div_pow, Real.sq_sqrt hD.le]
    constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

private theorem gram_eval {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.PosDef) (a b : ℝ) :
    ![a, b] ⬝ᵥ H *ᵥ ![a, b] = H 0 0 * a ^ 2 + 2 * H 0 1 * a * b + H 1 1 * b ^ 2 := by
  have hs : H 1 0 = H 0 1 := by simpa using hH.isHermitian.apply 0 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val, hs]
  ring

/-- For a positive definite Gram matrix H, the translate (5,0) is shortest
in its coset modulo 12 exactly when the determinant passes the test. -/
theorem gram_shifts_iff {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.PosDef)
    (hC : |H 0 1| ≤ H 0 0 / 2) :
    (∀ m n : ℤ, let v : Fin 2 → ℝ := ![5 + 12 * (m : ℝ), 12 * (n : ℝ)]
      25 * H 0 0 ≤ v ⬝ᵥ H *ᵥ v) ↔
      |H 0 1| * (5 * H 0 0 - 6 * |H 0 1|) ≤ 6 * H.det := by
  have hS : 0 < H 0 0 := hH.diag_pos
  have hs : H 1 0 = H 0 1 := by simpa using hH.isHermitian.apply 0 1
  have hD : 0 < H 0 0 * H 1 1 - H 0 1 ^ 2 := by
    have hp := hH.dotProduct_mulVec_pos (x := ![-H 0 1, H 0 0])
      (by intro he; exact hS.ne' (congrFun he 1))
    rw [star_trivial, gram_eval hH] at hp
    by_contra! hn
    linarith only [hp, mul_nonpos_of_nonneg_of_nonpos hS.le hn]
  rw [det_fin_two, hs, ← sq]
  simp only [gram_eval hH]
  exact gram_entries_iff hS hD hC

/-- The same test over ℤ, using no division or square root. -/
theorem integral_gram_shifts_iff {S C N : ℤ} (hS : 0 < S) (hD : 0 < S * N - C ^ 2)
    (hC : 2 * |C| ≤ S) :
    (∀ m n : ℤ, 25 * S ≤ S * (5 + 12 * m) ^ 2 +
      2 * C * (5 + 12 * m) * (12 * n) + N * (12 * n) ^ 2) ↔
      |C| * (5 * S - 6 * |C|) ≤ 6 * (S * N - C ^ 2) := by
  have hS' : 0 < (S : ℝ) := by exact_mod_cast hS
  have hD' : 0 < (S : ℝ) * N - (C : ℝ) ^ 2 := by exact_mod_cast hD
  have hC' : |(C : ℝ)| ≤ S / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
    exact_mod_cast hC
  exact_mod_cast gram_entries_iff hS' hD' hC'

/-- Normalizing the two half-strip integrals by the total area 8π. -/
theorem normalized_area_eq :
    (2 * (∫ t : ℝ in (0 : ℝ)..(1 / 2), 1 / √(t * (5 / 6 - t)))) / (8 * π) =
      arcsin √(3 / 5) / (2 * π) := by
  rw [area_eq]
  ring

end GrossCrossings.Directional.RatioRegion
