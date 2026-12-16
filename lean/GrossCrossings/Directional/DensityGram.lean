import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# A finite Gram estimate for a family of witnesses

No completeness or linear independence is required. The correlation and
row estimates are inputs. The argument does not assume any sign on δ.
-/

open scoped InnerProductSpace
namespace GrossCrossings.Directional

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The witnesses have aligned correlations, so their sum has a large
inner product with a. The absolute Gram sum bounds its squared norm. -/
theorem density_gram_quadratic (a : E) (v : ι → E)
    (h : ∀ i, ‖⟪a, v i⟫_ℂ + 1‖ ≤ 1/2) :
    ((Fintype.card ι : ℝ)/2)^2 ≤ ‖a‖^2 * (∑ i, ∑ j, ‖⟪v i, v j⟫_ℂ‖) := by
  let V := ∑ i, v i
  have hc : ‖⟪a, V⟫_ℂ + (Fintype.card ι : ℂ)‖ ≤ (Fintype.card ι : ℝ)/2 := by
    calc
      _ = ‖∑ i, (⟪a, v i⟫_ℂ + 1)‖ := by simp [V, inner_sum, Finset.sum_add_distrib]
      _ ≤ ∑ i, ‖⟪a, v i⟫_ℂ + 1‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, (1/2 : ℝ) := Finset.sum_le_sum (fun i _ => h i)
      _ = _ := by simp [div_eq_mul_inv]
  have hl : (Fintype.card ι : ℝ)/2 ≤ ‖a‖*‖V‖ := by
    have ht := norm_sub_le (⟪a, V⟫_ℂ + (Fintype.card ι : ℂ)) ⟪a, V⟫_ℂ
    rw [add_sub_cancel_left, Complex.norm_natCast] at ht
    linarith only [ht, hc, norm_inner_le_norm (𝕜 := ℂ) a V]
  have hu : ‖V‖^2 ≤ ∑ i, ∑ j, ‖⟪v i, v j⟫_ℂ‖ := by
    calc
      _ = ‖⟪V, V⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K, norm_pow]; simp
      _ = ‖∑ i, ∑ j, ⟪v i, v j⟫_ℂ‖ := by
        unfold V
        rw [sum_inner]
        simp only [inner_sum]
      _ ≤ ∑ i, ‖∑ j, ⟪v i, v j⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum (fun i _ => norm_sum_le _ _)
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (Fintype.card ι : ℝ)/2) hl 2
  rw [mul_pow] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))

/-- The row allowance δ·N contributes at most half of the quadratic
lower bound. The sign assumption on R accounts for an empty family. -/
theorem density_gram (a : E) (v : ι → E) {A R δ : ℝ}
    (h : ∀ i, ‖⟪a, v i⟫_ℂ + 1‖ ≤ 1/2)
    (ha : ‖a‖^2 ≤ A) (hR : 0 ≤ R)
    (hrow : ∀ i, (∑ j, ‖⟪v i, v j⟫_ℂ‖) ≤ R + δ*(Fintype.card ι : ℝ))
    (hδ : 4*A*δ ≤ 1/2) :
    (Fintype.card ι : ℝ) ≤ 8*A*R := by
  let N : ℝ := Fintype.card ι
  have hA := (sq_nonneg _).trans ha
  have hN : 0 ≤ N := Nat.cast_nonneg _
  rcases hN.eq_or_lt with he | hn
  · change N ≤ _
    rw [← he]
    exact mul_nonneg (mul_nonneg (by norm_num) hA) hR
  have hm : (∑ i, ∑ j, ‖⟪v i, v j⟫_ℂ‖) ≤ N * (R + δ*N) := by
    calc
      _ ≤ ∑ _i : ι, (R + δ*N) := Finset.sum_le_sum (fun i _ => hrow i)
      _ = _ := by simp [N, mul_add]
  have htotal : (N/2)^2 ≤ A*(N*(R+δ*N)) :=
    (density_gram_quadratic a v h).trans
      (mul_le_mul ha hm (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => norm_nonneg _) hA)
  change N ≤ _
  apply le_of_mul_le_mul_right _ hn
  linarith only [htotal, mul_le_mul_of_nonneg_right hδ (sq_nonneg N)]

end GrossCrossings.Directional
