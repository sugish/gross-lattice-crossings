import GrossCrossings.Directional.PartnerLargeGrid
import GrossCrossings.Directional.PartnerPoissonShell

/-!
# The large-divisor contribution to the partner grid

Equation (5) in §3 of `short-partners-v21.md` with all multiplicities
retained. The exact divisor count is kept on the right. Only the grid
and circle means are used here, independently of Fourier decay.
-/

namespace GrossCrossings.Directional.PartnerLargeSum

open Finset MeasureTheory PartnerPoisson PartnerLargeGrid

variable {D : ℕ} [NeZero D] {b : ℕ} {δ B M P : ℝ} {ψ : ℝ → ℝ}

/-- Each positive minor E contributes at most once for each divisor,
with a possible further loss from the coprimality condition. -/
theorem partner_mass_le (D : ℕ) (s J : Finset ℕ) (hE : ∀ E ∈ s, E ≠ 0)
    (a : ℕ → ℝ) (ha : ∀ E ∈ s, 0 ≤ a E) :
    (∑ b ∈ J, ∑ E ∈ partners s D b, a E) ≤
      ∑ E ∈ s, (E.divisors.card : ℝ) * a E := by
  simp only [partners, sum_filter]
  rw [sum_comm]
  refine sum_le_sum ?_
  intro E he
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (ha E he)
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro b hb
  exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hb).2.2, hE E he⟩

/-- One divisor, summed over all coprime partners in the actual sample. -/
theorem sample_mean_le (s : Finset ℕ) (m : ℕ → ℕ)
    (hb : 0 < b) (hδ : 0 < δ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hs : ∀ x, ψ x ≠ 0 → 0 < x ∧ x ≤ B) (hm : ∀ x, ψ x ≤ M) :
    (∑ j : ZMod D, sample s b δ ψ m j) / (D : ℝ) ≤
      M * B * δ / b * ∑ E ∈ partners s D b, (m E : ℝ) := by
  unfold sample
  rw [sum_comm, sum_div, mul_sum]
  refine sum_le_sum ?_
  intro E hE
  obtain ⟨hDE,hbE⟩ := (mem_filter.mp hE).2
  rw [← mul_sum, mul_div_assoc, mul_comm _ (m E : ℝ)]
  exact mul_le_mul_of_nonneg_left (grid_mean_le hδ hB hM hDE hb hbE hs hm)
    (Nat.cast_nonneg _)

/-- Discrete and continuous means for every finite set of divisors above
a positive real cutoff. The condition on E rules out the infinite
divisor set of zero. -/
theorem large_sum_le (s J : Finset ℕ) (m : ℕ → ℕ)
    (hE : ∀ E ∈ s, E ≠ 0) (hP : 0 < P) (hJ : ∀ b ∈ J, P < (b : ℝ))
    (hδ : 0 < δ) (hB : 0 ≤ B) (hψ : ∀ x, 0 ≤ ψ x)
    (hs : ∀ x, ψ x ≠ 0 → 0 < x ∧ x ≤ B) (hm : ∀ x, ψ x ≤ M) :
    (∑ b ∈ J, ((∑ j : ZMod D, sample s b δ ψ m j) / (D : ℝ) +
      mainTerm s D b δ ψ m)) ≤
      (M * B + (∫ x, ψ x)) * δ / P * ∑ E ∈ s, (E.divisors.card : ℝ) * m E := by
  have hM := (hψ 0).trans (hm 0)
  have hi : 0 ≤ ∫ x, ψ x := integral_nonneg hψ
  let C := (M * B + (∫ x, ψ x)) * δ
  have hc : 0 ≤ C := by unfold C; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (partner_mass_le D s J hE (fun E => (m E : ℝ)) (fun _ _ => Nat.cast_nonneg _))
    (div_nonneg hc hP.le))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro b hb
  have hbp := hJ b hb
  have hbn := Nat.cast_pos.mp (hP.trans hbp)
  refine le_trans (add_le_add_left (sample_mean_le (D := D) s m hbn hδ hB hM hs hm) _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hc hP hbp.le)
    (sum_nonneg fun E _ => Nat.cast_nonneg (m E)))
  unfold mainTerm
  exact le_of_eq (by ring)

/-- The same estimate in the normalized first norm for G, the sum of
the positive periodizations over J. -/
theorem large_norm_le (s J : Finset ℕ) (m : ℕ → ℕ)
    (hE : ∀ E ∈ s, E ≠ 0) (hP : 0 < P) (hJ : ∀ b ∈ J, P < (b : ℝ))
    (hδ : 0 < δ) (hB : 0 ≤ B) (hψ : ∀ x, 0 ≤ ψ x)
    (hs : ∀ x, ψ x ≠ 0 → 0 < x ∧ x ≤ B) (hm : ∀ x, ψ x ≤ M) :
    (∑ j : ZMod D, |∑ b ∈ J, sample s b δ ψ m j|) / (D : ℝ) +
      (∑ b ∈ J, mainTerm s D b δ ψ m) ≤
      (M * B + (∫ x, ψ x)) * δ / P * ∑ E ∈ s, (E.divisors.card : ℝ) * m E := by
  have hpos (j : ZMod D) : 0 ≤ ∑ b ∈ J, sample s b δ ψ m j := by
    refine sum_nonneg fun b _ => sum_nonneg fun E _ => ?_
    exact mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ => hψ _)
  simp_rw [abs_of_nonneg (hpos _)]
  rw [sum_comm, sum_div, ← sum_add_distrib]
  exact large_sum_le s J m hE hP hJ hδ hB hψ hs hm

end GrossCrossings.Directional.PartnerLargeSum
