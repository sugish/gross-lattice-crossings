import GrossCrossings.KernelErrorBudget
import GrossCrossings.WeightedShells
import GrossCrossings.OrderSubring

/-! The all-pairs deduction in Theorem 5.3. The hypotheses record the finite
determination theorem, the geometric facts about primitive vectors and the
finite weighted estimate supplied by the analytic Lemma 5.1. Amplification
uses the proved subring version of Lemma 5.2. -/

namespace GrossCrossings.AllPairsReduction

open GrossModel OrderSubring

noncomputable section

/-- Geometric and counting input for one Gross lattice. The area condition is
the consequence of the plane bound for primitive vectors of unequal norms:
such vectors are independent, while squared area is at most the product
of their squared norms. -/
structure LatticeInput (p : ℕ) (S : Subring H) where
  basisData : TraceBasis p S
  minimum : ℕ
  pos : 0 < minimum
  hermite : minimum ^ 3 ≤ 8 * p ^ 2
  attained : ∃ x ∈ S, Quaternion.normSq (gross x) = (minimum : ℝ)
  primitive : ℕ → ℕ
  at_minimum : 0 < primitive minimum
  below_minimum : ∀ n < minimum, primitive n = 0
  area : ∀ n, n ≠ minimum → 0 < primitive n → 4 * p ≤ minimum * n
  decomposition : ∀ n, 0 < n → reps S n = squareSum primitive n

/-- The shell sum obtained from the two primal sums after the origin
cancels. The same weight is evaluated on both lattices. -/
def weightedDifference (p : ℕ) (r s : ℕ → ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (1369 * p), w n * ((r n : ℝ) - (s n : ℝ))

/-- Finite consequence of Lemma 5.1, with the support cutoff included in
the definition of the signed sum. -/
def KernelEstimate (p d e : ℕ) (r s : ℕ → ℕ) : Prop :=
  ∃ w : ℕ → ℝ,
    (∀ n ∈ Finset.Icc 1 (1369 * p), 0 ≤ w n) ∧
    (∀ n ∈ Finset.Icc 1 (7 * p), w n = 1) ∧
    |weightedDifference p r s w| < errorBound p d e

private theorem kernel_swap {p d e : ℕ} {r s : ℕ → ℕ}
    (h : KernelEstimate p d e r s) : KernelEstimate p e d s r := by
  obtain ⟨w, hw, hflat, hsum⟩ := h
  refine ⟨w, hw, hflat, ?_⟩
  have hneg : weightedDifference p s r w = -weightedDifference p r s w := by
    unfold weightedDifference
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rwa [hneg, abs_neg, errorBound_comm p e d]

private theorem one_direction {p : ℕ} {S T : Subring H} (hp : p.Prime)
    (A : LatticeInput p S) (B : LatticeInput p T)
    (detect : ∃ n ∈ Finset.Icc 1 (6*p), reps S n ≠ reps T n)
    (kernel : KernelEstimate p A.minimum B.minimum (reps S) (reps T)) :
    ∃ n ∈ Finset.Icc 1 (1369*p), A.primitive n < B.primitive n := by
  classical
  by_contra hnone
  have hdom (n) (hn : n ∈ Finset.Icc 1 (1369*p)) : B.primitive n ≤ A.primitive n :=
    le_of_not_gt fun h => hnone ⟨n, hn, h⟩
  have hord (n) (hn : n ∈ Finset.Icc 1 (1369*p)) : reps T n ≤ reps S n := by
    have hn' := (Finset.mem_Icc.mp hn).1
    rw [A.decomposition n hn', B.decomposition n hn']
    exact squareSum_mono hdom hn
  obtain ⟨w, hw, hflat, herr⟩ := kernel
  let wins := (Finset.Icc 1 (7*p)).filter (fun n => reps T n < reps S n)
  have lower : (wins.card : ℝ) ≤ weightedDifference p (reps S) (reps T) w :=
    card_le_weightedSum (reps S) (reps T) w hw hflat hord
  have upper : (wins.card : ℝ) < errorBound p A.minimum B.minimum :=
    lt_of_le_of_lt (lower.trans (le_abs_self _)) herr
  obtain ⟨n₀, hn, hne⟩ := detect
  obtain ⟨hnpos, hn6⟩ := Finset.mem_Icc.mp hn
  have hstart : reps T n₀ < reps S n₀ :=
    lt_of_le_of_ne (hord _ (Finset.mem_Icc.mpr ⟨hnpos, by omega⟩)) hne.symm
  have hwins : 1 ≤ wins.card := by
    apply Finset.card_pos.mpr
    exact ⟨n₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnpos, by omega⟩, hstart⟩⟩
  have one : (1 : ℝ) ≤ wins.card := by exact_mod_cast hwins
  by_cases hsmallp : p ≤ 100
  · exact (not_lt_of_ge one) (upper.trans (error_small_prime hsmallp A.pos B.pos))
  have hBwin : 0 < A.primitive B.minimum :=
    B.at_minimum.trans_le (hdom _ (Finset.mem_Icc.mpr ⟨B.pos, min_le_cutoff hp.pos B.hermite⟩))
  have horder : A.minimum ≤ B.minimum := by
    by_contra! h
    exact (Nat.ne_of_gt hBwin) (A.below_minimum _ h)
  by_cases hlarge : p ≤ A.minimum ^ 4
  · have hBlarge := hlarge.trans (Nat.pow_le_pow_left horder 4)
    exact (not_lt_of_ge one) (upper.trans (error_large_minima hp.pos A.pos B.pos hlarge hBlarge))
  have hs : A.minimum ^ 4 ≤ p := by omega
  have heq : B.minimum = A.minimum := by
    by_contra h
    exact (not_le_of_gt (area_small hp.pos hs B.hermite)) (A.area _ h hBwin)
  have hat : ∃ b ∈ T, Quaternion.normSq (gross b) = (A.minimum : ℝ) := heq ▸ B.attained
  have hamp := amplify_subrings A.basisData B.basisData hp (by omega)
    A.pos hs A.attained hat hn6 hstart
  rw [heq] at upper
  exact (not_lt_of_ge hamp.le) (upper.trans (error_common_minimum hp.pos A.pos))

/-- Under the precise geometric, finite-determination and analytic inputs,
each primitive count exceeds the other at some positive index at most
`1369 * p`. No ordering of the minima is assumed. -/
theorem both_primitive_signs {p : ℕ} {S T : Subring H} (hp : p.Prime)
    (A : LatticeInput p S) (B : LatticeInput p T)
    (detect : ∃ n ∈ Finset.Icc 1 (6*p), reps S n ≠ reps T n)
    (kernel : KernelEstimate p A.minimum B.minimum (reps S) (reps T)) :
    (∃ n ∈ Finset.Icc 1 (1369*p), B.primitive n < A.primitive n) ∧
    (∃ n ∈ Finset.Icc 1 (1369*p), A.primitive n < B.primitive n) := by
  refine ⟨?_, one_direction hp A B detect kernel⟩
  obtain ⟨n, hn, hne⟩ := detect
  exact one_direction hp B A ⟨n, hn, hne.symm⟩ (kernel_swap kernel)

end

end GrossCrossings.AllPairsReduction
