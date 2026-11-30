import GrossCrossings.KernelErrorBudget400
import GrossCrossings.WeightedShells
import GrossCrossings.MinimumThree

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
def weightedDifferenceUpTo (N : ℕ) (r s : ℕ → ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, w n * ((r n : ℝ) - (s n : ℝ))

def weightedDifference (p : ℕ) (r s : ℕ → ℕ) (w : ℕ → ℝ) : ℝ :=
  weightedDifferenceUpTo (1369 * p) r s w

/-- Finite consequence of Lemma 5.1: one weight for both shell sums,
with a given support cutoff, plateau and strict error bound. -/
def KernelEstimateAt (p N : ℕ) (r s : ℕ → ℕ) (err : ℝ) : Prop :=
  ∃ w : ℕ → ℝ,
    (∀ n ∈ Finset.Icc 1 N, 0 ≤ w n) ∧
    (∀ n ∈ Finset.Icc 1 (7 * p), w n = 1) ∧
    |weightedDifferenceUpTo N r s w| < err

def KernelEstimate (p d e : ℕ) (r s : ℕ → ℕ) : Prop :=
  KernelEstimateAt p (1369 * p) r s (errorBound p d e)

/-- The radius-20 weight of the revised Lemma 5.1 is supported below
`400 * p` in squared norm and has error at most the stated two-lattice
Poisson budget (strictly less in the lemma). -/
def KernelEstimate400 (p d e : ℕ) (r s : ℕ → ℕ) : Prop :=
  KernelEstimateAt p (400 * p) r s (errorBound400 p d e)

/-- For the positive shells the common center is the zero-frequency term
vol(B)/(2p) minus the origin's weight 1. The raw coefficient is 2800 * 594 / 4^11.
This step combines them into the strict bound used in Theorem 5.3. -/
theorem kernelEstimate400_of_lattice_errors {p d e : ℕ}
    (hp : 0 < p) (hd : 0 < d) (he : 0 < e)
    (r s : ℕ → ℕ) (w : ℕ → ℝ) (center : ℝ)
    (hw : ∀ n ∈ Finset.Icc 1 (400*p), 0 ≤ w n)
    (hflat : ∀ n ∈ Finset.Icc 1 (7*p), w n = 1)
    (hr : |(∑ n ∈ Finset.Icc 1 (400*p), w n * (r n : ℝ)) - center| ≤
      (51975/131072 : ℝ) * Real.sqrt p * (1 / (d : ℝ)^2))
    (hs : |(∑ n ∈ Finset.Icc 1 (400*p), w n * (s n : ℝ)) - center| ≤
      (51975/131072 : ℝ) * Real.sqrt p * (1 / (e : ℝ)^2)) :
    KernelEstimate400 p d e r s := by
  refine ⟨w, hw, hflat, ?_⟩
  let u := ∑ n ∈ Finset.Icc 1 (400*p), w n * (r n : ℝ)
  let v := ∑ n ∈ Finset.Icc 1 (400*p), w n * (s n : ℝ)
  have hsub : weightedDifferenceUpTo (400*p) r s w = (u-center) - (v-center) := by
    simp only [weightedDifferenceUpTo, mul_sub, Finset.sum_sub_distrib, u, v]
    ring
  rw [hsub]
  have margin : (0 : ℝ) < Real.sqrt (p : ℝ) * (1 / (d : ℝ)^2 + 1 / (e : ℝ)^2) := by
    positivity
  calc
    _ ≤ |u-center| + |v-center| := abs_sub _ _
    _ ≤ _ := add_le_add hr hs
    _ < errorBound400 p d e := by
      unfold errorBound400
      linarith only [margin]

private theorem kernel_swap {p N : ℕ} {err : ℝ} {r s : ℕ → ℕ}
    (h : KernelEstimateAt p N r s err) : KernelEstimateAt p N s r err := by
  obtain ⟨w, hw, hflat, hsum⟩ := h
  refine ⟨w, hw, hflat, ?_⟩
  have hneg : weightedDifferenceUpTo N s r w = -weightedDifferenceUpTo N r s w := by
    unfold weightedDifferenceUpTo
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rwa [hneg, abs_neg]

private structure ErrorComparisons (p minNorm : ℕ) (err : ℕ → ℕ → ℝ) : Prop where
  symmetric : ∀ d e, err d e = err e d
  small : ∀ {d e}, p ≤ 100 → minNorm ≤ d → minNorm ≤ e → err d e < 1
  large : ∀ {d e}, minNorm ≤ d → minNorm ≤ e → p ≤ d^4 → p ≤ e^4 → err d e < 1
  common : ∀ {d}, minNorm ≤ d → err d d < (1/2 : ℝ) * Real.sqrt ((p : ℝ) / d)

private theorem one_direction {p N minNorm : ℕ} {err : ℕ → ℕ → ℝ} {S T : Subring H}
    (hp : p.Prime) (hN : 7*p ≤ N) (bounds : ErrorComparisons p minNorm err)
    (A : LatticeInput p S) (B : LatticeInput p T)
    (ha : minNorm ≤ A.minimum) (hb : minNorm ≤ B.minimum)
    (detect : ∃ n ∈ Finset.Icc 1 (6*p), reps S n ≠ reps T n)
    (kernel : KernelEstimateAt p N (reps S) (reps T) (err A.minimum B.minimum)) :
    ∃ n ∈ Finset.Icc 1 N, A.primitive n < B.primitive n := by
  classical
  by_contra hnone
  have hdom (n) (hn : n ∈ Finset.Icc 1 N) : B.primitive n ≤ A.primitive n :=
    le_of_not_gt fun h => hnone ⟨n, hn, h⟩
  have hord (n) (hn : n ∈ Finset.Icc 1 N) : reps T n ≤ reps S n := by
    have hn' := (Finset.mem_Icc.mp hn).1
    rw [A.decomposition n hn', B.decomposition n hn']
    exact squareSum_mono hdom hn
  obtain ⟨w, hw, hflat, herr⟩ := kernel
  let wins := (Finset.Icc 1 (7*p)).filter (fun n => reps T n < reps S n)
  have lower : (wins.card : ℝ) ≤ weightedDifferenceUpTo N (reps S) (reps T) w :=
    card_le_weightedSum_of_cutoff hN (reps S) (reps T) w hw hflat hord
  have upper : (wins.card : ℝ) < err A.minimum B.minimum :=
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
  · exact (not_lt_of_ge one) (upper.trans (bounds.small hsmallp ha hb))
  have hBwin : 0 < A.primitive B.minimum :=
    B.at_minimum.trans_le (hdom _ (Finset.mem_Icc.mpr
      ⟨B.pos, (min_le_twice hp.pos B.hermite).trans (by omega)⟩))
  have horder : A.minimum ≤ B.minimum := by
    by_contra! h
    exact (Nat.ne_of_gt hBwin) (A.below_minimum _ h)
  by_cases hlarge : p ≤ A.minimum ^ 4
  · have hBlarge := hlarge.trans (Nat.pow_le_pow_left horder 4)
    exact (not_lt_of_ge one) (upper.trans (bounds.large ha hb hlarge hBlarge))
  have hs : A.minimum ^ 4 ≤ p := by omega
  have heq : B.minimum = A.minimum := by
    by_contra h
    exact (not_le_of_gt (area_small hp.pos hs B.hermite)) (A.area _ h hBwin)
  have hat : ∃ b ∈ T, Quaternion.normSq (gross b) = (A.minimum : ℝ) := heq ▸ B.attained
  have hamp := amplify_subrings A.basisData B.basisData hp (by omega)
    A.pos hs A.attained hat hn6 hstart
  rw [heq] at upper
  exact (not_lt_of_ge hamp.le) (upper.trans (bounds.common ha))

private theorem both_directions {p N minNorm : ℕ} {err : ℕ → ℕ → ℝ} {S T : Subring H}
    (hp : p.Prime) (hN : 7*p ≤ N) (bounds : ErrorComparisons p minNorm err)
    (A : LatticeInput p S) (B : LatticeInput p T)
    (ha : minNorm ≤ A.minimum) (hb : minNorm ≤ B.minimum)
    (detect : ∃ n ∈ Finset.Icc 1 (6*p), reps S n ≠ reps T n)
    (kernel : KernelEstimateAt p N (reps S) (reps T) (err A.minimum B.minimum)) :
    (∃ n ∈ Finset.Icc 1 N, B.primitive n < A.primitive n) ∧
    (∃ n ∈ Finset.Icc 1 N, A.primitive n < B.primitive n) := by
  refine ⟨?_, one_direction hp hN bounds A B ha hb detect kernel⟩
  obtain ⟨n, hn, hne⟩ := detect
  have rev := kernel_swap kernel
  rw [bounds.symmetric A.minimum B.minimum] at rev
  exact one_direction hp hN bounds B A hb ha ⟨n, hn, hne.symm⟩ rev

/-- Under the precise geometric, finite-determination and analytic inputs,
each primitive count exceeds the other at some positive index at most
`1369 * p`. No ordering of the minima is assumed. -/
theorem both_primitive_signs {p : ℕ} {S T : Subring H} (hp : p.Prime)
    (A : LatticeInput p S) (B : LatticeInput p T)
    (detect : ∃ n ∈ Finset.Icc 1 (6*p), reps S n ≠ reps T n)
    (kernel : KernelEstimate p A.minimum B.minimum (reps S) (reps T)) :
    (∃ n ∈ Finset.Icc 1 (1369*p), B.primitive n < A.primitive n) ∧
    (∃ n ∈ Finset.Icc 1 (1369*p), A.primitive n < B.primitive n) := by
  have bounds : ErrorComparisons p 1 (errorBound p) :=
    ⟨errorBound_comm p, fun h hd he => error_small_prime h hd he,
      fun hd he h h' => error_large_minima hp.pos hd he h h', error_common_minimum hp.pos⟩
  exact both_directions hp (by omega) bounds A B A.pos B.pos detect kernel

/-- The revised Theorem 5.3, conditional on its finite, geometric and
Poisson inputs. The lower bound three for both Gross minima follows
from their trace bases and the realization of their positive norms. -/
theorem both_primitive_signs_400 {p : ℕ} {S T : Subring H} (hp : p.Prime)
    (A : LatticeInput p S) (B : LatticeInput p T)
    (detect : ∃ n ∈ Finset.Icc 1 (6*p), reps S n ≠ reps T n)
    (kernel : KernelEstimate400 p A.minimum B.minimum (reps S) (reps T)) :
    (∃ n ∈ Finset.Icc 1 (400*p), B.primitive n < A.primitive n) ∧
    (∃ n ∈ Finset.Icc 1 (400*p), A.primitive n < B.primitive n) := by
  have bounds : ErrorComparisons p 3 (errorBound400 p) :=
    ⟨errorBound400_comm p, fun h hd he => error400_small_prime h hd he,
      fun hd he h h' => error400_large_minima hd he h h', error400_common_minimum hp.pos⟩
  have ha := A.basisData.three_le_gross_norm hp.pos A.pos A.attained
  have hb := B.basisData.three_le_gross_norm hp.pos B.pos B.attained
  exact both_directions hp (by omega) bounds A B ha hb detect kernel

end

end GrossCrossings.AllPairsReduction
