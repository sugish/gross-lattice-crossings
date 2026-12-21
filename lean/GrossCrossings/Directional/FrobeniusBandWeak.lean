import GrossCrossings.Directional.FrobeniusPrimeBand
import GrossCrossings.Directional.FrobeniusTailLower

/-!
# The logarithmic prime-band statistic

For a fixed q, take a supremum over all real thresholds u ≥ 1.
The second moment estimate at x = exp u gives the comparison with
the gcd tail at exactly u. The positive-order normalization and the
order-zero bound are recorded separately.
-/

namespace GrossCrossings.Directional.FrobeniusBandWeak

open FrobeniusPrimeBand FrobeniusTailLower FrobeniusWitness

noncomputable section

def M (q : ℕ) (u : ℝ) : ℝ := ∑ p ∈ band q (Real.exp u), (1 : ℝ) / p

def P (r q : ℕ) : ℝ := sSup ((fun u : ℝ => u ^ r * M q u) '' Set.Ici 1)

theorem M_nonneg (q : ℕ) (u : ℝ) : 0 ≤ M q u := by
  unfold M
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem M_le_gcdTail {q : ℕ} (hq : 0 < q) (u : ℝ) : M q u ≤ 3 * gcdTail q u := by
  simpa only [M, Real.log_exp] using reciprocal_le_gcdTail hq (Real.exp_pos u)

theorem pointwise (r : ℕ) {q : ℕ} (hq : 0 < q) {u : ℝ} (hu : 1 ≤ u) :
    u ^ r * M q u ≤ 3 * gcdWeak r q := by
  calc
    _ ≤ u ^ r * (3 * gcdTail q u) :=
      mul_le_mul_of_nonneg_left (M_le_gcdTail hq u) (pow_nonneg (zero_le_one.trans hu) _)
    _ = 3 * (u ^ r * gcdTail q u) := mul_left_comm _ _ _
    _ ≤ 3 * gcdWeak r q := mul_le_mul_of_nonneg_left (le_gcdWeak r hq hu) (by norm_num)

theorem P_bounded (r q : ℕ) :
    BddAbove ((fun u : ℝ => u ^ r * M q u) '' Set.Ici 1) := by
  by_cases hq : 0 < q
  · refine ⟨3 * gcdWeak r q, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact pointwise r hq hu
  · have hz : q = 0 := by omega
    subst q
    refine ⟨0, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    simp [M, band]

theorem le_P (r q : ℕ) {u : ℝ} (hu : 1 ≤ u) : u ^ r * M q u ≤ P r q :=
  le_csSup (P_bounded r q) ⟨u, hu, rfl⟩

theorem P_nonneg (r q : ℕ) : 0 ≤ P r q :=
  (mul_nonneg (pow_nonneg zero_le_one r) (M_nonneg q 1)).trans (le_P r q le_rfl)

/-- The direction of the comparison obtained by counting prime multiples. -/
theorem P_le_gcdWeak (r : ℕ) {q : ℕ} (hq : 0 < q) : P r q ≤ 3 * gcdWeak r q := by
  apply csSup_le (Set.nonempty_Ici.image _)
  rintro _ ⟨u, hu, rfl⟩
  exact pointwise r hq hu

theorem exists_scale {r : ℕ} (hr : 0 < r) (q : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ A ^ r = 1 + P r q := by
  have h : 1 ≤ 1 + P r q := le_add_of_nonneg_right (P_nonneg r q)
  exact ⟨(1 + P r q) ^ (r : ℝ)⁻¹, Real.one_le_rpow h (by positivity),
    Real.rpow_inv_natCast_pow (zero_le_one.trans h) hr.ne'⟩

theorem gcdWeak_zero_le_one {q : ℕ} (hq : 0 < q) : gcdWeak 0 q ≤ 1 := by
  apply csSup_le (Set.nonempty_Ici.image _)
  rintro _ ⟨u, _, rfl⟩
  simpa only [pow_zero, one_mul] using gcdTail_le_one hq u

end

end GrossCrossings.Directional.FrobeniusBandWeak
