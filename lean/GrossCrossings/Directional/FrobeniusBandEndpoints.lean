import GrossCrossings.Directional.FrobeniusBandWeak
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite endpoints of the prime-band supremum

An arbitrary nonempty band can be moved up to its smallest prime divisor
without losing any summand. The new right endpoint is excluded, as it is
in the original definition.
-/

namespace GrossCrossings.Directional.FrobeniusBandEndpoints

open Finset FrobeniusPrimeBand FrobeniusBandWeak

noncomputable section

def indices (q : ℕ) : Finset ℕ := q.primeFactors.filter fun p => 3 ≤ p

/-- The filter on the inner sum uses only comparisons of natural numbers. -/
def score (r q p : ℕ) : ℝ :=
  Real.log p ^ r * ∑ l ∈ q.primeFactors with p ≤ l ∧ l < p ^ 2, (1 : ℝ) / l

def values (r q : ℕ) : Finset ℝ := insert 0 ((indices q).image (score r q))

theorem values_nonempty (r q : ℕ) : (values r q).Nonempty :=
  ⟨0, mem_insert_self ..⟩

theorem score_eq (r q : ℕ) {p : ℕ} (hp : 0 < p) :
    score r q p = Real.log p ^ r * M q (Real.log p) := by
  unfold score M band
  rw [Real.exp_log (Nat.cast_pos.mpr hp)]
  simp only [← Nat.cast_pow, Nat.cast_le, Nat.cast_lt]

theorem score_le_P (r q : ℕ) {p : ℕ} (hp : p ∈ indices q) : score r q p ≤ P r q := by
  have h₃ := (mem_filter.mp hp).2
  have hpos : 0 < p := by omega
  have hu : 1 ≤ Real.log p := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hpos)).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast h₃))
  rw [score_eq r q hpos]
  exact le_P r q hu

/-- The minimum surviving prime is an admissible endpoint. In particular
the weight comparison remains valid when r is zero. -/
theorem raise_to_prime (r q : ℕ) {u : ℝ} (hu : 1 ≤ u)
    (h : (band q (Real.exp u)).Nonempty) :
    ∃ p ∈ indices q, u ^ r * M q u ≤ score r q p := by
  let p := (band q (Real.exp u)).min' h
  have hp : p ∈ band q (Real.exp u) := min'_mem _ h
  have he : Real.exp u ≤ p := (mem_filter.mp hp).2.1
  have hp₂ : 2 < (p : ℝ) :=
    Real.exp_one_gt_two.trans_le ((Real.exp_le_exp.mpr hu).trans he)
  have hp₃ : 3 ≤ p := by exact_mod_cast hp₂
  have hpos : 0 < p := by omega
  have hlog := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hpos)).mpr he
  have hsub : band q (Real.exp u) ⊆ band q (Real.exp (Real.log p)) := by
    rw [Real.exp_log (Nat.cast_pos.mpr hpos)]
    intro l hl
    have hlp : p ≤ l := min'_le _ _ hl
    exact mem_filter.mpr ⟨(mem_filter.mp hl).1, Nat.cast_le.mpr hlp,
      (mem_filter.mp hl).2.2.trans_le (pow_le_pow_left₀ (Real.exp_pos _).le he 2)⟩
  refine ⟨p, mem_filter.mpr ⟨(mem_filter.mp hp).1, hp₃⟩, ?_⟩
  rw [score_eq r q hpos]
  exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hu) hlog r)
    (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (M_nonneg _ _)
    (pow_nonneg (zero_le_one.trans (hu.trans hlog)) _)

/-- A finite maximum, with zero inserted to cover empty prime support. -/
theorem P_eq_max (r q : ℕ) : P r q = (values r q).max' (values_nonempty r q) := by
  apply le_antisymm
  · apply csSup_le (Set.nonempty_Ici.image _)
    rintro _ ⟨u, hu, rfl⟩
    by_cases h : (band q (Real.exp u)).Nonempty
    · obtain ⟨p, hp, hle⟩ := raise_to_prime r q hu h
      exact hle.trans (le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ hp)))
    · have hm : M q u = 0 := by simp [M, not_nonempty_iff_eq_empty.mp h]
      change u ^ r * M q u ≤ _
      rw [hm, mul_zero]
      exact le_max' _ _ (mem_insert_self ..)
  · apply max'_le
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact P_nonneg r q
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
      exact score_le_P r q hp

/-- Whenever at least one prime candidate exists, an actual candidate
attains the real supremum. -/
theorem attained (r q : ℕ) (h : (indices q).Nonempty) :
    ∃ p ∈ indices q, P r q = score r q p := by
  have hm : P r q ∈ values r q := by
    rw [P_eq_max]
    exact max'_mem _ _
  rcases mem_insert.mp hm with hz | hm
  · obtain ⟨p, hp⟩ := h
    refine ⟨p, hp, le_antisymm ?_ (score_le_P r q hp)⟩
    rw [hz]
    have h₃ := (mem_filter.mp hp).2
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast (show 1 ≤ p by omega))
    unfold score
    exact mul_nonneg (pow_nonneg hlog r) (sum_nonneg fun _ _ => by positivity)
  · obtain ⟨p, hp, he⟩ := mem_image.mp hm
    exact ⟨p, hp, he.symm⟩

end

end GrossCrossings.Directional.FrobeniusBandEndpoints
