import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shortest vectors and disk hits in the reduced basis

The two generators in the Euclidean plane are (s, 0) and (β s, 1/s).
A point with coefficients a, b can be translated by any integer pair.
Below the vertical half-spacing only the centered row can hit a disk.
-/

namespace GrossCrossings.Directional.SignFiberMetric

open Real
noncomputable section

variable {s β y a b u : ℝ}

/-- Euclidean length in basis coordinates. -/
def length (s β a b : ℝ) : ℝ :=
  √((s * (a + β * b)) ^ 2 + (b / s) ^ 2)

/-- All lengths of nonzero lattice vectors for s > 0. -/
def lengths (s β : ℝ) : Set ℝ :=
  {d | ∃ i j : ℤ, (i ≠ 0 ∨ j ≠ 0) ∧ length s β i j = d}

private theorem basis_mem (hs : 0 < s) (β : ℝ) : s ∈ lengths s β := by
  refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
  simp [length, Real.sqrt_sq hs.le]

private theorem one_le_sq {i : ℤ} (hi : i ≠ 0) : 1 ≤ (i : ℝ) ^ 2 := by
  rw [one_le_sq_iff_one_le_abs]
  exact_mod_cast Int.one_le_abs hi

/-- The first generator is shortest for every shear when s ≤ 1. -/
theorem shortest (hs : 0 < s) (h : s ≤ 1) (β : ℝ) : IsLeast (lengths s β) s := by
  refine ⟨basis_mem hs β, ?_⟩
  rintro d ⟨i, j, hij, rfl⟩
  unfold length
  apply (Real.le_sqrt hs.le (by positivity)).mpr
  by_cases hj : j = 0
  · subst j
    have hi := hij.resolve_right (not_not.mpr rfl)
    simpa [mul_pow] using le_mul_of_one_le_right (sq_nonneg s) (one_le_sq hi)
  · have hsq := pow_le_one₀ (n := 2) hs.le h
    have hq : 1 ≤ ((j : ℝ) / s) ^ 2 := by
      rw [div_pow, one_le_div (by positivity)]
      exact hsq.trans (one_le_sq hj)
    exact (hsq.trans hq).trans (le_add_of_nonneg_left (sq_nonneg _))

private theorem reduced_bound (hβ : |β| ≤ 1 / 2) (hdom : 1 ≤ β ^ 2 + y ^ 2)
    (i j : ℤ) (hij : i ≠ 0 ∨ j ≠ 0) :
    1 ≤ ((i : ℝ) + β * j) ^ 2 + (y * j) ^ 2 := by
  by_cases hj : j = 0
  · subst j
    simpa using one_le_sq (hij.resolve_right (not_not.mpr rfl))
  by_cases hi : i = 0
  · subst i
    simpa [add_mul, mul_pow] using (one_le_mul_of_one_le_of_one_le hdom (one_le_sq hj))
  have hb : 0 ≤ 1 - 4 * β ^ 2 := by
    rw [abs_le] at hβ
    nlinarith [hβ.1, hβ.2]
  have a₁ := mul_nonneg hb (sq_nonneg (j : ℝ))
  have a₂ := mul_le_mul_of_nonneg_right hdom (sq_nonneg (j : ℝ))
  linarith only [a₁, a₂, one_le_sq hi, one_le_sq hj, sq_nonneg ((i : ℝ) + 2 * β * j)]

/-- The same shortest length on the full modular fundamental domain. -/
theorem shortest_domain (hy : 0 < y) (hβ : |β| ≤ 1 / 2) (hdom : 1 ≤ β ^ 2 + y ^ 2) :
    IsLeast (lengths (1 / √y) β) (1 / √y) := by
  have hs : 0 < 1 / √y := by positivity
  refine ⟨basis_mem hs β, ?_⟩
  rintro d ⟨i, j, hij, rfl⟩
  unfold length
  apply (Real.le_sqrt hs.le (by positivity)).mpr
  have he : (j : ℝ) / (1 / √y) = 1 / √y * (y * j) := by
    field_simp
    rw [Real.sq_sqrt hy.le]
  rw [he, mul_pow, mul_pow (1 / √y), ← mul_add]
  exact le_mul_of_one_le_right (sq_nonneg _) (reduced_bound hβ hdom i j hij)

/-- An integer translate meets the closed Euclidean disk of radius u. -/
def Hit (s β a b u : ℝ) : Prop :=
  ∃ i j : ℤ, length s β (a - i) (b - j) ≤ u

def nearest (x : ℝ) : ℝ := |x - round x|

theorem nearest_le_half (x : ℝ) : nearest x ≤ 1 / 2 := abs_sub_round x

/-- Centering the second coordinate by an integer translation does not change a hit. -/
theorem center (s β a b u : ℝ) :
    |b - round b| ≤ 1 / 2 ∧ (Hit s β a b u ↔ Hit s β a (b - round b) u) := by
  refine ⟨abs_sub_round b, ?_⟩
  constructor
  · rintro ⟨i, j, h⟩
    refine ⟨i, j - round b, ?_⟩
    rwa [Int.cast_sub, sub_sub_sub_cancel_right]
  · rintro ⟨i, j, h⟩
    refine ⟨i, round b + j, ?_⟩
    rwa [Int.cast_add, ← sub_sub]

private theorem vertical (hs : 0 < s) (hu : 0 < u)
    (h : length s β a b ≤ u) : |b| ≤ u * s := by
  rw [length, Real.sqrt_le_iff] at h
  have h₁ : (b / s) ^ 2 ≤ u ^ 2 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans h.2
  have h₂ := (sq_le_sq₀ (abs_nonneg (b / s)) hu.le).mp
    (show |b / s| ^ 2 ≤ u ^ 2 by rwa [sq_abs])
  rwa [abs_div, abs_of_pos hs, div_le_iff₀ hs] at h₂

/-- At the indicated separation, a translate meeting the disk must use
the centered row. The closed vertical endpoints ±1/2 cause no exception. -/
theorem row_zero (hs : 0 < s) (hu : 0 < u) (hb : |b| ≤ 1 / 2)
    (hsep : u * s < 1 / 2) {i j : ℤ} (h : length s β (a - i) (b - j) ≤ u) :
    j = 0 := by
  by_contra hne
  have hl : 1 ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have hu' := vertical hs hu h
  have ht : |(j : ℝ)| ≤ |b| + |b - j| := by
    simpa using abs_sub b (b - (j : ℝ))
  linarith

private theorem row_hit (hs : 0 < s) (hu : 0 < u) (hb : |b| ≤ u * s) (i : ℤ) :
    length s β (a - i) b ≤ u ↔
      |a + β * b - i| ≤ √(1 - (b / (u * s)) ^ 2) / (s / u) := by
  have hu' : 0 ≤ 1 - (b / (u * s)) ^ 2 := by
    have h : |b / (u * s)| ≤ 1 := by
      rw [abs_div, abs_of_pos (mul_pos hu hs), div_le_one (mul_pos hu hs)]
      exact hb
    rw [sub_nonneg, ← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) h
  rw [length, Real.sqrt_le_iff, and_iff_right hu.le, le_div_iff₀ (div_pos hs hu),
    Real.le_sqrt (by positivity) hu', mul_pow |a + β * b - i|, sq_abs]
  field_simp
  constructor <;> intro h <;> linarith only [h]

/-- The disk test separates into the vertical condition and an exact
nearest-integer bound, for every positive s and u below half-spacing. -/
theorem hit_iff (hs : 0 < s) (hu : 0 < u) (hb : |b| ≤ 1 / 2)
    (hsep : u * s < 1 / 2) :
    Hit s β a b u ↔
      |b| ≤ u * s ∧ nearest (a + β * b) ≤ √(1 - (b / (u * s)) ^ 2) / (s / u) := by
  constructor
  · rintro ⟨i, j, h⟩
    have he := row_zero hs hu hb hsep h
    subst j
    rw [Int.cast_zero, sub_zero] at h
    have hv := vertical hs hu h
    exact ⟨hv, (round_le _ i).trans ((row_hit hs hu hv i).mp h)⟩
  · rintro ⟨hv, ht⟩
    refine ⟨round (a + β * b), 0, ?_⟩
    rw [Int.cast_zero, sub_zero]
    exact (row_hit hs hu hv _).mpr ht

/-- Twice the horizontal radius, clipped at one period, is exactly the
normalized arc length used in the geometric integral. -/
theorem hit_iff_clipped (hs : 0 < s) (hu : 0 < u) (hb : |b| ≤ 1 / 2)
    (hsep : u * s < 1 / 2) :
    Hit s β a b u ↔ |b| ≤ u * s ∧
      2 * nearest (a + β * b) ≤ min 1 (2 * √(1 - (b / (u * s)) ^ 2) / (s / u)) := by
  rw [hit_iff hs hu hb hsep, le_min_iff, and_iff_right
    (by linarith [nearest_le_half (a + β * b)] : 2 * nearest (a + β * b) ≤ 1),
    mul_div_assoc, mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]

/-- The test for arbitrary input coordinates. -/
theorem hit_centered (hs : 0 < s) (hu : 0 < u) (hsep : u * s < 1 / 2) :
    Hit s β a b u ↔
      let v := b - round b
      |v| ≤ u * s ∧
        2 * nearest (a + β * v) ≤ min 1 (2 * √(1 - (v / (u * s)) ^ 2) / (s / u)) :=
  (center s β a b u).2.trans (hit_iff_clipped hs hu (abs_sub_round b) hsep)

end
end GrossCrossings.Directional.SignFiberMetric
