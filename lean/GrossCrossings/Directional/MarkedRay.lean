import Mathlib.Data.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A common direction for two coset minima

In a basis beginning with a primitive vector of unit length, the shifts
of its k-fold multiple have coordinates (k + Nm, Nn). For each fixed
shift, the excess of its squared length over k² is affine in k. This
makes just the larger of two positive multiples decisive, including
when several vectors minimize in one of the classes.
-/

namespace GrossCrossings.Directional.MarkedRay

/-- Squared length for the basis (1,0), (-x,y). -/
def normSq (N x y k : ℝ) (m n : ℤ) : ℝ :=
  (k + N * m - N * n * x) ^ 2 + (N * n * y) ^ 2

def Shortest (N x y k : ℝ) : Prop :=
  ∀ m n : ℤ, k ^ 2 ≤ normSq N x y k m n

def Strict (N x y k : ℝ) : Prop :=
  ∀ m n : ℤ, m ≠ 0 ∨ n ≠ 0 → k ^ 2 < normSq N x y k m n

def Minimum (N x y k s : ℝ) : Prop :=
  IsLeast {z | ∃ m n : ℤ, normSq N x y k m n = z} s

variable {N x y k l s t : ℝ}

private theorem interpolate (N x y k l : ℝ) (m n : ℤ) :
    l * (normSq N x y k m n - k ^ 2) =
      (l - k) * normSq N x y 0 m n + k * (normSq N x y l m n - l ^ 2) := by
  unfold normSq
  ring

private theorem shift_nonneg (N x y : ℝ) (m n : ℤ) :
    0 ≤ normSq N x y 0 m n :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem Shortest.of_le (h : Shortest N x y l) (hk : 0 < k) (hkl : k ≤ l) :
    Shortest N x y k := by
  intro m n
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (hk.trans_le hkl)
  rw [interpolate N x y k l]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hkl) (shift_nonneg _ _ _ _ _))
    (mul_nonneg hk.le (sub_nonneg.mpr (h m n)))

theorem Strict.of_le (h : Strict N x y l) (hk : 0 < k) (hkl : k ≤ l) :
    Strict N x y k := by
  intro m n hmn
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (hk.trans_le hkl).le
  rw [interpolate N x y k l]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hkl) (shift_nonneg _ _ _ _ _))
    (mul_pos hk (sub_pos.mpr (h m n hmn)))

/-- Even on the boundary of the region for l, the smaller positive
multiple k lies strictly inside its own region. -/
theorem Shortest.strict_of_lt (h : Shortest N x y l) (hN : 0 < N) (hy : 0 < y)
    (hk : 0 < k) (hkl : k < l) : Strict N x y k := by
  intro m n hmn
  have hp : 0 < normSq N x y 0 m n := by
    by_cases hn : n = 0
    · have hm : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hmn.resolve_right (not_not.mpr hn))
      simpa [normSq, hn] using sq_pos_of_ne_zero (mul_ne_zero hN.ne' hm)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero
        (mul_ne_zero (mul_ne_zero hN.ne' (Int.cast_ne_zero.mpr hn)) hy.ne'))
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (hk.trans hkl).le
  rw [interpolate N x y k l]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hkl) hp)
    (mul_nonneg hk.le (sub_nonneg.mpr (h m n)))

theorem shortest_max_iff (hk : 0 < k) (hl : 0 < l) :
    Shortest N x y (max k l) ↔ Shortest N x y k ∧ Shortest N x y l := by
  constructor
  · exact fun h => ⟨h.of_le hk (le_max_left _ _), h.of_le hl (le_max_right _ _)⟩
  · rintro ⟨h, h'⟩
    rcases le_total k l with hkl | hlk
    · rwa [max_eq_right hkl]
    · rwa [max_eq_left hlk]

theorem strict_max_iff (hk : 0 < k) (hl : 0 < l) :
    Strict N x y (max k l) ↔ Strict N x y k ∧ Strict N x y l := by
  constructor
  · exact fun h => ⟨h.of_le hk (le_max_left _ _), h.of_le hl (le_max_right _ _)⟩
  · rintro ⟨h, h'⟩
    rcases le_total k l with hkl | hlk
    · rwa [max_eq_right hkl]
    · rwa [max_eq_left hlk]

theorem Shortest.minimum (h : Shortest N x y k) : Minimum N x y k (k ^ 2) := by
  refine ⟨⟨0, 0, by simp [normSq]⟩, ?_⟩
  rintro _ ⟨m, n, rfl⟩
  exact h m n

/-- The ratio is independent of the choice of minimizing vectors. -/
theorem minima_ratio (hk : 0 < k) (hl : 0 < l) (h : Shortest N x y (max k l))
    (hs : Minimum N x y k s) (ht : Minimum N x y l t) :
    max s t / min s t = (max k l) ^ 2 / (min k l) ^ 2 := by
  obtain ⟨u, v⟩ := (shortest_max_iff hk hl).mp h
  rw [IsLeast.unique hs u.minimum, IsLeast.unique ht v.minimum]
  rcases le_total k l with hkl | hlk
  · have hs : k ^ 2 ≤ l ^ 2 := by nlinarith
    rw [max_eq_right hs, min_eq_left hs, max_eq_right hkl, min_eq_left hkl]
  · have hs : l ^ 2 ≤ k ^ 2 := by nlinarith
    rw [max_eq_left hs, min_eq_right hs, max_eq_left hlk, min_eq_right hlk]

/-- The coordinate convention in the strip test uses the opposite sign of n. -/
theorem shortest_iff_shifts (hN : 0 < N) :
    Shortest N x y k ↔ ∀ m n : ℤ,
      (k / N) ^ 2 ≤ (k / N + m + n * x) ^ 2 + (n * y) ^ 2 := by
  have scale (m n : ℤ) : N ^ 2 *
      ((k / N + (m : ℝ) + (n : ℝ) * x) ^ 2 + ((n : ℝ) * y) ^ 2) =
      normSq N x y k m (-n) := by
    unfold normSq
    rw [Int.cast_neg]
    field_simp
    ring
  have unit : N ^ 2 * (k / N) ^ 2 = k ^ 2 := by
    rw [← mul_pow, mul_div_cancel₀ _ hN.ne']
  constructor
  · intro h m n
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hN)).mp
    rw [scale, unit]
    exact h m (-n)
  · intro h m n
    have e := mul_le_mul_of_nonneg_left (h m (-n)) (sq_nonneg N)
    rwa [scale, unit, neg_neg] at e

end GrossCrossings.Directional.MarkedRay
