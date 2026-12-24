import GrossCrossings.Directional.SignFiberGateNormalize

/-!
# Uniform normalization for nearby disk areas

The leading mass scales as x². The vertical part of the error scales as x,
and the other single-row losses scale as x². The overlap term may use
either the fixed majorant or the factor x³ from integration through 4u.
-/

namespace GrossCrossings.Directional.SignFiberGateArea

open Real SignFiberGateIntegral SignFiberGateNormalize
noncomputable section

variable {m k : ℕ} {u x τ Δ ε η p G : ℝ}

theorem A_area (k : ℕ) (hu : u ^ 2 = x / (π * M m)) :
    A m k u = x ^ 2 * (6 / π ^ 2 / (M m * 2 ^ k)) := by
  have hm := M_pos m
  rw [A, R, show u ^ 4 = (u ^ 2) ^ 2 by ring, hu]
  field_simp

/-- Exact scaling of the four error terms, with B the overlap multiplier. -/
theorem error_area_eq (k : ℕ) (hu : u ^ 2 = x / (π * M m)) (B Δ ε η : ℝ) :
    B * (192 / π ^ 4 * m * 4 ^ 4 / (M m * 2 ^ (2*k))) +
      R m k * (error u 4 Δ ε + 4608 * u ^ 4 * η) =
    6 / π ^ 2 / (M m * 2 ^ k) *
      (B * (8192 / π ^ 2 * m / 2 ^ k) + x * (8 * M m * Δ * (1 + ε)) +
       x ^ 2 * (128 / (3 * π) * ε) + x ^ 2 * (768 * η)) := by
  have hm := M_pos m
  rw [R, error, show u ^ 4 = (u ^ 2) ^ 2 by ring, hu, Nat.mul_comm 2 k, pow_mul]
  field_simp
  ring

theorem error_area {B : ℝ} (hx : 1/2 ≤ x) (hx' : x ≤ 2)
    (hu : u ^ 2 = x / (π * M m)) (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hB : B ≤ max 1 (x ^ 3)) (k : ℕ) :
    B * (192 / π ^ 4 * m * 4 ^ 4 / (M m * 2 ^ (2*k))) +
      R m k * (error u 4 Δ ε + 4608 * u ^ 4 * η) ≤
      A m k u * (4 * rel m k Δ ε η) := by
  have hm := M_pos m
  have h₁ : B ≤ 4 * x ^ 2 := by
    refine hB.trans (max_le ?_ ?_)
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_right hx' (sq_nonneg x)]
  have h₂ : x ≤ 4 * x ^ 2 := by nlinarith
  have h₃ : x ^ 2 ≤ 4 * x ^ 2 := by nlinarith [sq_nonneg x]
  rw [error_area_eq k hu, A_area k hu]
  calc
    _ ≤ 6 / π ^ 2 / (M m * 2 ^ k) *
        (4 * x ^ 2 * (8192 / π ^ 2 * m / 2 ^ k) + 4 * x ^ 2 * (8 * M m * Δ * (1 + ε)) +
         4 * x ^ 2 * (128 / (3 * π) * ε) + 4 * x ^ 2 * (768 * η)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right h₁ (by positivity))
        (mul_le_mul_of_nonneg_right h₂ (by positivity)))
        (mul_le_mul_of_nonneg_right h₃ (by positivity)))
        (mul_le_mul_of_nonneg_right h₃ (by positivity))
    _ = _ := by unfold rel; ring

/-- Area-uniform version of the fixed overlap estimate. -/
theorem normalize_area (hx : 1/2 ≤ x) (hx' : x ≤ 2) (hu : u ^ 2 = x / (π * M m))
    (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hp : |p - R m k * (6 * u ^ 4 / τ ^ 3 * G)| ≤
      192 / π ^ 4 * m * 4 ^ 4 / (M m * 2 ^ (2*k)) +
        R m k * (error u 4 Δ ε + 4608 * u ^ 4 * η)) :
    |p - A m k u / τ ^ 3 * G| ≤ A m k u * (4 * rel m k Δ ε η) := by
  have he := error_area hx hx' hu hΔ hε hη (le_max_left 1 (x ^ 3)) k
  rw [one_mul] at he
  rw [← mul_assoc, ← mul_div_assoc] at hp
  exact hp.trans he

/-- The same conclusion includes the area-dependent overlap majorant. -/
theorem normalize_area_cubic (hx : 1/2 ≤ x) (hx' : x ≤ 2) (hu : u ^ 2 = x / (π * M m))
    (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hp : |p - R m k * (6 * u ^ 4 / τ ^ 3 * G)| ≤
      x ^ 3 * (192 / π ^ 4 * m * 4 ^ 4 / (M m * 2 ^ (2*k))) +
        R m k * (error u 4 Δ ε + 4608 * u ^ 4 * η)) :
    |p - A m k u / τ ^ 3 * G| ≤ A m k u * (4 * rel m k Δ ε η) := by
  rw [← mul_assoc, ← mul_div_assoc] at hp
  exact hp.trans (error_area hx hx' hu hΔ hε hη (le_max_right 1 (x ^ 3)) k)

end
end GrossCrossings.Directional.SignFiberGateArea
