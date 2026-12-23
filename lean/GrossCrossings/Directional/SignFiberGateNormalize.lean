import GrossCrossings.Directional.SignFiberGateIntegral

/-!
# Normalizing the four-radius estimate on a dyadic band

The overlap loss and the single-row error are measured against the same
mass, before multiplying by the probability of the free-sign count.
All four coefficients are exact. The limit uses only the four indicated
vanishing scales.
-/

namespace GrossCrossings.Directional.SignFiberGateNormalize

open Filter Topology Real SignFiberGateIntegral
noncomputable section

def M (m : ℕ) : ℝ := 2 ^ (m - 1)

def R (m k : ℕ) : ℝ := M m / 2 ^ k

def A (m k : ℕ) (u : ℝ) : ℝ := R m k * (6 * u ^ 4)

def rel (m k : ℕ) (Δ ε η : ℝ) : ℝ :=
  8192 / π ^ 2 * m / 2 ^ k + 8 * M m * Δ * (1 + ε) + 128 / (3 * π) * ε + 768 * η

variable {m k : ℕ} {u τ Δ ε η p : ℝ}

theorem M_pos (m : ℕ) : 0 < M m := by unfold M; positivity

theorem A_eq (k : ℕ) (hu : u ^ 2 = 1 / (π * M m)) :
    A m k u = 6 / π ^ 2 / (M m * 2 ^ k) := by
  have hm := M_pos m
  rw [A, R, show u ^ 4 = (u ^ 2) ^ 2 by ring, hu]
  field_simp

theorem A_pos (k : ℕ) (hu : u ^ 2 = 1 / (π * M m)) : 0 < A m k u := by
  rw [A_eq k hu]
  have := M_pos m
  positivity

/-- Decompose the normalized error into overlap, vertical discrepancy,
conditional horizontal error and displacement of the threshold. -/
theorem error_eq (k : ℕ) (hu : u ^ 2 = 1 / (π * M m)) (Δ ε η : ℝ) :
    192 / π ^ 4 * m * 4 ^ 4 / (M m * 2 ^ (2*k)) +
      R m k * (error u 4 Δ ε + 4608 * u ^ 4 * η) = A m k u * rel m k Δ ε η := by
  have hm := M_pos m
  rw [A_eq k hu, R, error, rel, show u ^ 4 = (u ^ 2) ^ 2 by ring, hu,
    Nat.mul_comm 2 k, pow_mul]
  field_simp
  ring

/-- A shape cutoff may multiply the main term by an arbitrary value G. -/
theorem normalize_cut {G : ℝ} (hu : u ^ 2 = 1 / (π * M m))
    (hp : |p - R m k * (6 * u ^ 4 / τ ^ 3 * G)| ≤
      192 / π ^ 4 * m * 4 ^ 4 / (M m * 2 ^ (2*k)) +
        R m k * (error u 4 Δ ε + 4608 * u ^ 4 * η)) :
    |p - A m k u / τ ^ 3 * G| ≤ A m k u * rel m k Δ ε η := by
  rw [error_eq k hu, ← mul_assoc, ← mul_div_assoc] at hp
  exact hp

theorem normalize (hu : u ^ 2 = 1 / (π * M m))
    (hp : |p - R m k * (6 * u ^ 4 / τ ^ 3)| ≤
      192 / π ^ 4 * m * 4 ^ 4 / (M m * 2 ^ (2*k)) +
        R m k * (error u 4 Δ ε + 4608 * u ^ 4 * η)) :
    |p - A m k u / τ ^ 3| ≤ A m k u * rel m k Δ ε η := by
  rw [error_eq k hu, ← mul_div_assoc] at hp
  exact hp

theorem rel_tendsto {α : Type*} {L : Filter α} {m k : α → ℕ} {Δ ε η : α → ℝ}
    (h₀ : Tendsto (fun i => (m i : ℝ) / 2 ^ k i) L (𝓝 0))
    (hΔ : Tendsto (fun i => M (m i) * Δ i) L (𝓝 0))
    (hε : Tendsto ε L (𝓝 0)) (hη : Tendsto η L (𝓝 0)) :
    Tendsto (fun i => rel (m i) (k i) (Δ i) (ε i) (η i)) L (𝓝 0) := by
  have h₁ := h₀.const_mul (8192 / π ^ 2)
  have h₂ := (hΔ.const_mul 8).mul (hε.const_add 1)
  have h₃ := hε.const_mul (128 / (3 * π))
  have h₄ := hη.const_mul 768
  simpa only [rel, mul_div_assoc, mul_assoc, mul_zero, zero_mul, zero_add, add_zero]
    using (((h₁.add h₂).add h₃).add h₄)

end
end GrossCrossings.Directional.SignFiberGateNormalize
