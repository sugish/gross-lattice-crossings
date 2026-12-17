import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Arithmetic of the nonzero rounding harmonics

All modular assertions are written as integer divisibilities.
Inverses, when used, are specified by congruences. The oscillatory
sum estimates and the Poisson steps are not formalized here.
-/

namespace GrossCrossings.Directional.StripHarmonic
noncomputable section

def H {R : Type*} [CommRing R] (q r a c : R) : R :=
  q * (4 * a ^ 2 * r ^ 2 + 2 * a * r * c + c ^ 2)

def residual (q r K a c f : ℤ) : ℤ := q * (2 * a * r * K + K ^ 2 * f + 2 * K * c)

theorem offset (r n u K B : ℤ) :
    r * (K * n + B) - K * (r * n + u) = r * B - K * u := by ring

/-- A single equality gives both required congruences. -/
theorem exact_split {q r K a b c f : ℤ} (hc : c = r * b - K * f) :
    H q r a c + f * residual q r K a c f =
      r ^ 2 * (q * (4 * a ^ 2 + 2 * a * b + b ^ 2)) := by
  rw [hc]
  unfold H residual
  ring

theorem congruences (q r n u K a B : ℤ) :
    let f := r * n + u
    let b := K * n + B
    let c := r * B - K * u
    f ∣ H q r a c - r ^ 2 * (q * (4 * a ^ 2 + 2 * a * b + b ^ 2)) ∧
    r ^ 2 ∣ H q r a c + f * residual q r K a c f := by
  intro f b c
  have h := exact_split (q := q) (a := a) (offset r n u K B).symm
  change H q r a c + f * residual q r K a c f =
      r ^ 2 * (q * (4 * a ^ 2 + 2 * a * b + b ^ 2)) at h
  exact ⟨⟨-residual q r K a c f, by linarith⟩, ⟨_, h⟩⟩

theorem inverse_phase {q r K a b c f v : ℤ} (hc : c = r * b - K * f)
    (hv : r ^ 2 ∣ v * f - 1) :
    r ^ 2 ∣ -v * H q r a c - residual q r K a c f := by
  obtain ⟨w, hw⟩ := hv
  refine ⟨w * residual q r K a c f - v * (q * (4 * a ^ 2 + 2 * a * b + b ^ 2)), ?_⟩
  calc
    _ = (v * f - 1) * residual q r K a c f -
        v * (H q r a c + f * residual q r K a c f) := by ring
    _ = _ := by rw [hw, exact_split hc]; ring

/-- A and A' represent the inverse classes of 4a and 4a'. With K=2k
the discarded part of this phase numerator is a multiple of r².
The second term retained on the right is independent of f and u. -/
theorem paired_phase {a a' A A' r : ℤ} (q k B B' f u : ℤ)
    (ha : r ^ 2 ∣ 4 * a * A - 1) (ha' : r ^ 2 ∣ 4 * a' * A' - 1) :
    let K := 2 * k
    let ℓ := q * K ^ 2 * (A - A')
    r ^ 2 ∣ A * residual q r K a (r * B - K * u) f -
      A' * residual q r K a' (r * B' - K * u) f -
      (ℓ * (f - 2 * u) + 2 * q * r * K * (A * B - A' * B')) := by
  dsimp only
  unfold residual
  obtain ⟨w, hw⟩ := dvd_sub ha ha'
  refine ⟨q * r * k * w, ?_⟩
  calc
    _ = q * r * k * ((4 * a * A - 1) - (4 * a' * A' - 1)) := by ring
    _ = _ := by rw [hw]; ring

private theorem single_real {r a f U : ℝ} (q K B u : ℝ)
    (hr : r ≠ 0) (ha : a ≠ 0) (hf : f ≠ 0) (hU : U ≠ 0) :
    H q r a (r * B - K * u) / (4 * a * r ^ 2 * f) =
      (q / (4 * U)) / (f / U) *
      (a * ((1 + B / a) ^ 2 + 3) - 2 * K * (1 + B / a) * (u / r) +
        K ^ 2 * (1 / a) * (u / r) ^ 2) := by
  unfold H
  field_simp
  ring

theorem phase_difference {r a a' f U : ℝ} (q K B B' u : ℝ)
    (hr : r ≠ 0) (ha : a ≠ 0) (ha' : a' ≠ 0) (hf : f ≠ 0) (hU : U ≠ 0) :
    let z := u / r
    let C := 1 + B / a
    let C' := 1 + B' / a'
    let D₀ := a * (C ^ 2 + 3) - a' * (C' ^ 2 + 3)
    let D₁ := -2 * K * (C - C')
    let D₂ := K ^ 2 * (1 / a - 1 / a')
    H q r a (r * B - K * u) / (4 * a * r ^ 2 * f) -
      H q r a' (r * B' - K * u) / (4 * a' * r ^ 2 * f) =
      (q / (4 * U)) / (f / U) * (D₀ + D₁ * z + D₂ * z ^ 2) := by
  dsimp only
  rw [single_real q K B u hr ha hf hU, single_real q K B' u hr ha' hf hU]
  ring

theorem frequency_shift {r D : ℝ} (h ℓ u U : ℝ) (hr : r ≠ 0) (hD : D ≠ 0) :
    let h₀ := D * ℓ / r
    h * u / (r * D) - 2 * ℓ * u / r ^ 2 =
      -ℓ * u / r ^ 2 + (h - h₀) * (u / r) / D ∧
    U / r * (ℓ / r - h / D) = -(U / r) * ((h - h₀) / D) := by
  dsimp only
  constructor <;> field_simp <;> ring

/-- The quadratic coefficient in the numerator of T(u) is independent
of both offsets. Here x and y stand for a/g and a'/g. -/
theorem local_quadratic (q r K a a' B B' x y u : ℤ) :
    x * H q r a' (r * B' - K * u) - y * H q r a (r * B - K * u) =
      q * K ^ 2 * (x - y) * u ^ 2 -
      2 * q * r * K * (x * (a' + B') - y * (a + B)) * u +
      (x * H q r a' (r * B') - y * H q r a (r * B)) := by
  unfold H
  ring

/-- Exponent bookkeeping with u, α₀ and κ the exponents of U, A₀
and |K| respectively. Subpower factors are suppressed. Keeping the
common dependence on u gives a slightly sharper bound for X. -/
theorem harmonic_powers {u α₀ κ : ℝ}
    (hu : 2989 / 1000 ≤ u) (hv : u ≤ 3008 / 1000)
    (ha : 99 / 100 ≤ α₀) (hb : α₀ ≤ u - 1999 / 1000)
    (hk : 0 ≤ κ) (hl : κ ≤ 1 / 1000) :
    let α := u - 1999 / 1000
    let Q := 4 - u
    let X := max 0 (Q + 84 / 100 + 2 * (α - α₀))
    let J := Q + κ + 20 / 100 - α₀
    let loss := 2 * (α₀ + α) - u
    99 / 100 ≤ α ∧ α ≤ 1009 / 1000 ∧
    992 / 1000 ≤ Q ∧ Q ≤ 1011 / 1000 ∧
    183 / 1000 ≤ J ∧ J ≤ 222 / 1000 ∧
    X ≤ 187 / 100 ∧ max X J + 1 - u ≤ -(138 / 1000) ∧
    Q + 2 * κ + 84 / 100 - 2 * α₀ ≤ -(127 / 1000) ∧
    loss ≤ 1028 / 1000 ∧
    loss - (84 / 100 + 20 / 100) ≤ -(12 / 1000) ∧
    loss - 1032 / 1000 ≤ -(4 / 1000) ∧
    (2 : ℝ) * (1 / 1000) < 3 / 1000 ∧ (3 : ℝ) / 1000 < 4 / 1000 := by
  dsimp only
  have hx : max 0 (4 - u + 84 / 100 + 2 * (u - 1999 / 1000 - α₀)) ≤ u - 1138 / 1000 :=
    max_le (by linarith) (by linarith)
  have hj : 4 - u + κ + 20 / 100 - α₀ ≤ 222 / 1000 := by linarith
  have hm := max_le hx (show 4 - u + κ + 20 / 100 - α₀ ≤ u - 1138 / 1000 by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end
end GrossCrossings.Directional.StripHarmonic
