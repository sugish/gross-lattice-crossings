import Mathlib.Data.Int.ModEq
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arithmetic and exponent checks for the almost-prime strips

These checks cover the integral polynomial and the numerical inequalities.
The analytic estimates, the integral enclosures and the sieve theorems
are separate inputs on paper.
-/

namespace GrossCrossings.Directional.StripAlmost

def G (r : ℤ) : ℤ := 13 * r ^ 4 + 2 * r ^ 2 - 3

def q (r : ℤ) : ℤ := G r / 12

def N (r t j : ℤ) : ℤ :=
  3 * q r ^ 2 + (r + t - 4 * j) * q r - ((r + t) / 2) ^ 2

def Row (r t : ℤ) : Prop :=
  (r ≡ 31 [ZMOD 288] ∧ t = 1) ∨ (r ≡ 5 [ZMOD 288] ∧ t = -1)

/-- The modulus 144 keeps a full residue modulo 12 after division. -/
theorem row_quotient {r t : ℤ} (h : Row r t) :
    G r = 12 * q r ∧ q r ≡ 9 [ZMOD 12] ∧ Odd (q r) ∧ 3 ∣ q r := by
  have hG : G r ≡ 108 [ZMOD 144] := by
    rcases h with ⟨hr, _⟩ | ⟨hr, _⟩
    all_goals
      have e := hr.of_dvd (show (144 : ℤ) ∣ 288 by decide)
      exact ((((e.pow 4).mul_left 13).add ((e.pow 2).mul_left 2)).sub
        (Int.ModEq.refl 3)).trans (by decide)
  unfold Int.ModEq at hG
  unfold q
  refine ⟨?_, ?_, ⟨G r / 24, ?_⟩, ?_⟩
  all_goals try unfold Int.ModEq
  all_goals omega

/-- The discriminant is 11 modulo 12 for every integer in either row. -/
theorem row_discriminant {r t : ℤ} (h : Row r t) (j : ℤ) :
    N r t j ≡ 11 [ZMOD 12] ∧ IsCoprime (N r t j) 6 := by
  have hq := (row_quotient h).2.1
  have hv : ((r + t) / 2) ^ 2 ≡ 4 [ZMOD 12] := by
    rcases h with ⟨hr, rfl⟩ | ⟨hr, rfl⟩
    · have e : (r + 1) / 2 ≡ 4 [ZMOD 12] := by unfold Int.ModEq at *; omega
      exact (e.pow 2).trans (by decide)
    · have e : (r + -1) / 2 ≡ 2 [ZMOD 12] := by unfold Int.ModEq at *; omega
      exact (e.pow 2).trans (by decide)
  have hu : (r + t - 4 * j) * q r ≡ 0 [ZMOD 12] := by
    apply (hq.mul_left _).trans
    rcases h with ⟨hr, rfl⟩ | ⟨hr, rfl⟩ <;> unfold Int.ModEq at * <;> omega
  have e : N r t j ≡ 11 [ZMOD 12] :=
    ((((hq.pow 2).mul_left 3).add hu).sub hv).trans (by decide)
  refine ⟨e, -1, 2 * (N r t j / 12 + 1), ?_⟩
  unfold Int.ModEq at e
  omega

/-- The row formula agrees exactly with the polynomial used for the trace sum. -/
theorem row_identity {r t : ℤ} (h : Row r t) (j : ℤ) :
    48 * N r t j =
    G r ^ 2 + 4 * (r + t) * G r - 12 * (r + t) ^ 2 - 16 * j * G r := by
  have he : r + t = 2 * ((r + t) / 2) := by
    rcases h with ⟨hr, rfl⟩ | ⟨hr, rfl⟩ <;> unfold Int.ModEq at * <;> omega
  unfold N
  rw [(row_quotient h).1]
  generalize (r + t) / 2 = v at he ⊢
  rw [he]
  ring

/-- Every term is coprime to the step 4q, including for composite q.
The Bézout identity below eliminates the common factors without factoring q. -/
theorem row_coprime {r t : ℤ} (h : Row r t) (j : ℤ) :
    IsCoprime (N r t j) (4 * q r) := by
  let z := (13 * r ^ 2 + 15) * (r - t)
  let B := 36 * q r - 6 * (r + t) * z + z ^ 2 * (3 * q r + (r + t) - 4 * j)
  have hz : 12 * q r - (r + t) * z = 12 := by
    rw [← (row_quotient h).1]
    dsimp only [z, G]
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> ring
  have he : r + t = 2 * ((r + t) / 2) := by
    rcases h with ⟨hr, rfl⟩ | ⟨hr, rfl⟩ <;> unfold Int.ModEq at * <;> omega
  have hb : B * (4 * q r) - 4 * z ^ 2 * N r t j = 144 := by
    rw [show (144 : ℤ) = (12 * q r - (r + t) * z) ^ 2 by rw [hz]; norm_num]
    dsimp only [N, B]
    generalize (r + t) / 2 = v at he ⊢
    rw [he]
    ring
  let w := N r t j / 12 + 1
  have hw : 12 * w = N r t j + 1 := by
    have e := (row_discriminant h j).1
    unfold Int.ModEq at e
    dsimp only [w]
    omega
  refine ⟨-4 * z ^ 2 * w ^ 2 - (N r t j + 2), B * w ^ 2, ?_⟩
  linear_combination w ^ 2 * hb + (12 * w + N r t j + 1) * hw

/-- The three errors of (5) save at least 1/12000 in the exponent
with the strictly admissible choice τ = 26/625. -/
theorem trace_margins {η : ℝ} (hl : 999 / 1000 ≤ η) (hu : η ≤ 1) :
    let θ : ℝ := 1036 / 1000
    let τ : ℝ := 26 / 625
    24 / 25 < η ∧ η ≤ 1 ∧ 1 ≤ θ ∧ θ < 8 / 9 * (η + 1 / 6) ∧
    0 < τ ∧ τ < 1 / 24 ∧
    2 - η * τ + 1 / 12000 < 1 + η ∧
    5 / 6 + θ * (7 / 6 - τ) + 1 / 12000 < 1 + η ∧
    θ + 1 / 2 + 1 / 12000 < 1 + η := by
  dsimp
  repeat' first | constructor | linarith

/-- Cutoffs for the square discard and the maximum multiplicity of seven. -/
theorem sieve_cutoffs {η : ℝ} (hl : 999 / 1000 ≤ η) :
    let a : ℝ := 195 / 1000
    let b : ℝ := 1025 / 1000
    let c : ℝ := 9989 / 10000
    let θ : ℝ := 1036 / 1000
    0 < a ∧ a < c ∧ c < b ∧ b < θ ∧ c < η ∧ 8 * c + a > 8 ∧
    4 < θ / a ∧ θ / a < 6 ∧ θ - 3 * a < c := by
  dsimp
  norm_num
  linarith

/-- Comparison of the two rational enclosures for the scaled sieve integrals. -/
theorem sieve_margin :
    (8 : ℝ) / (1025 / 1000) - 1 + (177631 / 100000) / (148998 / 100000) <
      79971 / 10000 ∧ (79971 : ℝ) / 10000 < 8 := by
  norm_num

/-- A concrete level for the other, quadratic strip at η = 1/10. -/
theorem quadratic_strip :
    let η : ℝ := 1 / 10
    let θ : ℝ := 137 / 50
    let δ : ℝ := 74267 / 1000000
    0 < η ∧ η < 2 / 5 * (3 - 8 / (3 - δ)) ∧
    8 / (3 - δ) < θ ∧ θ < 3 - 5 * η / 2 ∧
    θ + 1 - η / 2 < 4 - 3 * η ∧ 3 - η < 4 - 3 * η ∧
    367 / 100 < 4 - 3 * η ∧ 3665 / 1000 < 4 - 3 * η ∧
    5 / 2 - 2 * η < 4 - 3 * η ∧ 383 / 100 - 2 * η < 4 - 3 * η := by
  norm_num

end GrossCrossings.Directional.StripAlmost
