import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith

/-!
# Obstructions from finite sampling

The ratio of consecutive falling factorial moments detects the maximum
score. A lower bound on each positive atom then puts a lower bound on
the moment itself. For the mass of the perfect event, a separate obstruction
already applies below half the smallest sample weight.
-/

namespace GrossCrossings.Directional.ThreeSampling

open Finset

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- Unnormalized in the weights. When they sum to one this is the
expectation of the number of ordered distinct r-tuples. -/
def F (w : Ω → ℝ) (Y : Ω → ℕ) (r : ℕ) : ℝ :=
  ∑ ω, w ω * ((Y ω).descFactorial r : ℝ)

variable {w : Ω → ℝ} {Y : Ω → ℕ} {r : ℕ} {a D : ℝ}

/-- At a maximizer the next factor bounds the moment ratio, with natural
subtraction so the formula also holds on scores below r. -/
theorem ratio_bound (hw : ∀ ω, 0 ≤ w ω)
    (ω : Ω) (hmax : ∀ i, Y i ≤ Y ω) (r : ℕ) :
    F w Y (r+1) ≤ ((Y ω - r : ℕ) : ℝ) * F w Y r := by
  unfold F
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Nat.descFactorial_succ, Nat.cast_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right (hmax i) _))
    (mul_nonneg (hw i) (Nat.cast_nonneg _))

/-- A positive r-th moment and a ratio bound force a large individual score. -/
theorem witness (hw : ∀ ω, 0 ≤ w ω) (hf : 0 < F w Y r)
    (hratio : D * F w Y r ≤ F w Y (r+1)) :
    ∃ ω, D + r ≤ (Y ω : ℝ) ∧ r ≤ Y ω := by
  have he : ∃ i, r ≤ Y i := by
    by_contra! hn
    have hz : F w Y r = 0 := by
      refine sum_eq_zero fun i _ => ?_
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr (hn i)]
    exact hf.ne' hz
  obtain ⟨i, hi⟩ := he
  obtain ⟨ω, _, hω⟩ := exists_max_image univ Y ⟨i, mem_univ i⟩
  have hr : r ≤ Y ω := hi.trans (hω i (mem_univ i))
  have h := (le_of_mul_le_mul_right
    (hratio.trans (ratio_bound hw ω (fun j => hω j (mem_univ j)) r)) hf)
  rw [Nat.cast_sub hr] at h
  exact ⟨ω, le_sub_iff_add_le.mp h, hr⟩

/-- Even the smallest of the r factors is at least D+1. -/
theorem lower_succ (ha : 0 < a) (hw : ∀ ω, a ≤ w ω) (hD : 0 ≤ D)
    (hf : 0 < F w Y r) (hratio : D * F w Y r ≤ F w Y (r+1)) :
    a * (D+1)^r ≤ F w Y r := by
  have hw' : ∀ ω, 0 ≤ w ω := fun ω => ha.le.trans (hw ω)
  obtain ⟨ω, hω, hr⟩ := witness hw' hf hratio
  have hs : D + 1 ≤ ((Y ω + 1 - r : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : r ≤ Y ω + 1), Nat.cast_add, Nat.cast_one]
    linarith
  have hp : (D+1)^r ≤ ((Y ω).descFactorial r : ℝ) := by
    refine (pow_le_pow_left₀ (by linarith : 0 ≤ D+1) hs r).trans ?_
    exact_mod_cast Nat.pow_sub_le_descFactorial (Y ω) r
  refine (mul_le_mul (hw ω) hp (by positivity) (hw' ω)).trans ?_
  exact single_le_sum (f := fun j => w j * ((Y j).descFactorial r : ℝ))
    (fun j _ => mul_nonneg (hw' j) (Nat.cast_nonneg _)) (mem_univ ω)

theorem lower (ha : 0 < a) (hw : ∀ ω, a ≤ w ω) (hD : 0 ≤ D)
    (hf : 0 < F w Y r) (hratio : D * F w Y r ≤ F w Y (r+1)) :
    a * D^r ≤ F w Y r := by
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD (by linarith : D ≤ D+1) r)
    ha.le).trans (lower_succ ha hw hD hf hratio)

/-- Test incompatible bounds at two consecutive orders directly. -/
theorem incompatible {U V : ℝ} (ha : 0 < a) (hw : ∀ ω, a ≤ w ω) (hD : 0 ≤ D)
    (hgap : U < a * (D+1)^r) (hnext : D * U ≤ V) (hf : 0 < F w Y r)
    (hupper : F w Y r ≤ U) (hlower : V ≤ F w Y (r+1)) : False := by
  have hratio := (mul_le_mul_of_nonneg_left hupper hD).trans (hnext.trans hlower)
  exact (hgap.not_ge ((lower_succ ha hw hD hf hratio).trans hupper))

/-- The probability of all M labels hitting, for probability weights. -/
def perfect (w : Ω → ℝ) (Y : Ω → ℕ) (M : ℕ) : ℝ :=
  ∑ ω, if Y ω = M then w ω else 0

theorem perfect_gap (ha : 0 < a) (hw : ∀ ω, a ≤ w ω) (Y : Ω → ℕ) (M : ℕ) :
    perfect w Y M = 0 ∨ a ≤ perfect w Y M := by
  by_cases h : ∃ ω, Y ω = M
  · obtain ⟨ω, hω⟩ := h
    right
    have hsum : (if Y ω = M then w ω else 0) ≤ perfect w Y M := by
      refine single_le_sum (f := fun i => if Y i = M then w i else (0 : ℝ)) ?_ (mem_univ ω)
      intro i _
      split
      · exact ha.le.trans (hw i)
      · exact le_rfl
    rw [if_pos hω] at hsum
    exact (hw ω).trans hsum
  · left
    exact sum_eq_zero fun ω _ => if_neg fun hω => h ⟨ω, hω⟩

/-- A target at or below half an atom has relative error at least one. -/
theorem perfect_relative (ha : 0 < a) (hw : ∀ ω, a ≤ w ω) (Y : Ω → ℕ) (M : ℕ)
    {q : ℝ} (hq : 0 < q) (hsmall : q ≤ a/2) :
    1 ≤ |perfect w Y M - q| / q := by
  rw [le_div_iff₀ hq, one_mul]
  rcases perfect_gap ha hw Y M with hz | hl
  · simp [hz, abs_of_pos hq]
  · exact le_trans (by linarith : q ≤ perfect w Y M - q) (le_abs_self _)

end

end GrossCrossings.Directional.ThreeSampling
