import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GrossCrossings

/-- Every residue has enough positive representatives in `a² ≤ p * d`.
The square of the strict lower bound is stated over the naturals. -/
theorem congruent_parameters_of_le (p d r : ℕ) (hd : 0 < d) (hdp : d ≤ p) :
    ∃ A : Finset ℕ,
      (∀ a ∈ A, 0 < a ∧ a ^ 2 ≤ p * d ∧ a % d = r % d) ∧
      p < d * (2 * A.card) ^ 2 := by
  let T := Nat.sqrt (p / d)
  have hT : 1 ≤ T := by
    apply Nat.le_sqrt'.mpr
    exact (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdp)
  have hsize : T ^ 2 * d ≤ p :=
    (Nat.le_div_iff_mul_le hd).mp (Nat.sqrt_le' _)
  have hnext : p < (T + 1) ^ 2 * d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_sqrt' _)
  let s := if r % d = 0 then d else r % d
  have hs : 0 < s ∧ s ≤ d ∧ s % d = r % d := by
    by_cases h : r % d = 0
    · simp [s, h, hd]
    · have hlt := Nat.mod_lt r hd
      simp [s, h, Nat.pos_of_ne_zero h, Nat.le_of_lt hlt]
  let f := fun k : ℕ => k * d + s
  have hf : Function.Injective f := by
    intro k l heq
    have hh : k * d = l * d := Nat.add_right_cancel heq
    exact Nat.eq_of_mul_eq_mul_right hd hh
  refine ⟨(Finset.range T).image f, ?_, ?_⟩
  · intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    have hkT : k + 1 ≤ T := Finset.mem_range.mp hk
    have hb : f k ≤ T * d := calc
      f k ≤ k * d + d := Nat.add_le_add_left hs.2.1 _
      _ = (k + 1) * d := by ring
      _ ≤ T * d := Nat.mul_le_mul_right d hkT
    refine ⟨hs.1.trans_le (Nat.le_add_left s (k * d)), ?_, ?_⟩
    · calc
        f k ^ 2 ≤ (T * d) ^ 2 := Nat.pow_le_pow_left hb 2
        _ = (T ^ 2 * d) * d := by ring
        _ ≤ p * d := Nat.mul_le_mul_right d hsize
    · simpa only [f, Nat.mul_add_mod_self_right] using hs.2.2
  · rw [Finset.card_image_of_injective _ hf, Finset.card_range]
    calc
      p < (T + 1) ^ 2 * d := hnext
      _ ≤ (2 * T) ^ 2 * d := Nat.mul_le_mul_right d (Nat.pow_le_pow_left (by omega) 2)
      _ = d * (2 * T) ^ 2 := Nat.mul_comm _ _

/-- The parameter-count estimate in the small-minimum range of the paper. -/
theorem exists_many_congruent_parameters (p d r : ℕ) (_hp : 100 < p)
    (hd : 0 < d) (hsmall : d ^ 4 ≤ p) :
    ∃ A : Finset ℕ,
      (∀ a ∈ A, 0 < a ∧ a ^ 2 ≤ p * d ∧ a % d = r % d) ∧
      p < d * (2 * A.card) ^ 2 :=
  congruent_parameters_of_le p d r hd ((Nat.le_self_pow (by decide) _).trans hsmall)

/-- Convert the strict integer inequality to the literal real square-root bound. -/
theorem half_sqrt_lt_of_count {p d c : ℕ} (hd : 0 < d)
    (h : p < d * (2 * c) ^ 2) :
    (1 / 2 : ℝ) * Real.sqrt ((p : ℝ) / d) < c := by
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  have hh : (p : ℝ) < (d : ℝ) * (2 * (c : ℝ)) ^ 2 := by exact_mod_cast h
  have hb : (p : ℝ) / (d : ℝ) < (2 * (c : ℝ)) ^ 2 :=
    (div_lt_iff₀ hdp).mpr (by simpa [mul_comm] using hh)
  have hroot := Real.sqrt_lt_sqrt (show 0 ≤ (p : ℝ) / (d : ℝ) by positivity) hb
  rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (c : ℝ))] at hroot
  linarith

end GrossCrossings
