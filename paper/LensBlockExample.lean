import GrossCrossings.Directional.LensExact37
import Mathlib.Tactic.NormNum

/-! Values quoted in the recurring block example, computed through
the block theorem for actual reduced TC, without a cellular assumption. -/

open GrossCrossings.Directional
open GrossCrossings.Directional.LensProfile31

theorem lensThreeBlock :
    T 3 9 = 37 ∧ T 3 10 = 41 ∧ T 3 11 = 41 ∧ T 3 12 = 49 := by
  have hp : Nat.Prime 3 := Nat.prime_three
  have ho : Odd 3 := by decide
  have ht : ¬ 3 ∣ (2 * 3).choose 3 := by decide
  have hu : ¬ 3 ∣ (2 * 4).choose 4 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := LensPlateau37.formula (p := 3) (t := 3) (j := 0) hp ho ht (by decide)
    norm_num [min_def] at h
    exact h
  · have h := LensPlateau37.formula (p := 3) (t := 3) (j := 1) hp ho ht (by decide)
    norm_num [min_def] at h
    exact h
  · have h := LensPlateau37.formula (p := 3) (t := 3) (j := 2) hp ho ht (by decide)
    norm_num [min_def] at h
    exact h
  · have h := LensPlateau37.formula (p := 3) (t := 4) (j := 0) hp ho hu (by decide)
    norm_num [min_def] at h
    exact h

#print axioms lensThreeBlock
