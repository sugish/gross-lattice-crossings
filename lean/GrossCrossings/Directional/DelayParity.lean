import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The parity obstruction and the sharp coefficient on the restricted branch

We use the integer determinant equation before taking the real bounds.
The primed variables denote nonnegative real parameters. The passage
from the lattice asymptotics to the two bounds is a separate input.
-/

namespace GrossCrossings.Directional.DelayCorrection

private theorem square_four (n : ℤ) :
    (n ^ 2 % 4 = 0 ∧ n % 2 = 0) ∨ (n ^ 2 % 4 = 1 ∧ n % 2 = 1) := by
  rw [pow_two, Int.mul_emod]
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> omega

variable {p k j d w m v D A : ℤ}

/-- The quotient defining d is exact, and division by four leaves
the residue 1+j. The determinant then forces D and v to be odd. -/
theorem determinant_residues (hp : p % 4 = 1) (hk : k % 24 = 1)
    (hd : d = (13 * k ^ 2 + (2 + 12 * j) * k - 3) / 3)
    (hw : d = 4 * w) (hm : m = 2 * v) (hD : D % 4 = A ^ 2 % 4)
    (he : p = 3 * w ^ 2 + (m - D) * w - v ^ 2) :
    (j % 4 = 1 ∨ j % 4 = 2) ∧ (j ≤ -2 ∨ 1 ≤ j) ∧ D % 4 = 1 ∧ v % 2 = 1 := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ, k = 1 + 24 * q := ⟨k / 24, by omega⟩
  have hf : 13 * k ^ 2 + (2 + 12 * j) * k - 3 =
      12 * (1 + j + 4 * (14 * q + 156 * q ^ 2 + 6 * j * q)) := by
    rw [hq]
    ring
  rw [hf] at hd
  have hj : w % 4 = (1 + j) % 4 := by omega
  rw [hm] at he
  have he' : p + D * w + (v - w) ^ 2 = 4 * w ^ 2 := by linarith only [he]
  have hDw := Int.mul_emod D w 4
  have hD' : D % 4 = 0 ∨ D % 4 = 1 := by
    rw [hD]
    exact (square_four A).imp And.left And.left
  have hs := square_four (v - w)
  rcases hD' with hD' | hD' <;> rw [hD'] at hDw <;>
    simp only [zero_mul, one_mul, Int.zero_emod, Int.emod_emod] at hDw <;> omega

variable {L m' D' : ℝ}

/-- A small excess pins down the integer and controls both real
parameters. The next possible negative integer costs at least 79/48. -/
theorem parity_stability (hj : j ≤ -2 ∨ 1 ≤ j) (hm : 0 ≤ m') (hD : 0 ≤ D')
    (h₁ : 1 / 3 + 2 * (j : ℝ) + m' ≤ L)
    (h₂ : 1 / 3 - 5 * (j : ℝ) / 4 + (D' - m') / 3 ≤ L) :
    29 / 24 ≤ L ∧ (L < 79 / 48 →
      j = -2 ∧ D' ≤ 4 * (L - 29 / 24) ∧
      39 / 8 - 3 * (L - 29 / 24) + D' ≤ m' ∧ m' ≤ 39 / 8 + (L - 29 / 24)) := by
  have hmix : 1 / 3 - 7 * (j : ℝ) / 16 + D' / 4 ≤ L := by linarith
  rcases hj with hj | hj
  · have hj' : (j : ℝ) ≤ -2 := by exact_mod_cast hj
    refine ⟨by linarith, fun h => ?_⟩
    have hnear : (-3 : ℝ) < (j : ℝ) := by linarith
    have hnear' : (-3 : ℤ) < j := by exact_mod_cast hnear
    have he : j = -2 := by omega
    have he' : (j : ℝ) = -2 := by exact_mod_cast he
    exact ⟨he, by linarith, by linarith, by linarith⟩
  · have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    exact ⟨by linarith, fun h => by exfalso; linarith⟩

/-- For the maximum of the two expressions the necessary conditions
for equality also suffice. This concerns the real envelope alone. -/
theorem parity_envelope (hj : j ≤ -2 ∨ 1 ≤ j) (hm : 0 ≤ m') (hD : 0 ≤ D') :
    let L := max (1 / 3 + 2 * (j : ℝ) + m')
      (1 / 3 - 5 * (j : ℝ) / 4 + (D' - m') / 3)
    29 / 24 ≤ L ∧ (L = 29 / 24 ↔ j = -2 ∧ m' = 39 / 8 ∧ D' = 0) := by
  intro L
  obtain ⟨hL, hnear⟩ := parity_stability (L := L) hj hm hD (le_max_left _ _) (le_max_right _ _)
  refine ⟨hL, ?_, ?_⟩
  · intro h
    obtain ⟨hj', hd', hl, hu⟩ := hnear (by linarith)
    exact ⟨hj', by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num [L, max_def]

/-- Combine the arithmetic restriction and the two lower bounds.
Equality forces j = -2 and uniquely determines both real parameters. -/
theorem parity_minimum (hp : p % 4 = 1) (hk : k % 24 = 1)
    (hd : d = (13 * k ^ 2 + (2 + 12 * j) * k - 3) / 3)
    (hw : d = 4 * w) (hm : m = 2 * v) (hD : D % 4 = A ^ 2 % 4)
    (he : p = 3 * w ^ 2 + (m - D) * w - v ^ 2)
    (hm' : 0 ≤ m') (hD' : 0 ≤ D')
    (h₁ : 1 / 3 + 2 * (j : ℝ) + m' ≤ L)
    (h₂ : 1 / 3 - 5 * (j : ℝ) / 4 + (D' - m') / 3 ≤ L) :
    29 / 24 ≤ L ∧ (L = 29 / 24 → j = -2 ∧ m' = 39 / 8 ∧ D' = 0) := by
  have hj := (determinant_residues hp hk hd hw hm hD he).2.1
  obtain ⟨hL, hnear⟩ := parity_stability hj hm' hD' h₁ h₂
  refine ⟨hL, fun h => ?_⟩
  obtain ⟨hj', hd', hl, hu⟩ := hnear (by linarith)
  exact ⟨hj', by linarith, by linarith⟩

end GrossCrossings.Directional.DelayCorrection
