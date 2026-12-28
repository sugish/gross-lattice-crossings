import GrossCrossings.Directional.BlockUnitInterval

/-!
# Three parity-restricted intervals at one odd content divisor

A single axis has discrepancy at most one. Multiplying the three
counts gives an explicit surface, edge and corner error.
-/

namespace GrossCrossings.Directional.BlockUnit

open Finset
noncomputable section

variable {l r s t v w : ℝ} {d : ℕ}

def axisCount (l r : ℝ) (e : ℤ) (d : ℕ) : ℝ :=
  ∑ n ∈ progression l r 2 e, if (d:ℤ) ∣ n then 1 else 0

theorem axisCount_error (hl : l ≤ r) (ho : Odd d) (e : ℤ) :
    |axisCount l r e d - (r-l)/(2*d)| ≤ 1 := by
  obtain ⟨k, hk⟩ := ho
  have hodd : Odd (d:ℤ) := ⟨k, by omega⟩
  obtain ⟨z, hz⟩ := parity_residue hodd e 0
  have he : (progression l r 2 e).filter (fun n => (d:ℤ) ∣ n) =
      progression l r (2*d) z := by
    ext n
    rw [mem_filter, mem_progression, mem_progression, ← hz, and_assoc]
    simp [Int.modEq_iff_dvd]
  unfold axisCount
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one]
  have h := progression_error hl (show (0:ℤ) < 2*d by omega) z
  push_cast at h
  exact h

theorem product_error {a b c X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (ha : |a-X| ≤ 1) (hb : |b-Y| ≤ 1) (hc : |c-Z| ≤ 1) :
    |a*b*c-X*Y*Z| ≤ X*Y+X*Z+Y*Z+X+Y+Z+1 := by
  have hb' : |b| ≤ Y+1 := by rw [abs_le] at hb ⊢; constructor <;> linarith
  have hc' : |c| ≤ Z+1 := by rw [abs_le] at hc ⊢; constructor <;> linarith
  calc
    _ = |(a-X)*b*c+X*(b-Y)*c+X*Y*(c-Z)| := by ring_nf
    _ ≤ |(a-X)*b*c|+|X*(b-Y)*c|+|X*Y*(c-Z)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 1*(Y+1)*(Z+1)+X*1*(Z+1)+X*Y*1 := by
      simp only [abs_mul, abs_of_nonneg hX, abs_of_nonneg hY]
      exact add_le_add (add_le_add
        (mul_le_mul (mul_le_mul ha hb' (abs_nonneg _) zero_le_one) hc'
          (abs_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left hb hX) hc' (abs_nonneg _) (by positivity)))
        (mul_le_mul_of_nonneg_left hc (mul_nonneg hX hY))
    _ = _ := by ring

/-- The prescribed parities are even, even, odd. -/
def tripleCount (l r s t v w : ℝ) (d : ℕ) : ℝ :=
  axisCount l r 0 d * axisCount s t 0 d * axisCount v w 1 d

def tripleError (X Y Z : ℝ) (d : ℕ) : ℝ :=
  (X*Y+X*Z+Y*Z)/(4*(d:ℝ)^2)+(X+Y+Z)/(2*d)+1

theorem tripleCount_error (hl : l ≤ r) (hs : s ≤ t) (hv : v ≤ w) (ho : Odd d) :
    |tripleCount l r s t v w d - (r-l)*(t-s)*(w-v)/(8*(d:ℝ)^3)| ≤
      tripleError (r-l) (t-s) (w-v) d := by
  have h := product_error (div_nonneg (sub_nonneg.mpr hl) (by positivity))
    (div_nonneg (sub_nonneg.mpr hs) (by positivity))
    (div_nonneg (sub_nonneg.mpr hv) (by positivity))
    (axisCount_error hl ho 0) (axisCount_error hs ho 0) (axisCount_error hv ho 1)
  unfold tripleCount tripleError
  convert h using 1 <;> ring_nf

end
end GrossCrossings.Directional.BlockUnit
