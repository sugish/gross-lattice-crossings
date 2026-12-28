import GrossCrossings.Directional.BlockUnitInterval

/-!
# Counting the parity slice of a congruence in a real rectangle

For two positive integer periods with product 4d, each admissible
first coordinate leaves one progression in the second coordinate.
That progression may shift from one column to the next.
-/

namespace GrossCrossings.Directional.BlockUnit

open GrossCrossings.Directional.ReturnArithmetic Finset
noncomputable section

variable {l r s t : ℝ} {a b u i j d g m : ℤ}

theorem sum_progression_error {S : Finset ℤ} {f : ℤ → ℝ} {X Y : ℝ} (hY : 0 ≤ Y)
    (hS : |(#S:ℝ)-X| ≤ 1) (hf : ∀ x ∈ S, |f x - Y| ≤ 1) :
    |(∑ x ∈ S, f x) - X*Y| ≤ X+Y+1 := by
  have hh : |(∑ x ∈ S, f x) - (#S:ℝ)*Y| ≤ (#S:ℝ) := by
    calc
      _ = |∑ x ∈ S, (f x - Y)| := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, |f x - Y| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ S, (1:ℝ) := sum_le_sum hf
      _ = _ := by simp
  have hm := mul_le_mul_of_nonneg_right hS hY
  rw [← abs_of_nonneg hY, ← abs_mul, one_mul, abs_of_nonneg hY, sub_mul] at hm
  rw [abs_le] at hh hm hS ⊢
  constructor <;> linarith

theorem box_error (hl : l ≤ r) (hs : s ≤ t) (hg : 0 < g) (hm : 0 < m) (hd : g*m=d)
    {S : Finset ℤ} {f : ℤ → ℝ} (hS : ∃ v, S = progression l r (2*g) v)
    (hf : ∀ x ∈ S, ∃ w, f x = (#(progression s t (2*m) w) : ℝ)) :
    |(∑ x ∈ S, f x) - (r-l)*(t-s)/(4*d)| ≤ (r-l)/2+(t-s)/2+1 := by
  obtain ⟨v, rfl⟩ := hS
  have hx := progression_error hl (show 0 < 2*g by omega) v
  have hY : 0 ≤ (t-s)/((2*m:ℤ):ℝ) := div_nonneg (sub_nonneg.mpr hs) (by positivity)
  have h := sum_progression_error (f := f) hY hx (by
    intro x hmem
    obtain ⟨w, hw⟩ := hf x hmem
    rw [hw]
    exact progression_error hs (by omega) w)
  push_cast at h
  rw [← hd, Int.cast_mul,
    show (r-l)*(t-s)/(4*((g:ℝ)*m)) = (r-l)/(2*g) * ((t-s)/(2*m)) by ring]
  have hgg : (1:ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
  have hmm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  exact h.trans (add_le_add
    (add_le_add (div_le_div_of_nonneg_left (sub_nonneg.mpr hl) (by norm_num) (by linarith : (2:ℝ) ≤ 2*g))
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hs) (by norm_num) (by linarith : (2:ℝ) ≤ 2*m)))
    le_rfl)

end
end GrossCrossings.Directional.BlockUnit
