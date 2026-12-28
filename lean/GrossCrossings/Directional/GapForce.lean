import GrossCrossings.Directional.GapBarrier

/-! The signed sum on any subfamily forces a lower bound on the global shift sum. -/

open Finset
noncomputable section

namespace GrossCrossings.Directional.GapBarrier

variable {ι : Type*}

def diag (B : Finset ι) (G : Finset ℤ) (z : ι → ℤ → ℂ) :=
  ∑ b ∈ B, ∑ g ∈ G, ((z b g).re ^ 2 + (z b g).im ^ 2)

/-- J times the real triangular sum over positive shifts. -/
def shifts (B : Finset ι) (G : Finset ℤ) (J : ℕ) (z : ι → ℤ → ℂ) :=
  ∑ b ∈ B, (corr G J (fun g => (z b g).re) + corr G J (fun g => (z b g).im))

def row (G S : Finset ℤ) (J : ℕ) (z : ℤ → ℂ) :=
  (∑ s ∈ S, part G J (fun g => (z g).re) s ^ 2) +
    (∑ s ∈ S, part G J (fun g => (z g).im) s ^ 2)

theorem row_nonneg (G S : Finset ℤ) (J : ℕ) (z : ℤ → ℂ) :
    0 ≤ row G S J z :=
  add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem all_rows (B : Finset ι) (G S : Finset ℤ) (J : ℕ) (z : ι → ℤ → ℂ)
    (hs : ∀ g ∈ G, Ico (g - (J : ℤ)) g ⊆ S) :
    (∑ b ∈ B, row G S J (z b)) = (J : ℝ) * diag B G z + 2 * shifts B G J z := by
  unfold diag shifts
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  unfold row
  rw [energy G S J _ hs, energy G S J _ hs, sum_add_distrib]
  ring

theorem force (B F : Finset ι) (G S : Finset ℤ) (J : ℕ) (z : ι → ℤ → ℂ) (w : ι → ℝ)
    (hf : F ⊆ B) (hs : ∀ g ∈ G, Ico (g - (J : ℤ)) g ⊆ S) :
    ((J : ℝ) * ∑ b ∈ F, w b * ∑ g ∈ G, (z b g).re) ^ 2 ≤
    (∑ b ∈ F, w b ^ 2) * ((S.card : ℝ) * (J * diag B G z + 2 * shifts B G J z)) := by
  let v b := ∑ s ∈ S, part G J (fun g => (z b g).re) s
  have e : ((J : ℝ) * ∑ b ∈ F, w b * ∑ g ∈ G, (z b g).re) =
      ∑ b ∈ F, w b * v b := by
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    unfold v
    rw [total G S J _ hs, mul_left_comm]
  rw [e, ← all_rows B G S J z hs]
  refine (sum_mul_sq_le_sq_mul_sq F w v).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  have sub : (∑ b ∈ F, row G S J (z b)) ≤ ∑ b ∈ B, row G S J (z b) :=
    sum_le_sum_of_subset_of_nonneg hf fun b _ _ => row_nonneg _ _ _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left sub (Nat.cast_nonneg S.card))
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (part G J (fun g => (z b g).re))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))

/-- Failure of an upper bound V ≤ JL when even its diagonal-augmented cost is too small.
No sign is assumed for a single row's nonzero shifts. -/
theorem obstruction (B F : Finset ι) (G S : Finset ℤ) (J : ℕ) (z : ι → ℤ → ℂ)
    (w : ι → ℝ) (L : ℝ) (hf : F ⊆ B) (hs : ∀ g ∈ G, Ico (g - (J : ℤ)) g ⊆ S)
    (h : (∑ b ∈ F, w b ^ 2) * ((S.card : ℝ) * (J * diag B G z + 2 * (J : ℝ) ^ 2 * L)) <
      ((J : ℝ) * ∑ b ∈ F, w b * ∑ g ∈ G, (z b g).re) ^ 2) :
    (J : ℝ) ^ 2 * L < shifts B G J z := by
  by_contra! hn
  refine (not_lt_of_ge ((force B F G S J z w hf hs).trans ?_)) h
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith

end GrossCrossings.Directional.GapBarrier
