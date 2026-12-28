import GrossCrossings.Directional.GapForce

/-!
# Removing an array from a one-sided shift condition

In sharp-shift-v22.md, the square average is B_J and the signed score
is V_J/J. The existing 'shifts' is J times V_J. We work on arbitrary
finite gap sets, with all starts covering them, and complex arrays.
-/

open Finset hiding diag
noncomputable section

namespace GrossCrossings.Directional.ShiftRemoval

open GrossCrossings.Directional.GapBarrier

variable {ι : Type*} (B : Finset ι) (G S : Finset ℤ) (J : ℕ)

def moving (x : ι → ℤ → ℂ) : ℝ :=
  (∑ b ∈ B, row G S J (x b)) / (J : ℝ)^2

def score (x : ι → ℤ → ℂ) : ℝ := shifts B G J x / (J : ℝ)^2

theorem diag_nonneg (x : ι → ℤ → ℂ) : 0 ≤ diag B G x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem moving_nonneg (x : ι → ℤ → ℂ) : 0 ≤ moving B G S J x :=
  div_nonneg (sum_nonneg fun _ _ => row_nonneg _ _ _ _) (sq_nonneg _)

private theorem hit_sum (s : ℤ) : ∑ g ∈ G, hit J g s ≤ (J : ℝ) := by
  have sub : G.filter (fun g => s ∈ Ico (g-(J:ℤ)) g) ⊆ Ioc s (s+(J:ℤ)) := by
    intro g hg
    have h := mem_Ico.mp (mem_filter.mp hg).2
    exact mem_Ioc.mpr ⟨h.2,by omega⟩
  have hc := card_le_card sub
  simp only [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast] at hc
  simp only [hit, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hc

private theorem part_bound (x : ℤ → ℝ) (s : ℤ) :
    part G J x s ^ 2 ≤ (J : ℝ) * ∑ g ∈ G, hit J g s * x g ^ 2 := by
  have hh (g : ℤ) : hit J g s ^ 2 = hit J g s := by
    unfold hit
    split <;> simp
  have h := sum_mul_sq_le_sq_mul_sq G (fun g => hit J g s) (fun g => hit J g s * x g)
  simp only [← mul_assoc, ← sq, mul_pow, hh] at h
  refine h.trans (mul_le_mul_of_nonneg_right (hit_sum G J s) ?_)
  refine sum_nonneg fun g _ => mul_nonneg ?_ (sq_nonneg _)
  unfold hit
  split <;> simp

private theorem real_bound (x : ℤ → ℝ)
    (hs : ∀ g ∈ G, Ico (g - (J : ℤ)) g ⊆ S) :
    (∑ s ∈ S, part G J x s ^ 2) ≤ (J : ℝ)^2 * ∑ g ∈ G, x g ^ 2 := by
  refine (sum_le_sum fun s _ => part_bound G J x s).trans_eq ?_
  rw [← mul_sum, sum_comm, sq, mul_assoc]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun g hg => by rw [← sum_mul, coverage J g S (hs g hg)]

/-- A shift window contains at most J indices even if the support has holes. -/
theorem moving_le_diag (x : ι → ℤ → ℂ)
    (hs : ∀ g ∈ G, Ico (g - (J : ℤ)) g ⊆ S) :
    moving B G S J x ≤ diag B G x := by
  by_cases h : J = 0
  · simpa [moving, h] using diag_nonneg B G x
  have hp : 0 < (J:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast h)
  rw [moving, div_le_iff₀ hp, mul_comm (diag B G x), diag, mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [row, sum_add_distrib, mul_add]
  exact add_le_add (real_bound G S J _ hs) (real_bound G S J _ hs)

theorem moving_eq (x : ι → ℤ → ℂ)
    (hs : ∀ g ∈ G, Ico (g - (J : ℤ)) g ⊆ S) :
    moving B G S J x = diag B G x / J + 2 * score B G J x := by
  by_cases h : J = 0
  · simp [moving, score, h]
  have hn : (J:ℝ) ≠ 0 := by exact_mod_cast h
  rw [moving, score, all_rows B G S J x hs]
  field_simp

private theorem sq_two (a b : ℝ) : (a+b)^2 ≤ 2*a^2+2*b^2 := by
  nlinarith [sq_nonneg (a-b)]

theorem diag_add (x y : ι → ℤ → ℂ) :
    diag B G (x+y) ≤ 2*diag B G x + 2*diag B G y := by
  unfold diag
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  simp only [Pi.add_apply, Complex.add_re, Complex.add_im]
  linarith [sq_two (x b g).re (y b g).re, sq_two (x b g).im (y b g).im]

theorem diag_neg (x : ι → ℤ → ℂ) : diag B G (-x) = diag B G x := by
  simp [diag]

private theorem part_add (x y : ℤ → ℝ) :
    (∑ s ∈ S, part G J (fun g => x g + y g) s ^ 2) ≤
      2 * (∑ s ∈ S, part G J x s ^ 2) + 2 * (∑ s ∈ S, part G J y s ^ 2) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  simp only [part, mul_add, sum_add_distrib]
  exact sq_two _ _

theorem moving_add (x y : ι → ℤ → ℂ) :
    moving B G S J (x+y) ≤ 2 * moving B G S J x + 2 * moving B G S J y := by
  unfold moving
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun b _ => ?_) (sq_nonneg _)
  simp only [row, Pi.add_apply, Complex.add_re, Complex.add_im]
  linarith [part_add G S J (fun g => (x b g).re) (fun g => (y b g).re),
    part_add G S J (fun g => (x b g).im) (fun g => (y b g).im)]

theorem moving_neg (x : ι → ℤ → ℂ) :
    moving B G S J (-x) = moving B G S J x := by
  simp [moving, row, part, mul_neg, sum_neg_distrib]

variable {A C L : ℝ}

/-- Adding a controlled perturbation costs at most its diagonal mass.
The shift hypothesis is one-sided and can even have a negative upper bound. -/
theorem score_add (x y : ι → ℤ → ℂ)
    (hs : ∀ g ∈ G, Ico (g - (J : ℤ)) g ⊆ S)
    (hx : diag B G x / J ≤ A) (hy : diag B G y ≤ C) (h : score B G J x ≤ L) :
    score B G J (x+y) ≤ 2*L + A + C := by
  have h₁ := moving_add B G S J x y
  have h₂ := moving_le_diag B G S J y hs
  rw [moving_eq B G S J (x+y) hs, moving_eq B G S J x hs] at h₁
  have h₃ := div_nonneg (diag_nonneg B G (x+y)) (Nat.cast_nonneg J)
  linarith

/-- The finite bidirectional transfer from Section 4 of sharp-shift-v22.
Here x is the original array, y the removed contribution, x-y the residue. -/
theorem transfer (x y : ι → ℤ → ℂ) (hJ : 0 < J)
    (hs : ∀ g ∈ G, Ico (g - (J : ℤ)) g ⊆ S)
    (hx : diag B G x / J ≤ A) (hy : diag B G y ≤ C) :
    (score B G J x ≤ L → score B G J (x-y) ≤ 2*L + A + C) ∧
    (score B G J (x-y) ≤ L → score B G J x ≤ 2*L + 2*A + 3*C) := by
  constructor
  · intro h
    rw [sub_eq_add_neg]
    exact score_add B G S J x (-y) hs hx ((diag_neg B G y).trans_le hy) h
  · intro h
    have h1 : (1:ℝ) ≤ J := by exact_mod_cast hJ
    have h2 : diag B G y / J ≤ C :=
      (div_le_self (diag_nonneg B G y) h1).trans hy
    have h3 : diag B G (x-y) / J ≤ 2*A + 2*C := by
      rw [sub_eq_add_neg]
      have add := diag_add B G x (-y)
      rw [diag_neg] at add
      refine (div_le_div_of_nonneg_right add (Nat.cast_nonneg J)).trans ?_
      rw [add_div, mul_div_assoc, mul_div_assoc]
      exact add_le_add (by linarith) (by linarith)
    have result := score_add B G S J (x-y) y hs h3 hy h
    rw [sub_add_cancel] at result
    linarith

end GrossCrossings.Directional.ShiftRemoval
