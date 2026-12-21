import ExplicitInput

/-! # Changing the inclusive cutoff in the explicit formula to the strict one -/

noncomputable section
namespace ExplicitInput
open GrossTail24 DirichletCharacter ArithmeticFunction

def inclusive (χ : Char24) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊+1), χ (n : ZMod 24) * (vonMangoldt n : ℂ)

def PublishedBound : Prop := ∀ χ : Char24, ∃ C : ℝ, 0 ≤ C ∧ ∀ x T : ℝ,
    2 ≤ x → 2 ≤ T → ‖inclusive χ x - pole χ x + zsum χ x T‖ ≤ C * bound x T

theorem endpoint (χ : Char24) (x : ℝ) (hx : 2 ≤ x) :
    ‖inclusive χ x - twist χ x‖ ≤ Real.log x := by
  unfold inclusive twist
  by_cases h : ⌈x⌉₊ = ⌊x⌋₊
  · have he : (⌊x⌋₊ : ℝ) = x := by
      have hu := Nat.le_ceil x
      rw [h] at hu
      exact le_antisymm (Nat.floor_le (by linarith)) hu
    rw [h, Finset.sum_range_succ, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans
      (vonMangoldt_le_log.trans_eq (congrArg Real.log he))
  · have he : ⌈x⌉₊ = ⌊x⌋₊ + 1 := by
      have := Nat.floor_le_ceil x
      have := Nat.ceil_le_floor_add_one x
      omega
    rw [he, sub_self, norm_zero]
    exact Real.log_nonneg (by linarith)

theorem strict_of_inclusive (h : PublishedBound) : Lemma4 := by
  intro χ
  obtain ⟨C, hC, hc⟩ := h χ
  refine ⟨C + 1, by positivity, ?_⟩
  intro x T hx hT
  have hx' : 0 < x := by linarith
  have hT' : 0 < T := by linarith
  have hb : Real.log x ≤ bound x T := by
    unfold bound
    have hpos : 0 ≤ (x/T) * Real.log (24*x*T)^2 := by positivity
    linarith
  have e : err χ x T = (inclusive χ x - pole χ x + zsum χ x T) -
      (inclusive χ x - twist χ x) := by unfold err; ring
  rw [e, add_mul, one_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hc x T hx hT) ((endpoint χ x hx).trans hb))

#print axioms endpoint
#print axioms strict_of_inclusive

end ExplicitInput
end
