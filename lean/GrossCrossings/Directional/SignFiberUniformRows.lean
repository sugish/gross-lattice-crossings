import GrossCrossings.Directional.SignFiberAssemblyLink
import GrossCrossings.Directional.SignFiberEdgeUniform

/-!
# Uniform exponential control of the cut moments on [2,3]

One set of rates and one eventual threshold must work for every cutoff in
the interval. The finite data and the integer truncation may depend on the
cutoff. The conclusion has no multiplicative constant in its error term.
-/

namespace GrossCrossings.Directional.SignFiberUniformRows

open Filter Topology Real SignFiberFormula SignFiberAssembly SignFiberAssemblyRate
  SignFiberAssemblyLink SignFiberShape SignFiberPrime SignFiberUnified
noncomputable section

private theorem fifth {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    {u γ : ℝ} (hu : u + γ < 0) (C : ℝ) :
    ∀ᶠ n in atTop, C * exp (u * x n) ≤ exp (-γ * x n) / 5 := by
  have ht : Tendsto (fun n => C * exp ((u + γ) * x n)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_exp_atBot.comp (hx.const_mul_atTop_of_neg hu)).const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/5))] with n hn
  calc
    C * exp (u * x n) = C * exp ((u + γ) * x n) * exp (-γ * x n) := by
      rw [mul_assoc, ← exp_add, show (u + γ) * x n + -γ * x n = u * x n by ring]
    _ ≤ 1 / 5 * exp (-γ * x n) := mul_le_mul_of_nonneg_right hn.le (exp_pos _).le
    _ = _ := by ring

variable {δ c v : ℝ}

/-- Pick a common smaller exponent and absorb all five prefactors. -/
theorem envelope_exp (S : Rates c) {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    {η : ℝ} (hη : η < S.c₂ - 3 * S.ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, envelope S η (x n) ≤ exp (-γ * x n) := by
  have hpos : 0 < min (min S.ordinary S.residual)
      (min (S.c₂ - 3 * S.ε - η) (c - 3 * S.ε)) :=
    lt_min (lt_min S.ordinary_pos S.residual_pos)
      (lt_min (sub_pos.mpr hη) (sub_pos.mpr S.tail_gain))
  obtain ⟨γ, hγ, hγ'⟩ := exists_between hpos
  simp only [lt_min_iff] at hγ'
  obtain ⟨⟨ho, hr⟩, h₁, h₂⟩ := hγ'
  refine ⟨γ, hγ, ?_⟩
  have e₁ := fifth hx (by linarith : -S.ordinary + γ < 0) S.C
  have e₂ := fifth hx (by linarith : 3 * S.ε - S.c₂ + η + γ < 0) (S.C * 2)
  have e₃ := fifth hx (by linarith : 3 * S.ε - c + γ < 0) (S.C + 4 * A)
  have e₄ := fifth hx (by linarith [S.ε_nonneg] : 2 * S.ε - c + γ < 0) (S.C + 4 * A)
  have e₅ := fifth hx (by linarith : -S.residual + γ < 0) S.C
  filter_upwards [e₁, e₂, e₃, e₄, e₅] with n ho' hm hl hu hr'
  unfold envelope
  linarith only [ho', hm, hl, hu, hr']

variable {ι : Type*} [DecidableEq ι] {I : ℕ → Finset ι} {α : ℕ → ι → ℝ}
  {r : ℕ → ℕ} {B : ℕ → ℝ → ℝ}

/-- A uniform local hypothesis on a family of finite averages. Only the
restricted moment must be identified with its observed value here. -/
def Local (I : ℕ → Finset ι) (α : ℕ → ι → ℝ) (r : ℕ → ℕ)
    (δ c : ℝ) (B : ℕ → ℝ → ℝ) : Prop :=
  ∃ S : Rates c, ∀ᶠ n in atTop, ∀ z ∈ Set.Icc (2 : ℝ) 3,
    ∃ (k : ℕ) (cut full : Data ι), Rows S (I n) (r n) k δ z cut full ∧
      B n z = value (I n) (α n) cut

/-- The quantifier over cutoffs is inside the eventual bound. -/
theorem approx (H : Weights I α r δ c v)
    (hm : Tendsto (fun n => (I n).card) atTop atTop)
    (hr : Tendsto r atTop atTop) (h : Local I α r δ c B) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, SignFiberEdgeUniform.Approx (r n) (B n)
      (A * score (I n) (α n) (r n)) (exp (-γ * (I n).card)) := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨η, hη, hη'⟩ := exists_between (sub_pos.mpr S.middle_gain)
  obtain ⟨γ, hγ, he⟩ := envelope_exp S (tendsto_natCast_atTop_atTop.comp hm) hη'
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hS, H.probabilities, H.products, H.subexp η hη,
    hr.eventually (eventually_gt_atTop 3), he] with n hrow hp ht hs hnr hen
  intro z hz
  obtain ⟨k, cut, full, hrows, hB⟩ := hrow z hz
  obtain ⟨hl, hr'⟩ := ht k hrows.cutoff
  have hc := (coefficient_bounds hnr (le_trans (by norm_num) hz.1)).1
  rw [hB]
  exact (SignFiberAssembly.restricted hp H.v_pos H.v_le hrows.restricted).trans
    ((error_le S hrows.restricted hrows.cut_costs hc hs hl hr').trans hen)

/-- The coefficient is the actual finite prime-grid score at the shifted size. -/
theorem prime_approx {a : ℕ} {m R : ℕ → ℕ} {j : ℤ}
    (hc : SignFiberWindow.AtCenter (q a) m) (hr : Tendsto R atTop atTop)
    (H : Weights (blocks m R j) (prob a) R δ c v)
    (h : Local (blocks m R j) (prob a) R δ c B) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, SignFiberEdgeUniform.Approx (R n) (B n)
      (A * grid a m R j n) (exp (-γ * size m R j n)) := by
  rw [grid_eq_range]
  simpa only [blocks, Finset.card_range] using approx H (blocks_atTop hc hr j) hr h

end
end GrossCrossings.Directional.SignFiberUniformRows
