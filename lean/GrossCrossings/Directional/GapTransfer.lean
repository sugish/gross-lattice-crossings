import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.Linarith

/-!
# From external zero-free statements to a uniform bound at the moving threshold

Three inputs are stated explicitly as propositions. This file proves only their
consequences. No external proof project is imported. The two half-plane inputs
use the pole conventions of grh-lean (Statements.lean) and openai/math
(DirichletSevenEighths.lean), respectively. The real-zero input follows the
form of the openai/math SiegelZeros.lean comparator statement.

Here R stands for R_n. A positive lower bound for n (1 - β) gives an upper
bound for E_n and a uniform margin below one for the exceptional weight.
A fixed zero-free half-plane gives the stronger conclusion E_n = 0 eventually.
-/

namespace GrossCrossings.Directional

/-- Statement of grh-lean's DirichletLNonvanishingRightOfHalf. -/
def HalfPlaneInput : Prop :=
  ∀ (D : ℕ) [NeZero D] (χ : DirichletCharacter ℂ D) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0

/-- Statement of OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re. -/
def SevenEighthsInput : Prop :=
  ∀ {D : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D) {s : ℂ},
    (7 / 8 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) → χ.LFunction s ≠ 0

/-- The constant is fixed before the conductor, character and zero. -/
def ConductorGap (c : ℝ) : Prop :=
  ∀ (D : ℕ) [NeZero D], 3 ≤ D → ∀ χ : DirichletCharacter ℂ D,
    χ.IsPrimitive → χ ≠ 1 → (∀ a : ZMod D, (χ a).im = 0) →
    ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
      c ≤ (1 - β) * Real.log (D : ℝ)

def UniformRealGapInput : Prop := ∃ c : ℝ, 0 < c ∧ ConductorGap c

/-- Only real zeros of primitive nonprincipal real characters are tested. -/
def RealZeroDividing (R : ℕ) (β : ℝ) : Prop :=
  ∃ (D : ℕ) (_ : NeZero D) (χ : DirichletCharacter ℂ D),
    D ∣ R ∧ χ.IsPrimitive ∧ χ ≠ 1 ∧ (∀ a : ZMod D, (χ a).im = 0) ∧
    0 < β ∧ β < 1 ∧ χ.LFunction (β : ℂ) = 0

noncomputable def thresholdLog (n : ℕ) (β : ℝ) : ℝ :=
  Real.log (1 / ((n : ℝ) * (1 - β)))

/-- Including zero covers an empty zero set. The arguments below give
boundedness before using either order property of the supremum. -/
noncomputable def gapThreshold (R n : ℕ) : ℝ :=
  sSup (insert 0 {y : ℝ | ∃ β, RealZeroDividing R β ∧ y = thresholdLog n β})

private theorem units_two_trivial : ∀ u : (ZMod 2)ˣ, u = 1 := by decide +kernel

theorem nonprincipal_level_ge_three {D : ℕ} [NeZero D]
    {χ : DirichletCharacter ℂ D} (hne : χ ≠ 1) : 3 ≤ D := by
  have hd : D ≠ 0 := NeZero.ne _
  by_contra h
  rcases (show D = 1 ∨ D = 2 by omega) with hd' | hd'
  · subst D
    exact hne (DirichletCharacter.level_one χ)
  · subst D
    apply hne
    ext a
    rw [units_two_trivial a]
    simp

theorem half_input_gap (H : HalfPlaneInput) {D : ℕ} [NeZero D]
    {χ : DirichletCharacter ℂ D} {s : ℂ} (hne : χ ≠ 1) (hz : χ.LFunction s = 0) :
    1 / 2 ≤ 1 - s.re := by
  have h : s.re ≤ 1 / 2 := le_of_not_gt fun hs => H D χ s hs (.inl hne) hz
  linarith

theorem seven_eighths_input_gap (H : SevenEighthsInput) {D : ℕ} [NeZero D]
    {χ : DirichletCharacter ℂ D} {s : ℂ} (hne : χ ≠ 1) (hz : χ.LFunction s = 0) :
    1 / 8 ≤ 1 - s.re := by
  have h : s.re ≤ 7 / 8 := le_of_not_gt fun hs => H χ hs (fun hp => hne hp.1) hz
  linarith

/-- D divides R, so its logarithm can be replaced by the bound for log R. -/
theorem scaled_conductor_gap {c K β : ℝ} {R n : ℕ} (H : ConductorGap c)
    (hR : 0 < R) (hK : 0 < K) (hsize : Real.log (R : ℝ) ≤ K * n)
    (hz : RealZeroDividing R β) : c / K ≤ (n : ℝ) * (1 - β) := by
  obtain ⟨D, hD, χ, hd, hp, hne, hreal, hβ, hβ', hzero⟩ := hz
  have hlog : Real.log (D : ℝ) ≤ K * n := by
    have hpos : 0 < D := Nat.pos_of_ne_zero hD.out
    exact (Real.log_le_log (by exact_mod_cast hpos)
      (by exact_mod_cast Nat.le_of_dvd hR hd)).trans hsize
  apply (div_le_iff₀ hK).mpr
  calc
    c ≤ (1 - β) * Real.log (D : ℝ) :=
      H D (nonprincipal_level_ge_three hne) χ hp hne hreal β hβ hβ' hzero
    _ ≤ (1 - β) * (K * n) := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hβ'.le)
    _ = _ := by ring

theorem threshold_log_le {n : ℕ} {β t : ℝ} (ht : 0 < t)
    (h : t ≤ (n : ℝ) * (1 - β)) : thresholdLog n β ≤ Real.log (1 / t) :=
  Real.log_le_log (one_div_pos.mpr (ht.trans_le h)) (one_div_le_one_div_of_le ht h)

/-- The upper restriction β < 1 in RealZeroDividing follows from mathlib. -/
theorem nonprincipal_real_zero_lt_one {D : ℕ} [NeZero D]
    {χ : DirichletCharacter ℂ D} {β : ℝ} (hne : χ ≠ 1)
    (hz : χ.LFunction (β : ℂ) = 0) : β < 1 := by
  exact lt_of_not_ge fun hβ => χ.LFunction_ne_zero_of_one_le_re (.inl hne) hβ hz

/-- Nonpositive real zeros do not raise the threshold above the included zero. -/
theorem threshold_log_nonpos {n : ℕ} {β : ℝ} (hn : 1 ≤ n) (hβ : β ≤ 0) :
    thresholdLog n β ≤ 0 := by
  have hs : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 1 ≤ (n : ℝ) * (1 - β) := one_le_mul_of_one_le_of_one_le hs (by linarith)
  simpa using threshold_log_le zero_lt_one ht

theorem exceptional_weight_le {n : ℕ} {β b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (h : t ≤ (n : ℝ) * (1 - β)) :
    Real.exp (-(b * n * (1 - β))) ≤ Real.exp (-(b * t)) ∧ Real.exp (-(b * t)) < 1 := by
  refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hb ht))⟩
  rw [mul_assoc]
  exact neg_le_neg (mul_le_mul_of_nonneg_left h hb.le)

theorem gap_threshold_bounds {R n : ℕ} {t : ℝ} (ht : 0 < t)
    (H : ∀ β, RealZeroDividing R β → t ≤ (n : ℝ) * (1 - β)) :
    0 ≤ gapThreshold R n ∧ gapThreshold R n ≤ max 0 (Real.log (1 / t)) := by
  let S := insert 0 {y : ℝ | ∃ β, RealZeroDividing R β ∧ y = thresholdLog n β}
  have hz : (0 : ℝ) ∈ S := Set.mem_insert _ _
  have hu : ∀ y ∈ S, y ≤ max 0 (Real.log (1 / t)) := by
    intro y hy
    rcases hy with rfl | ⟨β, hβ, rfl⟩
    · exact le_max_left _ _
    · exact (threshold_log_le ht (H β hβ)).trans (le_max_right _ _)
  exact ⟨le_csSup ⟨_, hu⟩ hz, csSup_le ⟨0, hz⟩ hu⟩

/-- One c works for all n and R, including the case of no eligible zero. -/
theorem uniform_gap_transfer (H : UniformRealGapInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ {R n : ℕ} {K : ℝ}, 0 < R → 0 < K →
      Real.log (R : ℝ) ≤ K * n →
      (0 ≤ gapThreshold R n ∧ gapThreshold R n ≤ max 0 (Real.log (K / c))) ∧
      ∀ β, RealZeroDividing R β →
        c / K ≤ (n : ℝ) * (1 - β) ∧ thresholdLog n β ≤ Real.log (K / c) ∧
        ∀ b : ℝ, 0 < b →
          Real.exp (-(b * n * (1 - β))) ≤ Real.exp (-(b * (c / K))) ∧
          Real.exp (-(b * (c / K))) < 1 := by
  obtain ⟨c, hc, Hc⟩ := H
  refine ⟨c, hc, ?_⟩
  intro R n K hR hK hsize
  have h := fun β (hz : RealZeroDividing R β) => scaled_conductor_gap Hc hR hK hsize hz
  have ht := div_pos hc hK
  refine ⟨by simpa only [one_div_div] using gap_threshold_bounds ht h, ?_⟩
  intro β hz
  refine ⟨h β hz, by simpa only [one_div_div] using threshold_log_le ht (h β hz), ?_⟩
  exact fun _ hb => exceptional_weight_le hb ht (h β hz)

private theorem gap_threshold_zero_of_one_le {R n : ℕ}
    (H : ∀ β, RealZeroDividing R β → 1 ≤ (n : ℝ) * (1 - β)) : gapThreshold R n = 0 := by
  have hb := gap_threshold_bounds zero_lt_one H
  exact le_antisymm (by simpa using hb.2) hb.1

theorem half_input_threshold_zero (H : HalfPlaneInput) (R n : ℕ) (hn : 2 ≤ n) :
    gapThreshold R n = 0 := by
  apply gap_threshold_zero_of_one_le
  intro β hz
  obtain ⟨D, hD, χ, _, _, hne, _, _, _, hzero⟩ := hz
  have hg : 1 / 2 ≤ 1 - β := half_input_gap H hne hzero
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem seven_eighths_input_threshold_zero (H : SevenEighthsInput) (R n : ℕ) (hn : 8 ≤ n) :
    gapThreshold R n = 0 := by
  apply gap_threshold_zero_of_one_le
  intro β hz
  obtain ⟨D, hD, χ, _, _, hne, _, _, _, hzero⟩ := hz
  have hg : 1 / 8 ≤ 1 - β := seven_eighths_input_gap H hne hzero
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem fixed_gap_weight {n : ℕ} {β b d : ℝ}
    (hn : 0 < n) (hb : 0 < b) (hd : 0 < d) (hg : 1 / d ≤ 1 - β) :
    Real.exp (-(b * n * (1 - β))) ≤ Real.exp (-(b * n / d)) ∧
      Real.exp (-(b * n / d)) < 1 := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht : 0 < (n : ℝ) / d := div_pos hpos hd
  have hl : (n : ℝ) / d ≤ n * (1 - β) := by
    simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hg hpos.le
  simpa only [← mul_div_assoc] using exceptional_weight_le hb ht hl

theorem half_input_weight (H : HalfPlaneInput) {R n : ℕ} {β b : ℝ}
    (hz : RealZeroDividing R β) (hn : 0 < n) (hb : 0 < b) :
    Real.exp (-(b * n * (1 - β))) ≤ Real.exp (-(b * n / 2)) ∧
      Real.exp (-(b * n / 2)) < 1 := by
  obtain ⟨D, hD, χ, _, _, hne, _, _, _, hzero⟩ := hz
  exact fixed_gap_weight hn hb (by norm_num) (half_input_gap H hne hzero)

theorem seven_eighths_input_weight (H : SevenEighthsInput) {R n : ℕ} {β b : ℝ}
    (hz : RealZeroDividing R β) (hn : 0 < n) (hb : 0 < b) :
    Real.exp (-(b * n * (1 - β))) ≤ Real.exp (-(b * n / 8)) ∧
      Real.exp (-(b * n / 8)) < 1 := by
  obtain ⟨D, hD, χ, _, _, hne, _, _, _, hzero⟩ := hz
  exact fixed_gap_weight hn hb (by norm_num) (seven_eighths_input_gap H hne hzero)

end GrossCrossings.Directional
