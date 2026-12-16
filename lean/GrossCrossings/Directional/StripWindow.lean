import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Exponent window for the small-factor Type II estimate

The four strict inequalities are inputs to the analytic argument. We
solve them with a common margin.
No statement about an exponential sum is assumed or proved here.
-/

namespace GrossCrossings.Directional.StripWindow
noncomputable section

/-- All four exponent savings strictly exceed the same margin. -/
def Margin (t a δ : ℝ) : Prop :=
  δ < 1 / 8 + a - t ∧
  δ < 1 / 8 + a - t + (1 / 2 - 3 * t) ∧
  a + 2 * t < 1 / 2 - δ ∧
  a + δ < t

def Window (t a : ℝ) : Prop :=
  0 < 1 / 8 + a - t ∧
  0 < 1 / 8 + a - t + (1 / 2 - 3 * t) ∧
  a + 2 * t < 1 / 2 ∧
  a < t

theorem margin_iff {t a δ : ℝ} (ht : 1 / 6 < t) :
    Margin t a δ ↔ 4 * t - 5 / 8 + δ < a ∧ a < 1 / 2 - 2 * t - δ := by
  constructor
  · rintro ⟨_, h₂, h₃, _⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    unfold Margin
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem margin_exists_iff {t δ : ℝ} (ht : 1 / 6 < t) :
    (∃ a : ℝ, Margin t a δ) ↔ t < 3 / 16 - δ / 3 := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨hl, hu⟩ := (margin_iff ht).mp ha
    linarith
  · intro h
    refine ⟨t - 1 / 16, (margin_iff ht).mpr ?_⟩
    constructor <;> linarith

theorem window_iff {t a : ℝ} (ht : 1 / 6 < t) :
    Window t a ↔ 4 * t - 5 / 8 < a ∧ a < 1 / 2 - 2 * t := by
  simpa only [Margin, Window, sub_zero, add_zero] using
    (margin_iff (a := a) (δ := 0) ht)

theorem window_exists_iff {t : ℝ} (ht : 1 / 6 < t) :
    (∃ a : ℝ, Window t a) ↔ t < 3 / 16 := by
  simpa only [Margin, Window, sub_zero, add_zero, zero_div] using
    (margin_exists_iff (δ := 0) ht)

theorem window_bounds {t a : ℝ} (ht : 1 / 6 < t) (ha : Window t a) :
    0 < a ∧ t < 1 / 4 := by
  obtain ⟨hl, hu⟩ := (window_iff ht).mp ha
  constructor <;> linarith

end
end GrossCrossings.Directional.StripWindow
