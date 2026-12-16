import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Two bilinear intervals and an extended Type I bound

All variables here are exponents of P. In the one-vector case λ = P^(-l),
and in the two-vector case Λ = P^(-l). The analytic estimates, the
comparison sequence and the lower sieve integral are separate inputs.
-/

namespace GrossCrossings.Directional.StripDouble
noncomputable section

/-- The midpoint of the worst lower and upper cutoffs over the closed
rectangle. It does not depend on the strip width or the block. -/
def cutoff : ℝ :=
  ((3781 / 10000 + 9 / 52 - 1 / 2) + (3 / 2 - 4 * (9 / 52) - 2 * (3781 / 10000))) / 2

/-- Exponents of H, MU B₀/H and HMU, respectively. -/
def h (t a : ℝ) : ℝ := a + t - 1 / 2
def goal (t a : ℝ) : ℝ := 1 + a - 4 * t
def raw (a : ℝ) : ℝ := 3 * a - 1 / 2

/-- The two generic bounds after including the factor H. -/
def generic (t a l : ℝ) : ℝ :=
  min (h t a + a + (a - t) + l)
    (max (h t a + (a - t) + 2 * t - l)
      (h t a + 2 * (a - t) + 2 * t - 3 * l))

structure Resonance (t a δ : ℝ) : Prop where
  interval : 2 * t < a ∧ a < (2 - 5 * t) / 3
  mixed : h t a + 1 / 4 < 1 / 2 - t ∧ 1 / 2 < (a - t) + (1 / 2 - t)
  zero_mode : 1 / 2 < a + (a - t) ∧ t < 1 / 4 ∧ 3 * t / 2 < a
  normalization : a + (a - t) + (1 / 2 - 2 * t) - h t a = goal t a ∧
    a + (a - t) + h t a = raw a
  cut : 0 < 3 * t - 1 / 2 ∧ 3 * t - 1 / 2 < h t a ∧ h t a < δ ∧
    δ < 3 / 2 - 4 * t - 2 * a
  small_square : h t a < 1 / 18 ∧ (1 : ℝ) / 18 < 6 / 100 ∧ 6 / 100 < 1 / 4 - t
  discarded : raw a + δ < goal t a
  generic_bound : ∀ l : ℝ, δ ≤ l →
    generic t a l ≤ max (2 * a + 2 * t - 1 / 2) (raw a + t / 4)
  generic_saving : max (2 * a + 2 * t - 1 / 2) (raw a + t / 4) < goal t a
  vanishing : ∀ l : ℝ, l ≤ t →
    raw a + (t - l - 1 / 2) / 2 + l ≤ raw a + t - 1 / 4
  vanishing_saving : raw a + t - 1 / 4 < goal t a
  equal_abs : ∀ l : ℝ, δ ≤ l → (a - t) + t + (1 / 2 - t) - l < goal t a
  two_exact : ∀ l : ℝ, δ ≤ l →
    h t a + t + (1 / 2 - t) - l < 1 / 2 ∧ 2 * t - l + (a - t) < 1 / 2
  two_generic : ∀ l : ℝ, δ ≤ l →
    (a - t) + 2 * t + max 0 (2 * (1 / 2 - t) - l - 1 / 2) < goal t a
  two_vanishing : ∀ l : ℝ, l ≤ 1 / 2 - 2 * t →
    raw a + t - (1 / 2 - l) / 2 ≤ raw a
  burgess : 3 / 16 + (1 - a - t) / 2 < 1 - a - t

theorem resonance {t a : ℝ} (ht : 1 / 6 < t) (hu : t < 9 / 52)
    (ha : 3462 / 10000 - 1 / 1000000 ≤ a) (hb : a ≤ 3781 / 10000 + 1 / 1000000) :
    Resonance t a cutoff := by
  have hδ : 0 < cutoff := by unfold cutoff; linarith
  constructor
  · constructor <;> linarith
  · unfold h
    constructor <;> linarith
  · refine ⟨?_, ?_, ?_⟩ <;> linarith
  · unfold h goal raw
    constructor <;> linarith
  · unfold h cutoff
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · unfold h
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · unfold raw cutoff goal
    linarith
  · intro l hl
    unfold generic h raw
    by_cases hc : l ≤ t / 4
    · exact (min_le_left _ _).trans ((show _ ≤ 3 * a - 1 / 2 + t / 4 by
        linarith).trans (le_max_right _ _))
    · apply (min_le_right _ _).trans
      apply max_le
      · exact le_trans (by linarith) (le_max_left _ _)
      · exact le_trans (by linarith) (le_max_right _ _)
  · unfold goal raw
    exact max_lt (by linarith) (by linarith)
  · intro l hl
    linarith
  · unfold goal raw
    linarith
  · intro l hl
    unfold goal
    unfold cutoff at hl
    linarith
  · intro l hl
    unfold h
    unfold cutoff at hl
    constructor <;> linarith
  · intro l hl
    unfold goal
    unfold cutoff at hl
    rw [← lt_sub_iff_add_lt']
    exact max_lt (by linarith) (by linarith)
  · intro l hl
    linarith
  · linarith

/-- Exponents of the two terms in the improved Type I estimate. -/
def typeIPlus (t a : ℝ) : ℝ :=
  max ((t + max (a + t - 1 / 2) t + max 0 (a + 3 * t - 1)) / 2 - 1 / 4)
    ((a + t - 1 / 2 + max 0 (a - 1 / 2)) / 2 - 1 / 4)

structure Inputs (t θ γ β ν q r : ℝ) : Prop where
  width : 1 / 6 < t ∧ t < 2 / 11
  boundary : (3 : ℝ) / 4 - 9 / 52 = 15 / 26 ∧ (7 : ℝ) / 12 - 15 / 26 = 1 / 156 ∧
    (13 : ℝ) / 8 - 4 * (9 / 52) = 97 / 104
  powers : 15 / 26 < 3 / 4 - t ∧ 3 / 4 - t < 7 / 12 ∧
    97 / 104 < 13 / 8 - 4 * t ∧ 13 / 8 - 4 * t < 23 / 24 ∧
    13 / 8 - 4 * t = 4 * (3 / 4 - t) - 11 / 8
  typeI : 1 / 2 < γ ∧ γ < 1 - 5 * t / 2 ∧ 0 < 1 - t - γ
  typeI_error : ∀ a : ℝ, a ≤ γ → typeIPlus t a ≤ γ + 5 * t / 2 - 1
  typeII_small : ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, θ - ε ≤ a → a ≤ β + ε →
    4 * t - 5 / 8 + ε < a ∧ a < 1 / 2 - 2 * t - ε
  typeII_large : ∀ a : ℝ, q - 1 / 1000000 ≤ a → a ≤ r + 1 / 1000000 →
    Resonance t a cutoff
  support : 0 < θ ∧ θ < ν ∧ θ + ν = β ∧ 2 * θ < β ∧ γ = 1 / 2 + θ
  regular : t < 5 / 24 ∧ t < 2 / 5 * (1 - γ) ∧ 15 / 100 < β ∧
    7 / 12 < 1 - 2 * t ∧ 5 / 24 < (22 : ℝ) / 100
  fragmentation : β < (1 - γ) / 2 ∧ (1 - β) / 2 < 1 - γ
  mass_bounds : 1 / 7 < β ∧ β < 1 / 6 ∧ 1 - 4 * β < (1 - β) / 2
  three_factors : 1 / 3 < q ∧ q < r ∧ r < (1 - β) / 2 ∧
    (1 - β) / 2 < 1 - r - β ∧ 1 - r - β < 1 / 2 ∧ q < 1 / 2 - β
  ordered_slice : ∀ s : ℝ, r < s → s ≤ 1 / 2 →
    (1 - s) / 2 < q ∧ q < min s (1 - s - β)

/-- Exact compatibility range. At the upper endpoint the strict
Type I inequality fails. Small-factor slack depends on t, whereas
one cutoff works for every large-factor block over the whole range. -/
theorem double_powers (t : ℝ) :
    Inputs t (7 / 104) (59 / 104) (1537 / 10000) (1537 / 10000 - 7 / 104)
      (3462 / 10000) (3781 / 10000) ↔ 1 / 6 < t ∧ t < 9 / 52 := by
  constructor
  · intro hc
    have ht := hc.typeI.2.1
    exact ⟨hc.width.1, by linarith⟩
  rintro ⟨ht, hu⟩
  constructor
  · constructor <;> linarith
  · refine ⟨?_, ?_, ?_⟩ <;> linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · refine ⟨?_, ?_, ?_⟩ <;> linarith
  · intro a ha
    have hk : max (a + t - 1 / 2) t ≤ 59 / 104 + t - 1 / 2 :=
      max_le (by linarith) (by linarith)
    have hm : max 0 (a + 3 * t - 1) ≤ 59 / 104 + 3 * t - 1 :=
      max_le (by linarith) (by linarith)
    have hn : max 0 (a - 1 / 2) ≤ 59 / 104 - 1 / 2 :=
      max_le (by linarith) (by linarith)
    exact max_le (by linarith) (by linarith)
  · refine ⟨(9 / 52 - t) / 2, by linarith, ?_⟩
    intro a h₁ h₂
    constructor <;> linarith
  · exact fun _ ha hb => resonance ht hu ha hb
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · constructor <;> linarith
  · refine ⟨?_, ?_, ?_⟩ <;> linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro s hs hs'
    exact ⟨by linarith, lt_min (by linarith) (by linarith)⟩

end
end GrossCrossings.Directional.StripDouble
