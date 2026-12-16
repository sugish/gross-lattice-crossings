import GrossCrossings.Directional.StripDouble
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The edge of the two-strip exponent range

This module uses the exponent conditions in StripDouble. The final
transfer theorem takes the analytic lower estimate as a hypothesis.
-/

open Filter Asymptotics GrossCrossings.Directional.StripDouble

namespace GrossCrossings.Directional.StripEdge
noncomputable section

/-- The resonance calculation holds on the entire open Type II region,
with any admissible cutoff, independently of the chosen sieve parameters. -/
theorem resonance_of_exponents {t a δ : ℝ}
    (ht : 1 / 6 < t)
    (ha : 2 * t < a) (hb : a < (2 - 5 * t) / 3)
    (hd : a + t - 1 / 2 < δ) (he : δ < 3 / 2 - 4 * t - 2 * a) :
    Resonance t a δ := by
  constructor
  · exact ⟨ha, hb⟩
  · unfold h
    constructor <;> linarith
  · refine ⟨?_, ?_, ?_⟩ <;> linarith
  · unfold h goal raw
    constructor <;> linarith
  · exact ⟨by linarith, by unfold h; linarith, hd, he⟩
  · unfold h
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · unfold raw goal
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
    linarith
  · intro l hl
    unfold h
    constructor <;> linarith
  · intro l hl
    unfold goal
    rw [← lt_sub_iff_add_lt']
    exact max_lt (by linarith) (by linarith)
  · intro l hl
    linarith
  · linarith

/-- Simultaneous enlargement of both factor intervals and a single
resonance cutoff for all blocks of the enlarged second interval. -/
theorem common_margin (t : ℝ) :
    (1 / 6 < t ∧ t < 7 / 40) ↔
    (1 / 6 < t ∧ ∃ ε δ : ℝ, 0 < ε ∧
      (∀ a : ℝ, 3 / 40 - ε ≤ a → a ≤ 3 / 20 + ε →
        4 * t - 5 / 8 + ε < a ∧ a < 1 / 2 - 2 * t - ε) ∧
      (∀ a : ℝ, 7 / 20 - ε ≤ a → a ≤ 3 / 8 + ε → Resonance t a δ)) := by
  constructor
  · rintro ⟨ht, hu⟩
    refine ⟨ht, (7 / 40 - t) / 2,
      ((3 / 8 + t - 1 / 2) + (3 / 2 - 4 * t - 2 * (3 / 8))) / 2,
      by linarith, ?_, ?_⟩
    · intro a ha hb
      constructor <;> linarith
    · intro a ha hb
      apply resonance_of_exponents ht <;> linarith
  · rintro ⟨ht, ε, δ, he, hs, _⟩
    have h₁ := (hs (3 / 20) (by linarith) (by linarith)).2
    exact ⟨ht, by linarith⟩

/-- A list of small coordinates cannot first reach θ without a
subsum in [θ,2θ]. This includes the case θ = ν at the edge. -/
theorem tiny_total {θ : ℝ} (hθ : 0 < θ) (xs : List ℝ)
    (hsmall : ∀ x ∈ xs, x < θ)
    (hgap : ∀ ys : List ℝ, ys.Sublist xs → ¬ (θ ≤ ys.sum ∧ ys.sum ≤ 2 * θ)) :
    xs.sum < θ := by
  induction xs with
  | nil => simpa using hθ
  | cons x xs ih =>
    have h₁ := hsmall x (by simp)
    have h₂ := ih (fun y hy => hsmall y (by simp [hy]))
      (fun ys hys => hgap ys (hys.cons x))
    have h₃ := hgap (x :: xs) (List.Sublist.refl _)
    rw [List.sum_cons] at h₃ ⊢
    exact lt_of_not_ge (fun hn => h₃ ⟨hn, by linarith⟩)

/-- The boundary (1-β)/2 = 1-γ is harmless: the original
coordinate is strictly less than 1-β. -/
theorem supporting_bounds {t : ℝ} (ht : 1 / 6 < t) (hu : t < 7 / 40) :
    let θ : ℝ := 3 / 40
    let ν := θ
    let γ := 23 / 40
    let β := θ + ν
    let ρ := 1 / 20
    γ < 1 - 2 * t ∧ 1 / 2 + θ = γ ∧
    4 * t - 5 / 8 < ν ∧ t - 1 / 8 < ρ ∧ 1 + ρ - ν < 1 - ν / 10 ∧
    1 / 7 < β ∧ β < 1 / 6 ∧ 1 - 4 * β < (1 - β) / 2 ∧
    3 / 16 + (1 - 3 / 8 - t) / 2 < 1 - 3 / 8 - t ∧
    (∀ x : ℝ, 1 - γ ≤ x → x < 1 - β → β < x / 2 ∧ x / 2 < 1 - γ) ∧
    23 / 40 < 3 / 4 - t ∧ 3 / 4 - t < 7 / 12 ∧
    (7 : ℝ) / 12 - 23 / 40 = 1 / 120 ∧
    37 / 40 < 13 / 8 - 4 * t ∧ 13 / 8 - 4 * t = 4 * (3 / 4 - t) - 11 / 8 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try linarith
  intro x h₁ h₂
  constructor <;> linarith

/-- The candidate set can for instance select primes in a prescribed class. -/
def accepted (S : Finset ℕ) (P : ℝ) (Δ B : ℕ → ℝ) : Finset ℕ := by
  classical
  exact S.filter (fun p => P < (p : ℝ) ∧ (p : ℝ) ≤ 2 * P ∧ Δ p ≤ B p)

/-- Transfer the lower count for each fixed strip to the endpoint
with any positive loss in the deficit exponent. The extra power in
the lower count absorbs the cubic logarithm and the implicit constant.
The lower count itself is an analytic hypothesis. -/
theorem deficit_transfer (S : ℝ → Finset ℕ) (Δ : ℕ → ℝ)
    (lower : ∀ t : ℝ, 1 / 6 < t → t < 7 / 40 → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ P : ℝ in atTop, K * P ^ (13 / 8 - 4 * t) / (Real.log P) ^ 3 ≤
        ((accepted (S P) P Δ (fun _ => P ^ (3 / 4 - t))).card : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ P : ℝ in atTop, P ^ (37 / 40 : ℝ) ≤
      ((accepted (S P) P Δ (fun p => (p : ℝ) ^ (23 / 40 + ε))).card : ℝ) := by
  let t : ℝ := 7 / 40 - min (ε / 2) (1 / 240)
  have ht : 1 / 6 < t := by
    unfold t
    linarith [min_le_right (ε / 2) (1 / 240)]
  have hu : t < 7 / 40 := by
    unfold t
    exact sub_lt_self _ (lt_min (by linarith) (by linarith))
  have he : 3 / 4 - t ≤ 23 / 40 + ε := by
    unfold t
    linarith [min_le_left (ε / 2) (1 / 240)]
  obtain ⟨K, hK, hcount⟩ := lower t ht hu
  let ξ : ℝ := (13 / 8 - 4 * t) - 37 / 40
  have hξ : 0 < ξ := by unfold ξ; linarith
  have hlog : (fun P : ℝ => (Real.log P) ^ 3) =o[atTop] (fun P => P ^ ξ) := by
    simpa using isLittleO_log_rpow_rpow_atTop 3 hξ
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlog.def hK, hcount] with P hp hl hc
  have hp₀ : 0 < P := by linarith
  have hp' := Real.log_pos hp
  have hl' : (Real.log P) ^ 3 ≤ K * P ^ ξ := by
    simpa only [Real.norm_of_nonneg (show 0 ≤ (Real.log P) ^ 3 by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg hp₀.le ξ)] using hl
  apply le_trans _ (le_trans hc _)
  · apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ P ^ (37 / 40 : ℝ) * (K * P ^ ξ) :=
        mul_le_mul_of_nonneg_left hl' (Real.rpow_nonneg hp₀.le _)
      _ = K * (P ^ (37 / 40 : ℝ) * P ^ ξ) := by ring
      _ = _ := by rw [← Real.rpow_add hp₀, show 37 / 40 + ξ = 13 / 8 - 4 * t by
          unfold ξ; linarith]
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro p h
    unfold accepted at h ⊢
    obtain ⟨hpS, h₁, h₂, h₃⟩ := Finset.mem_filter.mp h
    apply Finset.mem_filter.mpr
    exact ⟨hpS, h₁, h₂, h₃.trans ((Real.rpow_le_rpow_of_exponent_le hp.le he).trans
      (Real.rpow_le_rpow hp₀.le h₁.le (by linarith)))⟩

/-- Energy proof, in exponent notation. Here g and A are exponents of
the common divisors removed at the two reductions. After the second
reduction the increase in the first energy is offset by the shorter
second variable, even when the reduced modulus is small. -/
theorem energy {t m g : ℝ} (ht : 1 / 6 < t) (hu : t < 7 / 40)
    (hm : m ≤ 23 / 40) (hg : 0 ≤ g) :
    let ε := (7 / 40 - t) / 4
    let K := m + t - 1 / 2
    let f := 1 / 2 - g
    0 < ε ∧ 2 * (K + ε) - 1 / 2 < 0 ∧
    K + t - 1 / 2 = m + 2 * t - 1 ∧
    K + t - 1 / 2 + (1 / 2 + t / 2 - m) = 5 * t / 2 - 1 / 2 ∧
    max (m + 2 * t - 1) (5 * t / 2 - 1 / 2) < -(1 / 16) ∧
    ∀ L S : ℝ, L ≤ K - g + ε → S ≤ t - g + ε →
      2 * L < f ∧ 2 * S < f ∧
      L + S - f ≤ K + t - 1 / 2 - g + 2 * ε ∧
      L + S - f + max 0 (f + t / 2 - m) < -(1 / 20) ∧
      ∀ A f' : ℝ, 0 ≤ A → f - 2 * A ≤ f' →
        L + S - A + (max 0 (2 * L - f') + max 0 (2 * (S - A) - f')) / 2 ≤ L + S := by
  dsimp only
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    max_lt (by linarith) (by linarith), ?_⟩
  intro L S hL hS
  have hl : 2 * L < 1 / 2 - g := by linarith
  have hs : 2 * S < 1 / 2 - g := by linarith
  refine ⟨hl, hs, by linarith, ?_, ?_⟩
  · rw [← lt_sub_iff_add_lt']
    exact max_lt (by linarith) (by linarith)
  · intro A f' hA hf
    have h₁ : max 0 (2 * L - f') ≤ 2 * A := max_le (by linarith) (by linarith)
    have h₂ : max 0 (2 * (S - A) - f') ≤ 0 := max_le le_rfl (by linarith)
    linarith

/-- On the improved four-term estimate the last two exponents are
dominated by the first. This includes the exact-coincidence term
(KJ/d)², without requiring a separate bound K² < d. -/
theorem typeI_sharp {t a : ℝ} (ht : 1 / 6 ≤ t) (hu : t < 1 / 5)
    (ha : a < 1 - 2 * t) :
    let K := a + t - 1 / 2
    let J := t
    let e := K + J - 1 / 2
    e = a + 2 * t - 1 ∧ e + (1 / 2 + t / 2 - a) = 5 * t / 2 - 1 / 2 ∧
    K - 1 / 2 = a + t - 1 ∧ 2 * K - t - 1 / 2 = 2 * a + t - 3 / 2 ∧
    2 * e ≤ e ∧
    max (max e (e + (1 / 2 + t / 2 - a))) (max (K - 1 / 2) (2 * K - t - 1 / 2)) =
      max (a + 2 * t - 1) (5 * t / 2 - 1 / 2) ∧
    max (a + 2 * t - 1) (5 * t / 2 - 1 / 2) < 0 := by
  dsimp only
  have he : a + t - 1 / 2 + t - 1 / 2 = a + 2 * t - 1 := by linarith
  have hf : a + 2 * t - 1 + (1 / 2 + t / 2 - a) = 5 * t / 2 - 1 / 2 := by linarith
  refine ⟨he, by linarith, by linarith, by linarith, by linarith, ?_,
    max_lt (by linarith) (by linarith)⟩
  rw [he, hf]
  apply max_eq_left
  exact le_trans (max_le (by linarith) (by linarith)) (le_max_left _ _)

/-- These ceilings are algebraic obstructions for the specified
open intervals, independently of the analytic bounds inside them. -/
theorem ceilings (t : ℝ) :
    ((∃ θ ν : ℝ, θ ≤ ν ∧ 4 * t - 5 / 8 < θ ∧ θ + ν < 1 / 2 - 2 * t) ↔
      t < 7 / 40) ∧
    (2 * t < (2 - 5 * t) / 3 ↔ t < 2 / 11) := by
  constructor
  · constructor
    · rintro ⟨θ, ν, h₁, h₂, h₃⟩
      linarith
    · intro ht
      exact ⟨3 / 40, 3 / 40, le_rfl, by linarith, by linarith⟩
  · constructor <;> intro h₁ <;> linarith

end
end GrossCrossings.Directional.StripEdge
