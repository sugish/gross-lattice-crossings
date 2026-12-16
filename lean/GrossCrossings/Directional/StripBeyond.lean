import GrossCrossings.Directional.StripEdge
import Mathlib.Data.Finset.Powerset

/-!
# Continuing the two-strip sieve past equal thresholds

Coordinates are indexed by positions, even when some masses coincide.
The following finite convolution identity takes every subset of the
middle positions and every subset of the large positions exactly once.
It does not supply an estimate for the lower sieve integral.
-/

open Finset GrossCrossings.Directional.StripDouble

namespace GrossCrossings.Directional.StripBeyond
noncomputable section

variable {ι κ : Type*}

private theorem layer (M : Finset ι) (n : ℕ) (x : ℝ) :
    (∑ I ∈ M.powerset, if I.card = n then x else 0) =
      (M.card.choose n : ℝ) * x := by
  classical
  have h : M.powerset.filter (fun I => I.card = n) = M.powersetCard n := by
    ext I
    simp
  rw [← sum_filter, h, sum_const, card_powersetCard, nsmul_eq_mul]

def correction (m : ℕ) (F₀ : ℝ) : ℝ :=
  (1 - (m : ℝ)) * F₀ - 26 * (m.choose 2 : ℝ)

def weight [DecidableEq κ] (g₀ : Finset κ → ℝ) (I : Finset ι) (J : Finset κ) : ℝ :=
  (if I.card = 0 then g₀ J else 0) - (if I.card = 1 then g₀ J else 0) -
    (if I.card = 2 then (if J = ∅ then 26 else 0) else 0)

theorem convolution [DecidableEq κ] (M : Finset ι) (L : Finset κ) (g₀ : Finset κ → ℝ) :
    (∑ J ∈ L.powerset, ∑ I ∈ M.powerset, weight g₀ I J) =
      correction M.card (∑ J ∈ L.powerset, g₀ J) := by
  simp only [weight, sum_sub_distrib, layer, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, one_mul, ← mul_sum]
  simp [correction]
  ring

/-- In fact the one-sided lower bound alone suffices for the sign. -/
theorem correction_le {m : ℕ} (hm : 1 ≤ m) {F₀ : ℝ} (hf : -25 ≤ F₀) :
    correction m F₀ ≤ -((m : ℝ) - 1) := by
  cases m with
  | zero => omega
  | succ n =>
    unfold correction
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (show 0 ≤ F₀ + 25 by linarith)
    have h₂ := Nat.cast_nonneg (α := ℝ) (n.choose 2)
    linarith

theorem convolution_nonpos [DecidableEq κ] (M : Finset ι) (L : Finset κ)
    (g₀ : Finset κ → ℝ) (hm : 1 ≤ M.card)
    (hf : |∑ J ∈ L.powerset, g₀ J| ≤ 25) :
    (∑ J ∈ L.powerset, ∑ I ∈ M.powerset, weight g₀ I J) ≤ 0 ∧
    ((∑ J ∈ L.powerset, ∑ I ∈ M.powerset, weight g₀ I J) = 0 ↔ M.card = 1) := by
  rw [convolution]
  have hx := correction_le hm (abs_le.mp hf).1
  have hc : (1 : ℝ) ≤ M.card := by exact_mod_cast hm
  refine ⟨by linarith, ?_, ?_⟩
  · intro h
    have h' : (M.card : ℝ) = 1 := by linarith
    exact_mod_cast h'
  · intro h
    rw [h]
    norm_num [correction, Nat.choose]

private theorem layer_bound (L : Finset κ) (hl : L.card ≤ 6)
    (n : ℕ) (p : Finset κ → Prop) [DecidablePred p] :
    let x := ∑ J ∈ L.powerset,
      if J.card = n then (if p J then (1 : ℝ) else 0) else 0
    0 ≤ x ∧ x ≤ ((6 : ℕ).choose n : ℝ) := by
  constructor
  · apply sum_nonneg
    intro J _
    split_ifs <;> norm_num
  · apply le_trans (b := ∑ J ∈ L.powerset, if J.card = n then (1 : ℝ) else 0)
    · apply sum_le_sum
      intro J _
      split_ifs <;> norm_num
    · rw [layer, mul_one]
      exact_mod_cast Nat.choose_le_choose n hl

/-- The original weight on the large positions only. -/
def edgeWeight (w : κ → ℝ) (c : ℝ) (J : Finset κ) : ℝ :=
  let s := ∑ x ∈ J, w x
  (if J.card = 0 then 1 else 0) -
    (if J.card = 1 then (if s ≤ 1 / 2 then 1 else 0) else 0) +
    (if J.card = 2 then (if c < s ∧ s < 1 / 2 then 1 else 0) else 0) -
    (if J.card = 3 then (if s ≤ 1 / 2 then 1 else 0) else 0)

theorem edge_bound (L : Finset κ) (hl : L.card ≤ 6) (w : κ → ℝ) (c : ℝ) :
    |∑ J ∈ L.powerset, edgeWeight w c J| ≤ 25 := by
  have h₁ := layer_bound L hl 1 (fun J => (∑ x ∈ J, w x) ≤ 1 / 2)
  have h₂ := layer_bound L hl 2 (fun J =>
    c < (∑ x ∈ J, w x) ∧ (∑ x ∈ J, w x) < 1 / 2)
  have h₃ := layer_bound L hl 3 (fun J => (∑ x ∈ J, w x) ≤ 1 / 2)
  simp only [edgeWeight, sum_sub_distrib, sum_add_distrib, layer L 0,
    Nat.choose_zero_right, Nat.cast_one, one_mul]
  norm_num [Nat.choose] at h₁ h₂ h₃
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A middle entry is enough. More than one forces strict negativity. -/
theorem middle_sign [DecidableEq κ] (M : Finset ι) (L : Finset κ)
    (hm : 1 ≤ M.card) (hl : L.card ≤ 6) (w : κ → ℝ) (c : ℝ) :
    let F := ∑ J ∈ L.powerset, ∑ I ∈ M.powerset, weight (edgeWeight w c) I J
    F ≤ 0 ∧ (F = 0 ↔ M.card = 1) :=
  convolution_nonpos M L _ hm (edge_bound L hl w c)

/-- Start at zero or at one middle coordinate y. Extra coordinates
below ν cannot cross θ while avoiding the closed forbidden interval. -/
theorem shifted_total {y θ ν : ℝ} (hy : y < θ) (xs : List ℝ)
    (hsmall : ∀ x ∈ xs, x < ν)
    (hgap : ∀ ys : List ℝ, ys.Sublist xs →
      ¬ (θ ≤ y + ys.sum ∧ y + ys.sum ≤ θ + ν)) :
    y + xs.sum < θ := by
  induction xs with
  | nil => simpa using hy
  | cons x xs ih =>
    have h₁ := hsmall x (by simp)
    have h₂ := ih (fun z hz => hsmall z (by simp [hz]))
      (fun ys hys => hgap ys (hys.cons x))
    have h₃ := hgap (x :: xs) (List.Sublist.refl _)
    rw [List.sum_cons] at h₃ ⊢
    exact lt_of_not_ge (fun hn => h₃ ⟨hn, by linarith⟩)

/-- The hypotheses used by the shifted parameter calculation. The
numerical lower bound for the residual integral is not among them. -/
structure Parameters (ε t θ b ν γ q r : ℝ) : Prop where
  middle : 73 / 1000 ≤ ν ∧ ν < θ ∧ θ + ν = b ∧ θ - ν = 3 * ε
  support : 3 * θ < γ ∧ 1 / 2 + θ = γ
  counts : 14 * ν > 1 ∧ 13 * θ < 1 ∧ 2 * ν + 6 * b > 1 ∧ 1 / 7 < b ∧ b < 1 / 6
  split_two : ∀ x : ℝ, 1 - γ ≤ x → x < 2 * (1 - γ) → b < x / 2 ∧ x / 2 < 1 - γ
  split_three : ∀ x : ℝ, 2 * (1 - γ) ≤ x → x ≤ 1 → b < x / 3 ∧ x / 3 < 1 - γ
  disjoint : 1 - 2 * b < 2 * q
  typeI : 1 / 2 < γ ∧ γ < 1 - 2 * t ∧ t < 1 / 5
  typeII_small : ∀ a : ℝ, θ - ε / 8 ≤ a → a ≤ b + ε / 8 →
    4 * t - 5 / 8 + ε / 8 < a ∧ a < 1 / 2 - 2 * t - ε / 8
  typeII_large : q < r ∧ ∃ δ : ℝ, ∀ a : ℝ, q - ε / 8 ≤ a → a ≤ r + ε / 8 →
    Resonance t a δ
  supply : 1 / 4 - t > 1 / 14
  comparison : t < 176 / 1000 ∧ (176 : ℝ) / 1000 < 435 / 1000 * (1 - 595 / 1000) ∧
    (7 : ℝ) / 12 + 1 / 100 < 595 / 1000 ∧ t < 18 / 100 ∧ (18 : ℝ) / 100 < 19 / 100
  boundary : t - 1 / 8 < 51 / 1000 ∧ 1 + 51 / 1000 - ν ≤ 978 / 1000 ∧
    978 / 1000 < 1 - ν / 10
  squares : 2 * t - 1 / 8 < 226 / 1000 ∧ (3 : ℝ) / 4 + 226 / 1000 < 1 ∧
    ν + 226 / 1000 < 1
  powers : 3 / 4 - t ≥ 23 / 40 - ε / 8 ∧ 13 / 8 - 4 * t ≥ 37 / 40 - ε / 2 ∧
    13 / 8 - 4 * t = 4 * (3 / 4 - t) - 11 / 8

/-- This works for the full indicated range of real ε, even if the
eventual application only uses rational cutoffs. -/
theorem beyond {ε t : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 1000)
    (ht : 1 / 6 < t) (hu : t ≤ 7 / 40 + ε / 8) :
    Parameters ε t (3 / 40 + ε) (3 / 20 - ε) (3 / 40 - 2 * ε)
      (23 / 40 + ε) (7 / 20 + 2 * ε) (3 / 8 - ε) := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · constructor <;> linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro x hx hy
    constructor <;> linarith
  · intro x hx hy
    constructor <;> linarith
  · linarith
  · refine ⟨?_, ?_, ?_⟩ <;> linarith
  · intro a ha hb
    constructor <;> linarith
  · refine ⟨by linarith, (((3 / 8 - ε) + t - 1 / 2) +
        (3 / 2 - 4 * t - 2 * (3 / 8 - ε))) / 2, ?_⟩
    intro a ha hb
    apply StripEdge.resonance_of_exponents ht <;> linarith
  · linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · refine ⟨?_, ?_, ?_⟩ <;> linarith
  · refine ⟨?_, ?_, ?_⟩ <;> linarith
  · refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem beyond_endpoint {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 1000) :
    let t := 7 / 40 + ε / 8
    Parameters ε t (3 / 40 + ε) (3 / 20 - ε) (3 / 40 - 2 * ε)
      (23 / 40 + ε) (7 / 20 + 2 * ε) (3 / 8 - ε) ∧
    3 / 4 - t = 23 / 40 - ε / 8 ∧ 3 / 4 - t < 23 / 40 ∧
    13 / 8 - 4 * t = 37 / 40 - ε / 2 ∧
    7 / 12 - (3 / 4 - t) = 1 / 120 + ε / 8 := by
  dsimp only
  exact ⟨beyond he he' (by linarith) le_rfl, by linarith, by linarith, by linarith, by linarith⟩

/-- Two exact specializations. The second is an exponent check only,
just like the first. Positivity of the integral is a separate matter. -/
theorem numerical_parameters :
    (Parameters (1 / 12500) (17501 / 100000) (7508 / 100000)
      (14992 / 100000) (7484 / 100000) (57508 / 100000)
      (35016 / 100000) (37492 / 100000) ∧
      (3 : ℝ) / 4 - 17501 / 100000 = 57499 / 100000 ∧
      (13 : ℝ) / 8 - 4 * (17501 / 100000) = 92496 / 100000) ∧
    (Parameters (1 / 10000) (14001 / 80000) (751 / 10000)
      (1499 / 10000) (748 / 10000) (5751 / 10000)
      (3502 / 10000) (3749 / 10000) ∧
      (3 : ℝ) / 4 - 14001 / 80000 = 45999 / 80000 ∧
      (13 : ℝ) / 8 - 4 * (14001 / 80000) = 18499 / 20000) := by
  constructor
  · refine ⟨?_, by linarith, by linarith⟩
    convert (beyond_endpoint (ε := 1 / 12500) (by norm_num) (by norm_num)).1 using 1 <;> norm_num
  · refine ⟨?_, by linarith, by linarith⟩
    convert (beyond_endpoint (ε := 1 / 10000) (by norm_num) (by norm_num)).1 using 1 <;> norm_num

end
end GrossCrossings.Directional.StripBeyond
