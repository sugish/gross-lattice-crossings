import GrossCrossings.Directional.PartnerScaleUnit

/-!
# From counts of coprime partners to their totient-weighted mass

A lower bound for all coprime blocks costs one additional logarithm.
A lower bound restricted to rough blocks keeps the original logarithmic
loss. The estimates hold simultaneously on every source row.
-/

open Finset Filter
open scoped Topology

namespace GrossCrossings.Directional.PartnerScale
noncomputable section

def coprimeMass (s : Finset ℕ) (m : ℕ → ℕ) (D : ℕ) : ℝ :=
  ∑ E ∈ s.filter (Nat.Coprime D), (m E : ℝ)

theorem unitMass_from_subset {s r : Finset ℕ} (m : ℕ → ℕ) (D : ℕ) {A L : ℝ}
    (hr : r ⊆ s) (hl : 0 ≤ L) (hb : ∀ E ∈ r, 0 < E ∧ A * E ≤ L * E.totient) :
    A * coprimeMass r m D ≤ L * unitMass s m D := by
  have hm : unitMass r m D ≤ unitMass s m D :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hr) (fun _ _ _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hl)
  rw [coprimeMass, unitMass, mul_sum, mul_sum]
  refine sum_le_sum fun E hE => ?_
  obtain ⟨he, ht⟩ := hb E (mem_filter.mp hE).1
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < E)]
  convert mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (m E)) using 1 <;> ring

variable {s r : ℝ → Finset ℕ} {m : ℝ → ℕ → ℕ} {c ρ : ℝ}

theorem Box.rows (hs : Box s) : ∀ᶠ R in atTop, ∀ E ∈ s R,
    0 < E ∧ (E : ℝ) ≤ 2 * R ^ 2 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), hs.small (by norm_num : (0 : ℝ) < 1/2)]
    with R hR hb
  intro E hE
  obtain ⟨hl, hu⟩ := abs_le.mp (hb E hE)
  have hp : (0 : ℝ) < E := by linarith only [hl, sq_pos_of_pos hR]
  exact ⟨by exact_mod_cast hp, by linarith only [hu, sq_pos_of_pos hR]⟩

theorem Box.unit_log (hs : Box s) (m : ℝ → ℕ → ℕ) :
    ∀ᶠ R in atTop, ∀ D, Real.log 2 * coprimeMass (s R) (m R) D ≤
      4 * Real.log R * unitMass (s R) (m R) D := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), hs.rows] with R hR H
  intro D
  have hz := Real.log_nonneg (show 1 ≤ R by linarith)
  exact unitMass_from_subset _ _ (Subset.refl _) (by positivity) fun E hE =>
    ⟨(H E hE).1, totient_box hR (H E hE).1 (H E hE).2⟩

/-- Counts over all coprime blocks, with any fixed power of logarithmic
loss, give the expected uniform bound with one more logarithm. -/
theorem Box.unit_from_count (hs : Box s) (k : ℕ) :
    ∀ᶠ R in atTop, ∀ D, c * T R ≤ Real.log R ^ k * coprimeMass (s R) (m R) D →
      (Real.log 2 / 4 * c) * T R ≤ Real.log R ^ (k + 1) * unitMass (s R) (m R) D := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), hs.unit_log m] with R hR H
  intro D hm
  have hz := Real.log_nonneg hR
  have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have h₁ := mul_le_mul_of_nonneg_left hm h2.le
  have h₂ := mul_le_mul_of_nonneg_left (H D) (pow_nonneg hz k)
  rw [pow_succ]
  linarith only [h₁, h₂]

/-- Uniformly in a box, primes at least R^ρ exceed the number of
distinct prime factors for large R. -/
theorem Box.unit_rough (hs : Box s) (m : ℝ → ℕ → ℕ) (hρ : 0 < ρ)
    (hr : ∀ᶠ R in atTop, r R ⊆ s R ∧
      ∀ E ∈ r R, ∀ p ∈ E.primeFactors, R ^ ρ ≤ p) :
    ∀ᶠ R in atTop, ∀ D, coprimeMass (r R) (m R) D ≤ 2 * unitMass (s R) (m R) D := by
  have hlim := (isLittleO_log_rpow_atTop hρ).tendsto_div_nhds_zero
  have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hs.rows, hr,
    hlim.eventually (gt_mem_nhds (show 0 < Real.log 2 / 4 by positivity))]
    with R hR H hr' hlt
  have hp : 0 < R := by linarith
  rw [div_lt_iff₀ (by positivity : 0 < R ^ ρ)] at hlt
  intro D
  rw [← one_mul (coprimeMass _ _ _)]
  refine unitMass_from_subset _ _ hr'.1 (by norm_num) ?_
  intro E hE
  obtain ⟨he, hu⟩ := H E (hr'.1 hE)
  refine ⟨he, ?_⟩
  rw [one_mul]
  suffices h : ∀ p ∈ E.primeFactors, E.primeFactors.card < p by
    exact_mod_cast totient_half E h
  intro p hpr
  have ht := Real.log_le_log (by positivity) hu
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at ht
  push_cast at ht
  have h₂ := Real.log_le_log (by norm_num) hR
  have hω : (E.primeFactors.card : ℝ) < R ^ ρ := by
    apply lt_of_mul_lt_mul_right _ h2.le
    linarith only [card_log he, ht, h₂, hlt, h2]
  exact_mod_cast hω.trans_le (hr'.2 E hE p hpr)

end
end GrossCrossings.Directional.PartnerScale
