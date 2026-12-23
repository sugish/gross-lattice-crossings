import GrossCrossings.Directional.SignFiberHorizontalLink

/-!
# Uniform exponential error in the horizontal section

The bound is uniform in the fixed rows, translations and arc lengths.
When r ≤ m and j ≥ δm, it is at most exp(-δm/128) for all sufficiently
large m. The threshold depends only on δ.
-/

namespace GrossCrossings.Directional.SignFiberHorizontalExp

open Finset Real Filter Topology SignFiberSignPairs SignFiberHorizontalLink
  SignFiberHaarPair SignFiberGrid SignFiberClipped SignFiberArc
noncomputable section

/-- The floor in the single-arc estimate can be removed by raising to the
eighth power, using (31/32)^8 ≥ 1/2. -/
theorem rate_le (j : ℕ) : rate j ≤ 6 * (31/32 : ℝ) ^ j := by
  have he : (1/2 : ℝ)^(j/4+1) ≤ ((31/32 : ℝ) ^ j)^2 := calc
    _ ≤ ((31/32 : ℝ)^8)^(j/4+1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  apply le_of_sq_le_sq _ (by positivity)
  rw [rate, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity), mul_pow,
    div_eq_mul_one_div, ← one_div_pow]
  exact mul_le_mul (by norm_num) he (by positivity) (by positivity)

/-- A common elementary envelope for the collision error and both moment errors. -/
def envelope (m j : ℕ) : ℝ := 8 * (m : ℝ)^2 * (63/64 : ℝ)^j

theorem envelope_nonneg (m j : ℕ) : 0 ≤ envelope m j := by
  unfold envelope
  positivity

theorem cost_le {r m : ℕ} {ℓ : ℝ} (hr : r ≤ m) (hℓ : ℓ ≤ 1) (j : ℕ) :
    (r : ℝ) * ((r : ℝ) - 1) / (2 * 2 ^ j) +
      (r : ℝ) * Real.sqrt (4 * rate j + 2 * (8/9 : ℝ) ^ j + 2 * ℓ * rate j) ≤
      envelope m j := by
  have hε : 0 ≤ rate j := by unfold rate; positivity
  have hsq : Real.sqrt (4 * rate j + 2 * (8/9 : ℝ) ^ j + 2 * ℓ * rate j) ≤
      7 * (63/64 : ℝ)^j := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have ht : (8/9 : ℝ)^j ≤ (31/32 : ℝ)^j :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hu : (31/32 : ℝ)^j ≤ ((63/64 : ℝ)^j)^2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    rw [mul_pow]
    linarith only [ht, hu, rate_le j, mul_le_mul_of_nonneg_right hℓ hε,
      sq_nonneg ((63/64 : ℝ)^j)]
  have hr' : (r : ℝ) ≤ m := by exact_mod_cast hr
  have hr₂ : (r : ℝ) ≤ (m : ℝ)^2 := by
    exact_mod_cast hr.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hcoll : (r : ℝ) * ((r : ℝ) - 1) / (2 * 2 ^ j) ≤ (m : ℝ)^2 * (63/64 : ℝ)^j := calc
    _ = ((r : ℝ) * ((r : ℝ)-1) / 2) * (1/2 : ℝ)^j := by
      rw [div_pow, one_pow]
      ring
    _ ≤ (m : ℝ)^2 * (1/2 : ℝ)^j :=
      mul_le_mul_of_nonneg_right (by nlinarith [show (0:ℝ) ≤ r by positivity]) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
  have hmul := mul_le_mul hr₂ hsq (Real.sqrt_nonneg _) (by positivity)
  unfold envelope
  linarith only [hcoll, hmul]

/-- The threshold is independent of j, the local orders and the chosen translated arc. -/
theorem envelope_exp {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ j : ℕ, δ * m ≤ (j : ℝ) →
      envelope m j ≤ exp (-δ/128*m) := by
  have ht : Tendsto (fun m : ℕ => δ/128 * (m : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  have hu := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ht).div_const ((δ/128)^2)
  rw [zero_div] at hu
  filter_upwards [hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with m hm
  intro j hj
  have h : (63/64 : ℝ)^j ≤ exp (-δ/64 * m) := calc
    _ ≤ exp (-1/64)^j := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (-1/64)]) _
    _ ≤ _ := by rw [← exp_nat_mul, exp_le_exp]; linarith only [hj]
  have hp : (m : ℝ)^2 * exp (-(δ/128 * m)) ≤ 1/8 := by
    simp only [Function.comp_apply] at hm
    refine le_trans (le_of_eq ?_) hm.le
    field_simp
  unfold envelope
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 8 * (m : ℝ)^2)).trans ?_
  rw [show -δ/64 * (m : ℝ) = -(δ/128 * (m : ℝ)) + -δ/128 * (m : ℝ) by ring, exp_add,
    ← mul_assoc]
  exact mul_le_of_le_one_left (exp_pos _).le (by linarith only [hp])

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exact expected fraction of ordered distinct tuples of passing rows. -/
def fraction (N : ι → ℕ) (y : ∀ i, Point (N i)) (c : Circle) (ℓ : ℝ) (r : ℕ) : ℝ :=
  (∑ u, ((hits (abscissa N y) c ℓ u).card.descFactorial r : ℝ) /
    ((2 : ℝ) ^ Fintype.card ι) ^ r) / Fintype.card (∀ i, Row (y i))

variable [Nonempty ι]

/-- Pointwise horizontal estimate in the notation of the vertical section integral. -/
theorem profile_bound (N : ι → ℕ) (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (y : ∀ i, Point (N i)) (h₂ : ∀ i, 2 ≤ N i) {r m : ℕ} (hr : r ≤ m)
    {z : ℝ} (hz : 0 < z) (c : Circle) (v : ℝ) :
    |fraction N y c (min 1 (width v / z)) r - profile z r v| ≤
      envelope m (Fintype.card ι) := by
  have hℓ : 0 ≤ min 1 (width v / z) := le_min zero_le_one (by unfold width; positivity)
  exact (row_distinct N hc y h₂ hℓ (min_le_left _ _) c r).trans (cost_le hr (min_le_left _ _) _)

/-- Uniformity over changing finite products, rows, heights and centers,
with the same order cutoff as in the explicit envelope. -/
theorem profile_exp {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ],
      δ * m ≤ (Fintype.card κ : ℝ) →
      ∀ (N : κ → ℕ), Pairwise (fun i j => (N i).Coprime (N j)) →
      ∀ y : (∀ i, Point (N i)), (∀ i, 2 ≤ N i) →
      ∀ r ≤ m, ∀ z : ℝ, 0 < z → ∀ (c : Circle) (v : ℝ),
      |fraction N y c (min 1 (width v / z)) r - profile z r v| ≤ exp (-δ/128*m) := by
  filter_upwards [envelope_exp hδ] with m hm
  intro κ _ _ _ hj N hc y h₂ r hr z hz c v
  exact (profile_bound N hc y h₂ hr hz c v).trans (hm _ hj)

end
end GrossCrossings.Directional.SignFiberHorizontalExp
