import GrossCrossings.Directional.PartnerSieveBox

/-!
# A cutoff at the critical scale

Take V = R^(3/7+η) in the fourth moment, with η small depending on ε.
Choose the order N of the finite differences only after fixing η.
-/

namespace GrossCrossings.Directional.FullEnergyScale
open Filter PartnerSieve PartnerScale

noncomputable def cutoff (η R : ℝ) := R^(3/7+η)

variable {R η ε D C E : ℝ} {N : ℕ}

theorem cutoff_small (hη : η ≤ 1/100) :
    ∀ᶠ R : ℝ in atTop, 32*cutoff η R^2 < R := by
  have h := tendsto_rpow_atTop (show 0 < 1-(3/7+η)*2 by linarith)
  filter_upwards [eventually_gt_atTop (0:ℝ), h.eventually (eventually_gt_atTop 32)] with R hr hp
  rw [Real.rpow_sub hr,Real.rpow_one,lt_div_iff₀ (by positivity)] at hp
  unfold cutoff
  rw [← Real.rpow_mul_natCast hr.le]
  push_cast
  exact hp

private theorem main_power (hR : 1 ≤ R) (hη : 0 < η) (hη' : η ≤ 1/100)
    (he : 4*η ≤ ε) :
    (width R^2/R^2)^4 * cutoff η R^(4+η) ≤ R^(2*ε-12/7) := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  unfold width cutoff
  rw [← Real.rpow_mul_natCast hr.le,← Real.rpow_natCast R 2,
    ← Real.rpow_sub hr,← Real.rpow_mul_natCast hr.le,← Real.rpow_mul hr.le,
    ← Real.rpow_add hr]
  apply Real.rpow_le_rpow_of_exponent_le hR
  push_cast
  nlinarith only [he,mul_le_mul_of_nonneg_right hη' hη.le,hη]

private theorem tail_power (hR : 1 ≤ R) (he : 0 < ε) (hN : 2 ≤ η*N) :
    (width R^2 * (R/(width R*cutoff η R))^N)^4 ≤ R^(2*ε-12/7) := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hh : R/(width R*cutoff η R) = R^(-η) := by
    unfold width cutoff
    rw [← Real.rpow_add hr,show -η = 1 - (4/7+(3/7+η)) by ring,
      Real.rpow_sub hr,Real.rpow_one]
  rw [hh]
  unfold width
  rw [← Real.rpow_mul_natCast hr.le,← Real.rpow_mul_natCast hr.le,
    ← Real.rpow_add hr,← Real.rpow_mul_natCast hr.le]
  apply Real.rpow_le_rpow_of_exponent_le hR
  push_cast
  linarith only [he,hN]

/-- The constants are uniform in the minor D and in the block. -/
theorem close_cutoff (hR : 1 ≤ R) (hD : R^2/2 ≤ D)
    (hη : 0 < η) (hη' : η ≤ 1/100) (he : 4*η ≤ ε) (hN : 2 ≤ η*N)
    (hC : 0 < C) (hE : 0 < E) :
    8 * ((C*width R^2/D)^4 * (E*cutoff η R^(4+η)) +
      (C*width R^2 * (2*R/(width R*cutoff η R))^N)^4) ≤
      (Real.sqrt (8*((2*C)^4*E+(C*2^N)^4)) * R^ε * h R)^2 := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hx : 0 < width R := by unfold width; positivity
  have hv : 0 < cutoff η R := by unfold cutoff; positivity
  have hp : C*width R^2/D ≤ 2*C*(width R^2/R^2) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hD).trans_eq ?_
    ring
  have h₁ : (C*width R^2/D)^4 * (E*cutoff η R^(4+η)) ≤
      (2*C)^4*E * R^(2*ε-12/7) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp 4)
      (by positivity : 0 ≤ E*cutoff η R^(4+η))).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (main_power hR hη hη' he) (by positivity))
    exact le_of_eq (by ring)
  have h₂ : (C*width R^2 * (2*R/(width R*cutoff η R))^N)^4 ≤
      (C*2^N)^4 * R^(2*ε-12/7) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (tail_power hR (show 0 < ε by linarith) hN) (by positivity))
    rw [mul_div_assoc,mul_pow]
    exact le_of_eq (by ring)
  have hz : (R^ε*h R)^2 = R^(2*ε-12/7) := by
    rw [h,← Real.rpow_add hr,← Real.rpow_mul_natCast hr.le]
    congr 1
    push_cast
    ring
  rw [mul_assoc _ (R^ε) (h R),mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity),hz,
    mul_assoc 8,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)

end GrossCrossings.Directional.FullEnergyScale
