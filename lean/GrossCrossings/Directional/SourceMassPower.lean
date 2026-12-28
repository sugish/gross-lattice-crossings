import GrossCrossings.Directional.SourceMassGrid
import GrossCrossings.Directional.PartnerDivisor

/-!
# Uniform decay of the source error in the critical block box

At β = 6/7 take L comparable to R^(1/8). The off-diagonal incidence
error saves R^(-1/8) before accounting for the divisor factors. The
explicit exponent 1/16 below leaves room for both factors. All implied
constants are uniform over the integer parameters in the box.
-/

namespace GrossCrossings.Directional.SourceMass

open Filter Finset

noncomputable section

/-- Scales for the selected rows. A common constant C absorbs all
fixed dilation factors. In particular U controls both the support
diameter and the off-diagonal entry of the binary block. -/
structure Box (C R : ℝ) (D M U H L : ℕ) : Prop where
  lower : R^2/C ≤ D
  upper : (D:ℝ) ≤ C * R^2
  coeff : (M:ℝ) ≤ C * R
  width : (U:ℝ)+H ≤ C * R^(4/7:ℝ)
  cutoff_lower : R^(1/8:ℝ)/C ≤ L
  cutoff_upper : (L:ℝ) ≤ C * R^(1/8:ℝ)

variable {D M U H L : ℕ} {C R : ℝ}

theorem Box.pos (h : Box C R D M U H L) (hC : 0 < C) (hR : 0 < R) :
    0 < D ∧ 0 < L := by
  exact ⟨Nat.cast_pos.mp ((by positivity : 0 < R^2/C).trans_le h.lower),
    Nat.cast_pos.mp ((by positivity : 0 < R^(1/8:ℝ)/C).trans_le h.cutoff_lower)⟩

private theorem rate_div {a b : ℝ} (hR : 1 ≤ R) (hC : 0 < C) (ha : 0 ≤ a)
    (hb : b ≤ 2 - 1/8) (hd : R^2/C ≤ D) :
    a * R^b / D ≤ a*C * R^(-(1/8):ℝ) := by
  have hR₀ := zero_lt_one.trans_le hR
  calc
    _ ≤ a * R^b / (R^2/C) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hd
    _ = a*C * R^(b-2) := by
      rw [Real.rpow_sub hR₀, Real.rpow_two, div_div_eq_mul_div]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR (by linarith only [hb])) (by positivity)

private def constant (C : ℝ) := 144*(C^2*C) + 144*(C^2*C) + 9*((2*C^3)^2*C + C)

private theorem box_rate (hR : 1 ≤ R) (hC : 0 < C) (h : Box C R D M U H L) :
    rate D M U H L ≤ (D.divisors.card : ℝ)^2 * (constant C * R^(-(1/8):ℝ)) := by
  have hR₀ := zero_lt_one.trans_le hR
  have hu := (le_add_of_nonneg_right (Nat.cast_nonneg H : (0:ℝ) ≤ H)).trans h.width
  have h₁ : (U:ℝ)^2 / D ≤ C^2*C * R^(-(1/8):ℝ) := by
    refine le_trans ?_ (rate_div (b := (4/7)*2) hR hC (sq_nonneg C) (by norm_num) h.lower)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have he := pow_le_pow_left₀ (Nat.cast_nonneg U) hu 2
    rw [mul_pow, ← Real.rpow_mul_natCast hR₀.le] at he
    simpa using he
  have h₂ : (U:ℝ)*M / D ≤ C^2*C * R^(-(1/8):ℝ) := by
    refine le_trans ?_ (rate_div (b := (4/7)+1) hR hC (sq_nonneg C) (by norm_num) h.lower)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [Real.rpow_add hR₀, Real.rpow_one, sq, mul_mul_mul_comm]
    exact mul_le_mul hu h.coeff (by positivity) (by positivity)
  have h₃ : (((U:ℝ)+H)*(2*(L:ℝ)^2))^2 / D ≤ (2*C^3)^2*C * R^(-(1/8):ℝ) := by
    refine le_trans ?_ (rate_div (b := (4/7+1/8*2)*2)
      hR hC (sq_nonneg _) (by norm_num) h.lower)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hmul := mul_le_mul h.width
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h.cutoff_upper 2)
        (show (0:ℝ) ≤ 2 by norm_num)) (by positivity) (by positivity)
    refine (pow_le_pow_left₀ (by positivity) hmul 2).trans_eq ?_
    rw [show R^(((4/7+1/8*2)*2):ℝ) = (R^(4/7+1/8*2:ℝ))^2 by
      rw [← Real.rpow_mul_natCast hR₀.le]; norm_num]
    rw [Real.rpow_add hR₀]
    rw [show R^((1/8:ℝ)*2) = (R^(1/8:ℝ))^2 by
      rw [← Real.rpow_mul_natCast hR₀.le]; norm_num]
    ring
  have h₄ : 1/(L:ℝ) ≤ C * R^(-(1/8):ℝ) := by
    refine (one_div_le_one_div_of_le (by positivity) h.cutoff_lower).trans_eq ?_
    rw [Real.rpow_neg hR₀.le]
    field_simp
  have hs : D.primeFactors ⊆ D.divisors := by
    intro p hp
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp,
      (h.pos hC hR₀).1.ne'⟩
  have hfactor : (D.primeFactors.card:ℝ)*D.divisors.card ≤ (D.divisors.card:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)
  unfold rate constant
  exact mul_le_mul hfactor (by linarith only [h₁,h₂,h₃,h₄]) (by positivity) (by positivity)

/-- Uniform over all rows obeying the box inequalities. -/
theorem rate_power (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R : ℝ), 1 ≤ R → ∀ D M U H L : ℕ, Box C R D M U H L →
      rate D M U H L ≤ K * R^(-(1/16):ℝ) := by
  obtain ⟨A,hA,ht⟩ := PartnerDivisor.divisor_subpower (show (0:ℝ) < 1/64 by norm_num)
  have hp : 0 < constant C := by unfold constant; positivity
  refine ⟨(A*C^(1/64:ℝ))^2 * constant C, by positivity, ?_⟩
  intro R hR D M U H L h
  have hr := zero_lt_one.trans_le hR
  have hu := (ht D).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) h.upper (by norm_num)) hA.le)
  rw [Real.mul_rpow hC.le (sq_nonneg _), ← Real.rpow_natCast_mul hr.le,
    ← mul_assoc] at hu
  refine (box_rate hR hC h).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2) (by positivity :
      0 ≤ constant C * R^(-(1/8):ℝ))).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hr.le, mul_mul_mul_comm, ← Real.rpow_add hr]
  congr 2
  norm_num

theorem rate_small (hC : 0 < C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ D M U H L : ℕ, Box C R D M U H L → rate D M U H L ≤ δ := by
  obtain ⟨K,_,hb⟩ := rate_power hC
  have ht := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/16 by norm_num)).const_mul K
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop 1, ht.eventually (gt_mem_nhds hδ)] with R hR h
  exact fun D M U H L hh => (hb R hR D M U H L hh).trans (le_of_lt h)

end
end GrossCrossings.Directional.SourceMass
