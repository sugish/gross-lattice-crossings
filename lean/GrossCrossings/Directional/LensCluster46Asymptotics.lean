import GrossCrossings.Directional.LensCluster46Error
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A logarithmic borrow cutoff and two vanishing errors -/

noncomputable section
namespace GrossCrossings.Directional.LensCluster46

open Filter Topology

variable {p h : ℕ}

def cutoff (p h : ℕ) := Nat.clog p ((h+2)^2)

theorem cutoff_le (hp3 : 3 ≤ p) (hh : 4 ≤ h) : cutoff p h ≤ h := by
  apply Nat.clog_le_of_le_pow
  induction h, hh using Nat.le_induction with
  | base =>
    exact le_trans (by decide : (4+2)^2 ≤ 3^4) (Nat.pow_le_pow_left hp3 4)
  | succ i hi ih =>
    rw [pow_succ p]
    nlinarith [Nat.mul_le_mul_left (p^i) hp3]

theorem bad_product_le (hp : p.Prime) (hp3 : 3 ≤ p) (hh : 4 ≤ h) :
    (bad p h (cutoff p h)).card * (h+2) ≤ (p-1) * p^h := by
  have hb := cutoff_le hp3 hh
  have hc : (h+2)^2 ≤ p^(cutoff p h) := Nat.le_pow_clog hp.one_lt _
  calc
    _ ≤ p^(h-cutoff p h)*((p-1)*(h+2))*(h+2) :=
      Nat.mul_le_mul_right _ (bad_card hp hb)
    _ = (p-1)*(p^(h-cutoff p h)*(h+2)^2) := by ring
    _ ≤ (p-1)*(p^(h-cutoff p h)*p^(cutoff p h)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hb]

def badFraction (p h : ℕ) : ℝ := ((bad p h (cutoff p h)).card : ℝ) / (p^h : ℕ)

theorem bad_fraction_le (hp : p.Prime) (hp3 : 3 ≤ p) (hh : 4 ≤ h) :
    badFraction p h ≤ ((p-1:ℕ):ℝ) / ((h:ℝ)+2) := by
  have hp' : (0:ℝ) < (p^h:ℕ) := by exact_mod_cast Nat.pow_pos hp.pos
  rw [badFraction, div_le_div_iff₀ hp' (by positivity)]
  exact_mod_cast bad_product_le hp hp3 hh

theorem bad_fraction_zero (hp : p.Prime) (hp3 : 3 ≤ p) :
    Tendsto (badFraction p) atTop (𝓝 0) := by
  have ht : Tendsto (fun h : ℕ => (h:ℝ)+2) atTop atTop := by
    exact tendsto_atTop_mono (fun h : ℕ => show (h:ℝ) ≤ h+2 by linarith)
      tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun h : ℕ => ((p-1:ℕ):ℝ) / ((h:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards with h
    unfold badFraction
    positivity
  · filter_upwards [eventually_ge_atTop 4] with h hh using bad_fraction_le hp hp3 hh

theorem cutoff_log (hp : p.Prime) (hh : 2 ≤ h) :
    (cutoff p h : ℝ) + 1 ≤ 4 * Real.logb p h + 2 := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hh' : (2:ℝ) ≤ h := by exact_mod_cast hh
  rw [cutoff, ← Real.natCeil_logb_natCast, Nat.cast_pow, Real.logb_pow, Nat.cast_ofNat,
    Nat.cast_add, Nat.cast_ofNat]
  have hnn := Real.logb_nonneg hp' (show (1:ℝ) ≤ h+2 by linarith)
  have hc := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 2 * Real.logb p (h+2) by positivity)
  have hle := Real.logb_le_logb_of_le hp' (show (0:ℝ) < h+2 by linarith)
    (show (h:ℝ)+2 ≤ (h:ℝ)^2 by nlinarith)
  rw [Real.logb_pow, Nat.cast_ofNat] at hle
  linarith

theorem cutoff_scaled (hp : p.Prime) :
    Tendsto (fun h : ℕ => ((cutoff p h : ℝ)+1) / Real.sqrt h) atTop (𝓝 0) := by
  have hl : Tendsto (fun h : ℕ => Real.log h / Real.sqrt h) atTop (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun h : ℕ => 4 * ((Real.log h / Real.sqrt h) / Real.log p))
      atTop (𝓝 0) := by
    simpa using (hl.div_const (Real.log p)).const_mul 4
  have h₂ : Tendsto (fun h : ℕ => 2 / Real.sqrt h) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hu : Tendsto (fun h : ℕ => (4 * Real.logb p h + 2) / Real.sqrt h)
      atTop (𝓝 0) := by
    simp_rw [add_div, mul_div_assoc, Real.logb, div_right_comm _ (Real.log p)]
    simpa using h₁.add h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards with h
    positivity
  · filter_upwards [eventually_ge_atTop 2] with h hh
    exact div_le_div_of_nonneg_right (cutoff_log hp hh) (Real.sqrt_nonneg _)

#print axioms bad_fraction_zero
#print axioms cutoff_scaled

end GrossCrossings.Directional.LensCluster46
