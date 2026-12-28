import GrossCrossings.Directional.ArrivalRealPrimes

/-!
# Quantitative dyadic upper estimate

All widths are allowed in [0,1]. The second term pays for enlarging
a narrower box to a width at which the elementary sieve is effective.
-/

namespace GrossCrossings.Directional.Arrival
open Real Finset
noncomputable section

/-- A single finite-scale bound including the rounding losses. -/
theorem dyadic_upper {P C h : ℝ} {S : Finset ℕ}
    (hp : 126^(180:ℕ) ≤ P) (hc : 1 ≤ C) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hs : S ⊆ dyadic P) (hw : ∀ p ∈ S, Witness C (√h) p) :
    (S.card : ℝ) / (dyadic P).card ≤
      21600 * (12*C)^6 / log 4 * ((P^(2/7:ℝ) * h)^(7/2:ℝ) + P^(-(1/20:ℝ))) := by
  have hp' : 8192 ≤ P := by
    apply le_trans _ hp
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 126)
      (by decide : (2:ℕ) ≤ 180))
    norm_num
  have hp0 : 0 ≤ P := by linarith
  have hU : (126:ℝ)^3 ≤ P^(1/60:ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hp (by norm_num : 0 ≤ (1/60:ℝ))
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 126),
      show (↑(180:ℕ):ℝ) * (1/60) = ↑(3:ℕ) by norm_num,Real.rpow_natCast] at h
    exact h
  have hd : √h ≤ 1 := by simpa using Real.sqrt_le_sqrt hh'
  have hpop : ∀ p ∈ S, p.Prime ∧ P < p ∧ (p:ℝ) ≤ 2*P :=
    fun _ h => (mem_dyadic hp0).mp (hs h)
  have he := padded_fraction hc hU (root_scale hp0) (Real.sqrt_nonneg _) hd hpop hw
    (div_pos (Real.log_pos (by norm_num)) (by norm_num)) (dyadic_lower hp')
  rw [volume_identity hp0 hh,root_loss hp0] at he
  rw [Real.rpow_neg hp0]
  apply he.trans_eq
  rw [div_div_eq_mul_div]
  ring

end
end GrossCrossings.Directional.Arrival
