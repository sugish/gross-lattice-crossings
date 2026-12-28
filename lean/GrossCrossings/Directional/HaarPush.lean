import GrossCrossings.Directional.WindowBetaShape
import GrossCrossings.Directional.WindowDensityDirichlet

/-! # Passing from the joint density to the density of the sum
The radial formula uses the recursively scaled flat measure.  The extra
factor on the left cancels exactly against the beta normalizers.
-/
namespace GrossCrossings.Directional.HaarPush
open MeasureTheory ProbabilityTheory WindowDensity WindowBetaShape Set
open scoped ENNReal

noncomputable section
variable {n : ℕ}

def orthant (n : ℕ) := Measure.pi (fun _ : Fin n => volume.restrict (Ioi (0:ℝ)))

def weights (t : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ i : Fin n, ENNReal.ofReal ((1 / beta (first n i) (second i)) * component i (t i))

def rate (n : ℕ) := Real.Gamma (1 + (n : ℝ) / 2) ^ n / gammaDen n

theorem positive (hn : 0 < n) :
    0 < rate n ∧ 0 < WindowBetaShape.correction n := by
  have ha : 0 < Real.Gamma (shape n) := Real.Gamma_pos_of_pos (by
    have h : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    unfold shape
    exact add_pos_of_nonneg_of_pos (by positivity) one_pos)
  constructor
  · have hb : 0 < ∏ j ∈ Finset.range n, Real.Gamma (((j : ℝ) + 1) / 2) :=
      Finset.prod_pos fun _ _ => Real.Gamma_pos_of_pos (by positivity)
    have hc : 0 < Real.Gamma (1 + (n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    exact div_pos (pow_pos hc _) (mul_pos ha hb)
  · rw [WindowBetaShape.correction_eq hn]
    exact div_pos ha (Finset.prod_pos fun _ _ => Real.Gamma_pos_of_pos (by unfold second; positivity))

theorem scaled (hn : 0 < n) {t : ℝ} (ht : 0 < t) {w : Fin n → ℝ} (hw : simplex w) :
    ENNReal.ofReal (t^(n-1)) * weights (fun i => t * w i) =
      ENNReal.ofReal (WindowBetaShape.correction n) *
        (ENNReal.ofReal (rate n) * ENNReal.ofReal
          (t^(n-1) * ∏ i, component i (t * w i))) := by
  have h₁ (i : Fin n) : 0 < 1 / beta (first n i) (second i) := by
    have hi : 0 < n - i.val := Nat.sub_pos_of_lt i.isLt
    refine div_pos one_pos (beta_pos ?_ ?_)
    · unfold first; positivity
    · unfold second; positivity
  have h₂ (i : Fin n) : 0 ≤ component i (t * w i) := by
    have hi := mul_nonneg ht.le (hw.1 i)
    rw [component_eq i hi]
    have := (tilt_bounds hi).1
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hi _))
      (Real.rpow_nonneg (zero_le_one.trans this) _)
  have hwgt (i : Fin n) (_ : i ∈ Finset.univ) :
      0 ≤ 1 / beta (first n i) (second i) * component i (t * w i) :=
    mul_nonneg (h₁ i).le (h₂ i)
  have hprod : (∏ i : Fin n, 1 / beta (first n i) (second i)) =
      rate n * WindowBetaShape.correction n := by
    rw [Fin.prod_univ_eq_prod_range (fun j => 1 / beta (first n j) (second j))]
    exact (WindowBetaShape.normalizer hn).symm
  obtain ⟨hr,hc⟩ := positive hn
  rw [weights, ← ENNReal.ofReal_prod_of_nonneg hwgt, Finset.prod_mul_distrib, hprod,
    ← ENNReal.ofReal_mul (pow_nonneg ht.le _), ← ENNReal.ofReal_mul hr.le,
    ← ENNReal.ofReal_mul hc.le]
  congr 1
  ring

theorem radial_weight (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (hi : Integrable (fun w : Fin n → ℝ => t^(n-1) * ∏ i, component i (t * w i)) (flat n))
    (hp : ∀ᵐ w ∂flat n, 0 ≤ t^(n-1) * ∏ i, component i (t * w i)) :
    ENNReal.ofReal (t^(n-1)) * (∫⁻ w, weights (fun i => t * w i) ∂flat n) =
      ENNReal.ofReal (WindowBetaShape.correction n) * ENNReal.ofReal (sliceDensity (flat n) t) := by
  obtain ⟨hr,hc⟩ := positive hn
  unfold sliceDensity
  unfold rate at hr
  rw [ENNReal.ofReal_mul hr.le, ofReal_integral_eq_lintegral_ofReal hi hp,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr_ae ((flat_simplex n).mono fun w hw => scaled hn ht hw)

end
end GrossCrossings.Directional.HaarPush
