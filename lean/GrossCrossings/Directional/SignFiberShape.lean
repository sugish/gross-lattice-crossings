import GrossCrossings.Directional.SignFiberClipped
import GrossCrossings.Directional.SignFiberMixture

/-!
# Normalizing the truncated moment with the actual section integral

At any fixed finite cutoff, only the estimates on the two moments
are analytic inputs. The sections and the error after normalization
are treated here, including when the free-sign score diverges.
-/

namespace GrossCrossings.Directional.SignFiberShape

open Real Filter Topology SignFiberClipped
noncomputable section

theorem F_mem {a : ℝ} (ha : 0 ≤ a) : F a ∈ Set.Icc (0 : ℝ) 1 := by
  have hc (b : ℝ) : Continuous (fun y => min b (width y) ^ 3 / 3) := by
    unfold width
    fun_prop
  have hpos (y : ℝ) : 0 ≤ min a (width y) :=
    le_min ha (by unfold width; positivity)
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  constructor
  · exact mul_nonneg (by positivity : 0 ≤ 1 / π) (intervalIntegral.integral_nonneg hab
      (fun y _ => div_nonneg (pow_nonneg (hpos y) _) (by norm_num)))
  · refine le_trans ?_ (F_of_two_le (le_max_left (2:ℝ) a)).le
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 1 / π)
    apply intervalIntegral.integral_mono_on hab
      ((hc a).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)
    intro y _
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (hpos y) (min_le_min_right _ (le_max_right _ _)) 3) (by norm_num)

def A : ℝ := 6 / π ^ 2

theorem A_pos : 0 < A := by unfold A; positivity

variable {a : ℝ} {r : ℕ → ℕ} {T B D ε : ℕ → ℝ}

/-- Both numerator and denominator are unnormalized moment estimates. -/
structure Estimates (a : ℝ) (r : ℕ → ℕ) (T B D ε : ℕ → ℝ) : Prop where
  grows : Tendsto r atTop atTop
  small : Tendsto ε atTop (𝓝 0)
  nonneg : ∀ᶠ n in atTop, 0 ≤ T n
  restricted : ∀ᶠ n in atTop, |B n - A * T n * K (r n) a| ≤ ε n
  total : ∀ᶠ n in atTop, |D n - (1 + A * T n * (r n / ((r n : ℝ) - 3)))| ≤ ε n

theorem bounds (ha : 0 ≤ a) (h : Estimates a r T B D ε) :
    ∀ᶠ n in atTop, SignFiberMixture.Bounds A (F a) (r n) (T n)
        (K (r n) a) (B n) (D n) (ε n) := by
  filter_upwards [h.grows.eventually (eventually_gt_atTop 3), h.nonneg,
    h.restricted, h.total, h.small.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))]
    with n hn ht hb hd he
  obtain ⟨h₁,h₂⟩ := clipped_bounds hn ha
  exact ⟨by exact_mod_cast hn, ht, sub_nonneg.mp h₁, by linarith, hb, hd, he.le⟩

theorem finite_cdf (ha : 0 ≤ a) (h : Estimates a r T B D ε)
    {τ : ℝ} (ht : Tendsto T atTop (𝓝 τ)) :
    Tendsto (fun n => B n / D n) atTop (𝓝 (A * τ / (1 + A * τ) * F a)) :=
  SignFiberMixture.finite_limit A_pos (F_mem ha) (bounds ha h)
    (tendsto_natCast_atTop_atTop.comp h.grows) h.small ht

theorem infinite_cdf (ha : 0 ≤ a) (h : Estimates a r T B D ε)
    (ht : Tendsto T atTop atTop) :
    Tendsto (fun n => B n / D n) atTop (𝓝 (F a)) :=
  SignFiberMixture.infinite_limit A_pos (F_mem ha) (bounds ha h)
    (tendsto_natCast_atTop_atTop.comp h.grows) h.small ht

end
end GrossCrossings.Directional.SignFiberShape
