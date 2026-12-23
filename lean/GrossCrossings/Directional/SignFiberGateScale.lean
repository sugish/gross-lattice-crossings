import GrossCrossings.Directional.SignFiberGateDecay
import GrossCrossings.Directional.SignFiberGateNormalize

/-!
# The scale of the normalized gate estimate

At the canonical radius the separation condition holds for every large
ambient dimension. Interior sign counts supply both nonempty blocks and
a single vanishing relative error.
-/

namespace GrossCrossings.Directional.SignFiberGateScale

open Real Filter Topology SignFiberGateNormalize SignFiberGateDecay

noncomputable section

def radius (m : ℕ) : ℝ := √(1 / (π * M m))

def loss (m k : ℕ) : ℝ := rel m k (Δ m k) (η k) (η k)

theorem radius_pos (m : ℕ) : 0 < radius m := by
  have := M_pos m
  unfold radius
  positivity

theorem radius_sq (m : ℕ) : radius m ^ 2 = 1 / (π * M m) := by
  have := M_pos m
  exact Real.sq_sqrt (by positivity)

variable {m k : ℕ → ℕ} {δ : ℝ}

theorem tends (hδ : 0 < δ) (hm : Tendsto m atTop atTop)
    (hl : ∀ᶠ n in atTop, δ * (m n : ℝ) ≤ (k n : ℝ))
    (hu : ∀ᶠ n in atTop, (k n : ℝ) ≤ (1-δ) * (m n : ℝ)) :
    Tendsto (fun n => loss (m n) (k n)) atTop (𝓝 0) :=
  rel_tendsto (Δ := fun n => Δ (m n) (k n)) (small hδ hm hl)
    (vertical hδ hm hu) (horizontal hδ hm hl) (horizontal hδ hm hl)

theorem separation (hm : Tendsto m atTop atTop) :
    ∀ᶠ n in atTop, radius (m n)^2 * 4 < 1/2 := by
  have ht : Tendsto (fun n => m n - 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hm.eventually_ge_atTop (b+1)] with n hn
    omega
  have hM : Tendsto (fun n => M (m n)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp ht
  filter_upwards [(hM.const_mul_atTop pi_pos).eventually_gt_atTop 8] with n hn
  have hp := M_pos (m n)
  rw [radius_sq,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith

theorem conditions (hδ : 0 < δ) (hm : Tendsto m atTop atTop)
    (hl : ∀ᶠ n in atTop, δ * (m n : ℝ) ≤ (k n : ℝ))
    (hu : ∀ᶠ n in atTop, (k n : ℝ) ≤ (1-δ) * (m n : ℝ)) :
    ∀ᶠ n in atTop, 0 < k n ∧ k n < m n ∧ radius (m n)^2 * 4 < 1/2 ∧ η (k n) ≤ 1/4 := by
  filter_upwards [(grows hδ hm hl).eventually_gt_atTop 0, hm.eventually_gt_atTop 0,
    hu, separation hm, (horizontal hδ hm hl).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with n hk hn hu' hs he
  refine ⟨hk,?_,hs,he.le⟩
  have hm' : 0 < (m n : ℝ) := Nat.cast_pos.mpr hn
  exact_mod_cast (show (k n:ℝ) < (m n:ℝ) by nlinarith)

end
end GrossCrossings.Directional.SignFiberGateScale
