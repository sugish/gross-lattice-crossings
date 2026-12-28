import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact one-seventh threshold for the short-partner scales

All powers are real. The box parameter is fixed at β = 6/7. The
normalization here takes unit scale constants. The estimates used in
applications may have arbitrary fixed constants and subpower losses.
-/

open Filter
open scoped Topology

namespace GrossCrossings.Directional.PartnerScale
noncomputable section

def h (R : ℝ) := R ^ (-(6 / 7) : ℝ)
def T (R : ℝ) := (R * h R) ^ 2 * (R * Real.sqrt (h R))
def B (R : ℝ) := R ^ 2 * h R
def X (η R : ℝ) := R ^ (1 + η)
def delta (η R : ℝ) := X η R / R ^ 2
def Q (η R : ℝ) := X η R * delta η R * T R / B R
def loss (η R : ℝ) :=
  (delta η R * T R) ^ (-(1 / 2) : ℝ) + Q η R ^ (-(1 / 4) : ℝ)

variable {R η : ℝ}

theorem T_eq (hR : 0 < R) : T R = R ^ (6 / 7 : ℝ) := by
  have h₁ (a : ℝ) : R * R ^ a = R ^ (1 + a) := by
    rw [Real.rpow_add hR, Real.rpow_one]
  rw [T, h, Real.sqrt_eq_rpow, ← Real.rpow_mul hR.le, h₁, h₁,
    ← Real.rpow_mul_natCast hR.le, ← Real.rpow_add hR]
  congr 1
  norm_num

theorem B_eq (hR : 0 < R) : B R = R ^ (8 / 7 : ℝ) := by
  rw [B, h, ← Real.rpow_natCast, ← Real.rpow_add hR]
  congr 1
  norm_num

theorem deltaT_eq (η : ℝ) (hR : 0 < R) :
    delta η R * T R = R ^ (η - 1 / 7) := by
  rw [delta, X, T_eq hR, ← Real.rpow_natCast, ← Real.rpow_sub hR,
    ← Real.rpow_add hR]
  congr 1
  push_cast
  ring

theorem Q_eq (η : ℝ) (hR : 0 < R) : Q η R = R ^ (2 * (η - 1 / 7)) := by
  rw [Q, mul_assoc, deltaT_eq η hR, B_eq hR, X,
    ← Real.rpow_add hR, ← Real.rpow_sub hR]
  congr 1
  ring

theorem Q_square (η : ℝ) (hR : 0 < R) : Q η R = (delta η R * T R) ^ 2 := by
  rw [Q_eq η hR, deltaT_eq η hR, ← Real.rpow_mul_natCast hR.le]
  congr 1
  push_cast
  ring

theorem loss_eq (η : ℝ) (hR : 0 < R) :
    loss η R = 2 * R ^ (-((η - 1 / 7) / 2)) := by
  rw [loss, deltaT_eq η hR, Q_eq η hR, ← Real.rpow_mul hR.le,
    ← Real.rpow_mul hR.le,
    show (η - 1 / 7) * -(1 / 2) = -((η - 1 / 7) / 2) by ring,
    show 2 * (η - 1 / 7) * -(1 / 4) = -((η - 1 / 7) / 2) by ring, two_mul]

theorem critical (hR : 0 < R) :
    delta (1 / 7) R * T R = 1 ∧ Q (1 / 7) R = 1 ∧ loss (1 / 7) R = 2 := by
  simp [deltaT_eq _ hR, Q_eq _ hR, loss_eq _ hR]

theorem Q_large (hη : 1 / 7 < η) : Tendsto (Q η) atTop atTop := by
  refine (tendsto_rpow_atTop (show 0 < 2 * (η - 1 / 7) by linarith)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (Q_eq η hR).symm

theorem deltaT_large (hη : 1 / 7 < η) :
    Tendsto (fun R => delta η R * T R) atTop atTop := by
  refine (tendsto_rpow_atTop (sub_pos.mpr hη)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (deltaT_eq η hR).symm

theorem deltaT_small (hη : η < 1 / 7) :
    Tendsto (fun R => delta η R * T R) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop (sub_pos.mpr hη)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [deltaT_eq η hR, neg_sub]

/-- An envelope small compared to every positive real power. -/
def Subpower (F : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun R => F R / R ^ ε) atTop (𝓝 0)

variable {F G : ℝ → ℝ}

theorem Subpower.const (c : ℝ) : Subpower (fun _ => c) := by
  intro ε hε
  simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
    (tendsto_rpow_atTop hε).inv_tendsto_atTop.const_mul c

theorem Subpower.mul (hF : Subpower F) (hG : Subpower G) :
    Subpower (fun R => F R * G R) := by
  intro ε hε
  have h := (hF _ (half_pos hε)).mul (hG _ (half_pos hε))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [div_mul_div_comm, ← Real.rpow_add hR, add_halves]

theorem Subpower.log_pow (k : ℕ) : Subpower (fun R => Real.log R ^ k) := by
  intro ε hε
  simpa only [Real.rpow_natCast] using!
    (isLittleO_log_rpow_rpow_atTop (k : ℝ) hε).tendsto_div_nhds_zero

theorem Subpower.decay (hF : Subpower F) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R => F R * R ^ (-a)) atTop (𝓝 0) := by
  refine (hF a ha).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [Real.rpow_neg hR.le, div_eq_mul_inv]

/-- Decay of the dense-side loss with a subpower factor and any fixed
logarithmic loss, including the fourth power from the lower bound. -/
theorem dense_decay (hη : 1 / 7 < η) (hF : Subpower F) (k : ℕ) :
    Tendsto (fun R => F R * Real.log R ^ k * loss η R) atTop (𝓝 0) := by
  have h := ((hF.mul (Subpower.log_pow k)).mul (Subpower.const 2)).decay
    (half_pos (sub_pos.mpr hη))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [loss_eq η hR, mul_assoc _ (2 : ℝ)]

/-- Sparse-side scale from the grid Cauchy bound. -/
theorem sparse_decay (hη : η < 1 / 7) (hF : Subpower F) (k : ℕ) :
    Tendsto (fun R => F R * Real.log R ^ k * Real.sqrt (delta η R * T R))
      atTop (𝓝 0) := by
  refine ((hF.mul (Subpower.log_pow k)).decay (half_pos (sub_pos.mpr hη))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [deltaT_eq η hR, Real.sqrt_eq_rpow, ← Real.rpow_mul hR.le]
  congr 2
  ring

end
end GrossCrossings.Directional.PartnerScale
