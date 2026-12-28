import GrossCrossings.Directional.FullDFTBox
import GrossCrossings.Directional.FullDFTSmooth

/-!
# Sampling a fixed smooth test on one parity class

Real weights are retained until the final passage to the complex
coefficient. We control all orders through N on one growing box.
-/

noncomputable section

namespace GrossCrossings.Directional.FullDFT

open Finset
open scoped ContDiff

abbrev Plane := ℝ × ℝ
abbrev Parity := ZMod 2 × ZMod 2

def residue (v : Vec) : Parity := ((v.1 : ZMod 2), (v.2 : ZMod 2))

def point (U : ℝ) (v : Vec) : Plane := (v.1/U, v.2/U)

def sample (φ : Plane → ℝ) (ε : Parity) (U : ℝ) (v : Vec) : ℝ :=
  if residue v = ε then φ (point U v) else 0

def weight (φ : Plane → ℝ) (ε : Parity) (U : ℝ) (v : Vec) : ℂ :=
  sample φ ε U v

variable {φ : Plane → ℝ} {K U : ℝ} {N : ℕ} {t : Vec}

theorem point_norm (hU : 0 < U) (v : Vec) :
    ‖point U v‖ = height v / U := by
  rw [point,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,
    abs_of_pos hU,height]
  rcases le_total |(v.1:ℝ)| |(v.2:ℝ)| with hx|hy
  · rw [max_eq_right hx,max_eq_right (div_le_div_of_nonneg_right hx hU.le)]
  · rw [max_eq_left hy,max_eq_left (div_le_div_of_nonneg_right hy hU.le)]

private theorem step_residue (ht : t = (2,0) ∨ t = (0,2)) (v : Vec) :
    residue (v+t) = residue v ∧ height t = 2 := by
  rcases ht with rfl|rfl <;> norm_num [residue,height,max_def] <;> decide

theorem sampled_diff (φ : Plane → ℝ) (ε : Parity) (U : ℝ)
    (ht : t = (2,0) ∨ t = (0,2)) (n : ℕ) (v : Vec) :
    ((fwdDiff t)^[n] (weight φ ε U)) v =
      if residue v = ε then
        (((fwdDiff (point U t))^[n] φ) (point U v) : ℂ) else 0 := by
  induction n generalizing v with
  | zero => by_cases h : residue v = ε <;> simp [weight,sample,h]
  | succ n ih =>
    have hs : point U (v+t) = point U v + point U t := by
      ext <;> simp [point,add_div]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change ((fwdDiff t)^[n] (weight φ ε U)) (v+t) -
        ((fwdDiff t)^[n] (weight φ ε U)) v = _
    rw [ih,ih,(step_residue ht v).1,hs]
    split
    · simp [fwdDiff]
    · exact sub_zero _

theorem test_radius (hc : HasCompactSupport φ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : Plane, K < ‖x‖ → φ x = 0 := by
  have hk : IsCompact (tsupport φ) := hc
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun x hx => ?_⟩
  by_contra hn
  exact hx.not_ge ((hC x (subset_tsupport φ hn)).trans (le_max_right _ _))

private theorem vanish_iter (hf : ∀ x : Plane, K < ‖x‖ → φ x = 0)
    (z : Plane) (n : ℕ) (x : Plane) (hx : K + n*‖z‖ < ‖x‖) :
    ((fwdDiff z)^[n] φ) x = 0 := by
  induction n generalizing x with
  | zero => exact hf x (by simpa using hx)
  | succ n ih =>
    have h : ‖x‖ ≤ ‖x+z‖ + ‖z‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (x+z) z
    push_cast at hx
    rw [Function.iterate_succ_apply']
    change ((fwdDiff z)^[n] φ) (x+z) - ((fwdDiff z)^[n] φ) x = 0
    rw [ih (x+z) (by linarith),ih x (by linarith [norm_nonneg z]),sub_zero]

theorem sampled_support (hf : ∀ x : Plane, K < ‖x‖ → φ x = 0)
    (hU : 1 ≤ U) (ε : Parity) (ht : t = (2,0) ∨ t = (0,2)) (k : ℕ) (hk : k ≤ N)
    (v : Vec) (hv : v ∉ box ((K + 2*N)*U)) :
    ((fwdDiff t)^[k] (weight φ ε U)) v = 0 := by
  have hU' : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have h : (K + 2*N)*U < height v := not_le.mp (mt (mem_box _ _).mpr hv)
  have hx : K + k * ‖point U t‖ < ‖point U v‖ := by
    rw [point_norm hU', point_norm hU',(step_residue ht v).2,lt_div_iff₀ hU']
    have hk' : (k:ℝ) ≤ N := by exact_mod_cast hk
    rw [add_mul,mul_assoc, div_mul_cancel₀ _ hU'.ne']
    linarith only [h,hk',mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg N)]
  rw [sampled_diff φ ε U ht,vanish_iter hf _ _ _ hx]
  simp

/-- A uniform pointwise bound valid for both axes and every parity. -/
theorem sampled_norm (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 0 < U → ∀ (ε : Parity) (t : Vec),
      t = (2,0) ∨ t = (0,2) → ∀ v,
      ‖((fwdDiff t)^[N] (weight φ ε U)) v‖ ≤ C * (2/U)^N := by
  obtain ⟨C,hC,h⟩ := smooth_differences N hc hs
  refine ⟨C,hC,fun U hU ε t ht v => ?_⟩
  rw [sampled_diff φ ε U ht]
  split
  · rw [Complex.norm_real]
    convert h (point U t) (point U v) using 1
    rw [point_norm hU,(step_residue ht v).2]
  · rw [norm_zero]
    positivity

end GrossCrossings.Directional.FullDFT
