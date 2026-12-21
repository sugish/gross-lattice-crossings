import GrossCrossings.Directional.SignFiberSection
import GrossCrossings.Directional.SignFiberTruncate
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# From the vertical-section estimate to the critical factorial moment

The finite sum and iterated integral below are evaluated here. For an
actual sequence of moments, approximation by the integrated fiber term
is a paper input, as is the estimate on multiple vertical fibers.
-/

namespace GrossCrossings.Directional.SignFiberFormula

open Filter Topology Real Set SignFiberTilt SignFiberSection
noncomputable section

/-- Geometric contribution before evaluating the integral. -/
def geometry (r : ℕ) : ℝ :=
  6 / π ^ 3 * (∫ y in (-1 : ℝ)..1, ∫ z : ℝ in Ioi 0,
    z ^ 2 * min 1 (2 * √(1 - y ^ 2) / z) ^ r)

/-- A finite sum over free-sign sets, including the formal endpoints.
Endpoint truncation is estimated separately. -/
def integrated {ι : Type*} [DecidableEq ι] (I : Finset ι) (α : ι → ℝ)
    (r : ℕ) (x : ℝ) : ℝ :=
  ∑ J ∈ I.powerset, mass I α J * ((2 : ℝ) ^ (r - 1)) ^ J.card *
    (geometry r * x ^ 2 / 2 ^ (I.card - 1))

def score {ι : Type*} (I : Finset ι) (α : ι → ℝ) (r : ℕ) : ℝ :=
  (∏ i ∈ I, (1 + ((2 : ℝ) ^ (r - 1) - 1) * α i)) / 2 ^ (I.card - 1)

/-- Product identity with no limiting or probability assumptions. -/
theorem integrated_eq {ι : Type*} [DecidableEq ι] (I : Finset ι) (α : ι → ℝ)
    (r : ℕ) (x : ℝ) :
    integrated I α r x = geometry r * x ^ 2 * score I α r := by
  have h := SignFiberTruncate.mixed_product I α ((2 : ℝ) ^ (r - 1)) 1
  simp only [one_pow, mul_one, one_mul] at h
  unfold integrated score
  rw [← Finset.sum_mul, h]
  have he : ∀ a b : ℝ, 1 - a + b * a = 1 + (b - 1) * a := by intros; ring
  simp_rw [he]
  ring

theorem exact_factor {ι : Type*} [DecidableEq ι] (I : Finset ι) (α : ι → ℝ)
    {r : ℕ} (hr : 3 < r) (x : ℝ) :
    integrated I α r x = 6 * (r : ℝ) / (π ^ 2 * ((r : ℝ) - 3)) * x ^ 2 *
      score I α r := by
  rw [integrated_eq, geometry, normalized_integral hr]

theorem geometry_limit :
    Tendsto geometry atTop (𝓝 (6 / π ^ 2)) := by
  have h := (tendsto_natCast_div_add_atTop (-3 : ℝ)).const_mul (6 / π ^ 2)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 3] with r hr
  rw [geometry, normalized_integral hr, ← sub_eq_add_neg, div_mul_div_comm]

variable {r : ℕ → ℕ} {E T : ℕ → ℝ}

/-- The analytic input required for the unit-window criterion.
It is enough to have an absolute error tending to zero. -/
def Approx (r : ℕ → ℕ) (E T : ℕ → ℝ) : Prop :=
  Tendsto (fun n => E n - geometry (r n) * T n) atTop (𝓝 1)

theorem of_integrated {m : ℕ → ℕ} {a : (i : ℕ) → Fin (m i) → ℝ}
    (h : Tendsto (fun n => E n - integrated Finset.univ (a n) (r n) 1) atTop (𝓝 1)) :
    Approx r E (fun n => score Finset.univ (a n) (r n)) := by
  simpa only [Approx, integrated_eq, one_pow, mul_one] using h

theorem finite_iff (hr : Tendsto r atTop atTop) (ha : Approx r E T) (t : ℝ) :
    Tendsto E atTop (𝓝 (1 + 6 / π ^ 2 * t)) ↔ Tendsto T atTop (𝓝 t) := by
  have hg : Tendsto (fun n => geometry (r n)) atTop (𝓝 (6 / π ^ 2)) :=
    geometry_limit.comp hr
  have hp : 0 < 6 / π ^ 2 := by positivity
  unfold Approx at ha
  constructor
  · intro h
    have he := (h.sub ha).div hg hp.ne'
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hp.ne'] at he
    refine he.congr' ?_
    filter_upwards [hg.eventually_const_lt hp] with n hn
    rw [Pi.div_apply, sub_sub_cancel, mul_div_cancel_left₀ _ hn.ne']
  · intro h
    exact (ha.add (hg.mul h)).congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)

theorem infinite_iff (hr : Tendsto r atTop atTop) (ha : Approx r E T) :
    Tendsto E atTop atTop ↔ Tendsto T atTop atTop := by
  have hg : Tendsto (fun n => geometry (r n)) atTop (𝓝 (6 / π ^ 2)) :=
    geometry_limit.comp hr
  have hp : 0 < 6 / π ^ 2 := by positivity
  unfold Approx at ha
  constructor
  · intro h
    have he := (hg.inv₀ hp.ne').pos_mul_atTop (inv_pos.mpr hp) (ha.neg.add_atTop h)
    refine he.congr' ?_
    filter_upwards [hg.eventually_const_lt hp] with n hn
    rw [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, neg_add_cancel, add_zero,
      inv_mul_cancel_left₀ hn.ne']
  · intro h
    exact (ha.add_atTop (hg.pos_mul_atTop hp h)).congr'
      (Eventually.of_forall fun _ => sub_add_cancel _ _)

end
end GrossCrossings.Directional.SignFiberFormula
