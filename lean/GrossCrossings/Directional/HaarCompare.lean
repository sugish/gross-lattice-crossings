import GrossCrossings.Directional.HaarCone
import Mathlib.MeasureTheory.Measure.Real

/-! # One-sided comparison of determinant bands and sectors

The unit-determinant normalization expands every column below determinant
one and contracts it above determinant one. No regularity assumption on
the distribution of the determinant is needed for these comparisons.
-/

namespace GrossCrossings.Directional.HaarCompare

open MeasureTheory Set HaarCone
open scoped ENNReal

noncomputable section

def columns (n : ℕ) (E : Type*) [NormedAddCommGroup E] (b : ℝ) :
    Set (Fin n → E) := {f | ∀ i, ‖f i‖ ≤ b}

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem columns_compact [FiniteDimensional ℝ E] (b : ℝ) : IsCompact (columns n E b) := by
  simpa only [columns, Metric.mem_closedBall, dist_zero_right] using
    (isCompact_pi_infinite (fun _ : Fin n => isCompact_closedBall (0 : E) b))

theorem expand {d b : ℝ} {f : Fin n → E} (hd : 0 < d) (h1 : d ≤ 1)
    (hf : d ^ (-(n : ℝ)⁻¹) • f ∈ columns n E b) : f ∈ columns n E b := by
  have hpow := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd h1
    (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg n : (0 : ℝ) ≤ n)))
  intro i
  have hi := hf i
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hd _)] at hi
  exact (le_mul_of_one_le_left (norm_nonneg _) hpow).trans hi

theorem shrink {d b : ℝ} {f : Fin n → E} (hd : 1 ≤ d) (hf : f ∈ columns n E b) :
    d ^ (-(n : ℝ)⁻¹) • f ∈ columns n E b := by
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos hd
    (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg n : (0 : ℝ) ≤ n)))
  intro i
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hd) _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) hpow).trans (hf i)

variable (e : OrthonormalBasis (Fin n) ℝ E)

def band (b l r : ℝ) : Set (Fin n → E) :=
  {f | (∀ i, ‖f i‖ ≤ b) ∧ l < D e f ∧ D e f ≤ r}

theorem lower_subset (b : ℝ) {y : ℝ} (hy : 0 < y) :
    sector e y 1 (columns n E b) ⊆ band e b y 1 := by
  rintro f ⟨hl, hr, hs⟩
  exact ⟨expand (hy.trans hl) hr hs, hl, hr⟩

theorem upper_subset (b : ℝ) {y : ℝ} :
    band e b 1 y ⊆ sector e 1 y (columns n E b) := by
  rintro f ⟨hs, hl, hr⟩
  exact ⟨hl, hr, shrink hl.le hs⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem columns_measurable (b : ℝ) : MeasurableSet (columns n E b) :=
  (columns_compact b).measurableSet

theorem band_measurable (b l r : ℝ) : MeasurableSet (band e b l r) :=
  (columns_measurable b).inter
    ((measurableSet_lt measurable_const (continuous_D e).measurable).inter
      (measurableSet_le (continuous_D e).measurable measurable_const))

theorem band_lt_top (b l r : ℝ) : volume (band e b l r) < ∞ :=
  lt_of_le_of_lt (measure_mono (fun _ h => h.1 : band e b l r ⊆ columns n E b))
    (columns_compact b).measure_lt_top

theorem sector_real (hn : 0 < n) (b : ℝ) {l r : ℝ} (hl : 0 ≤ l) (hr : l ≤ r) :
    volume.real (sector e l r (columns n E b)) =
      ((r^n - l^n) / n) * (surface e).real (columns n E b) := by
  have hpos : 0 ≤ (r^n - l^n) / (n : ℝ) :=
    div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hl hr n)) (Nat.cast_nonneg n)
  rw [Measure.real, volume_sector e hn hl hr (columns_measurable b), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hpos, Measure.real]

theorem volume_lower (hn : 0 < n) (b : ℝ) {y : ℝ} (hy : 0 < y) (h1 : y ≤ 1) :
    ((1-y^n) / n) * (surface e).real (columns n E b) ≤ volume.real (band e b y 1) := by
  have h := measureReal_mono (lower_subset e b hy) (band_lt_top e b y 1).ne
  rwa [sector_real e hn b hy.le h1, one_pow] at h

theorem volume_upper (hn : 0 < n) (b : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    volume.real (band e b 1 y) ≤ ((y^n-1) / n) * (surface e).real (columns n E b) := by
  have hfin : volume (sector e 1 y (columns n E b)) < ∞ := by
    rw [volume_sector e hn zero_le_one hy (columns_measurable b)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (surface_columns_lt_top e b)
  have h := measureReal_mono (upper_subset e b) hfin.ne
  rwa [sector_real e hn b zero_le_one hy, one_pow] at h

end

end GrossCrossings.Directional.HaarCompare
