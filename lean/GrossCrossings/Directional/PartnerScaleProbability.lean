import GrossCrossings.Directional.PartnerScaleLimit
import GrossCrossings.Directional.PartnerPresence

/-!
# Weighted partner presence on varying finite grids

The probability space has one cell for each pair (D,j), with j < D.
The count is integral. Above the transition only the auxiliary smooth
statistic is required to vanish on empty cells.
-/

open Filter Finset
open scoped Topology

namespace GrossCrossings.Directional.PartnerScale
noncomputable section

def occupied (s : Finset ℕ) (n : ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℝ) :=
  ∑ D ∈ s, PartnerPresence.occupied (range D) (n D) (w D)

def missing (s : Finset ℕ) (n : ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℝ) :=
  ∑ D ∈ s, PartnerPresence.missing (range D) (n D) (w D)

def total (s : Finset ℕ) (w : ℕ → ℕ → ℝ) := ∑ D ∈ s, ∑ j ∈ range D, w D j

def probability (s : Finset ℕ) (n : ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℝ) :=
  occupied s n w / total s w

def discrepancy (s : Finset ℕ) (w y : ℕ → ℕ → ℝ) (m : ℕ → ℝ) :=
  ∑ D ∈ s, ∑ j ∈ range D, w D j * |y D j - m D|

section Finite

variable (s : Finset ℕ) (n : ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℝ)

theorem split_weight : occupied s n w + missing s n w = total s w := by
  unfold occupied missing total
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => PartnerPresence.partition _ _ _

theorem occupied_nonneg (hw : ∀ D ∈ s, ∀ j ∈ range D, 0 ≤ w D j) :
    0 ≤ occupied s n w := by
  refine sum_nonneg fun D hD => sum_nonneg fun j hj => mul_nonneg (hw D hD j hj) ?_
  split <;> simp

theorem missing_nonneg (hw : ∀ D ∈ s, ∀ j ∈ range D, 0 ≤ w D j) :
    0 ≤ missing s n w := by
  refine sum_nonneg fun D hD => sum_nonneg fun j hj => mul_nonneg (hw D hD j hj) ?_
  split <;> simp

theorem missing_le (y : ℕ → ℕ → ℝ) (m : ℕ → ℝ) (a : ℝ)
    (hw : ∀ D ∈ s, ∀ j ∈ range D, 0 ≤ w D j) (hm : ∀ D ∈ s, a ≤ m D)
    (hy : ∀ D ∈ s, ∀ j ∈ range D, n D j = 0 → y D j = 0) :
    a * missing s n w ≤ discrepancy s w y m := by
  rw [missing, mul_sum]
  exact sum_le_sum fun D hD => PartnerPresence.missing_smooth (range D)
    (n D) (w D) (y D) (fun _ => m D) a (hw D hD) (fun _ _ => hm D hD) (hy D hD)

end Finite

variable {η c d : ℝ} {F : ℝ → ℝ}
    (s : ℝ → Finset ℕ) (n : ℝ → ℕ → ℕ → ℕ) (w : ℝ → ℕ → ℕ → ℝ)

/-- Below one seventh use the unnormalized occupied weight estimate
obtained by Cauchy on each individual grid. -/
theorem probability_zero (hη : η < 1 / 7) (hF : Subpower F) (hc : 0 < c)
    (hb : ∀ᶠ R in atTop, (∀ D ∈ s R, ∀ j ∈ range D, 0 ≤ w R D j) ∧
      occupied (s R) (n R) (w R) ≤
        F R * (R * h R * T R * Real.sqrt (X η R * T R)) ∧
      c * weightScale R ≤ Real.log R ^ 2 * total (s R) (w R)) :
    Tendsto (fun R => probability (s R) (n R) (w R)) atTop (𝓝 0) := by
  refine ratio_zero (fun R => occupied (s R) (n R) (w R))
    (fun R => total (s R) (w R)) weightScale
    (fun R => Real.sqrt (delta η R * T R)) 2 hc (sparse_decay hη hF 2) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hb] with R hR H
  refine ⟨weightScale_pos hR, occupied_nonneg _ _ _ H.1, ?_, H.2.2⟩
  rw [mul_assoc, ← sparse_factor η hR]
  exact H.2.1

/-- Above one seventh a single interior test suffices. The lower bound
on the smooth mean must hold on every row. The two logarithmic losses
arise separately from this lower bound and from total source mass. -/
theorem probability_one (hη : 1 / 7 < η) (hF : Subpower F) (hc : 0 < c) (hd : 0 < d)
    (a : ℝ → ℝ) (m : ℝ → ℕ → ℝ) (y : ℝ → ℕ → ℕ → ℝ)
    (hb : ∀ᶠ R in atTop, 1 ≤ Q η R →
      (∀ D ∈ s R, ∀ j ∈ range D, 0 ≤ w R D j) ∧
      (∀ D ∈ s R, a R ≤ m R D) ∧
      (∀ D ∈ s R, ∀ j ∈ range D, n R D j = 0 → y R D j = 0) ∧
      discrepancy (s R) (w R) (y R) (m R) ≤ F R * mainScale η R * loss η R ∧
      c * (delta η R * T R) ≤ Real.log R ^ 2 * a R ∧
      d * weightScale R ≤ Real.log R ^ 2 * total (s R) (w R)) :
    Tendsto (fun R => probability (s R) (n R) (w R)) atTop (𝓝 1) := by
  have hpos : ∀ᶠ R in atTop, 0 < a R ∧ 0 < total (s R) (w R) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), (Q_large hη).eventually_ge_atTop 1, hb]
      with R hR hq H
    obtain ⟨_, _, _, _, ha, ht⟩ := H hq
    have hz := pow_pos (Real.log_pos hR) 2
    have hr := zero_lt_one.trans hR
    have hs : 0 < delta η R * T R := by rw [deltaT_eq η hr]; positivity
    exact ⟨mass_pos hc hs hz ha, mass_pos hd (weightScale_pos hr) hz ht⟩
  have hzero : Tendsto (fun R => a R * missing (s R) (n R) (w R) /
      (a R * total (s R) (w R))) atTop (𝓝 0) := by
    refine relative_zero hη hF (mul_pos hc hd)
      (fun R => a R * missing (s R) (n R) (w R)) (fun R => a R * total (s R) (w R)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hb, hpos] with R hR H hp
    intro hq
    obtain ⟨hw, hm, hy, he, ha, ht⟩ := H hq
    refine ⟨mul_nonneg hp.1.le (missing_nonneg _ _ _ hw),
      (missing_le _ _ _ _ _ _ hw hm hy).trans he, ?_⟩
    rw [mainScale_factor η hR, mul_mul_mul_comm c d]
    refine (mul_le_mul ha ht (mul_pos hd (weightScale_pos hR)).le
      (mul_nonneg (sq_nonneg _) hp.1.le)).trans_eq ?_
    ring
  have h := hzero.const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hpos] with R hp
  rw [probability, mul_div_mul_left _ _ hp.1.ne', sub_eq_iff_eq_add,
    ← add_div, split_weight, div_self hp.2.ne']

end
end GrossCrossings.Directional.PartnerScale
