import GrossCrossings.Directional.PartnerGridScaleLong
import GrossCrossings.Directional.PartnerSieveMass

/-!
# Every source has a partner for η > 1

For the actual primitive box, a positive lower bound for its unit
mass and a uniform relative error smaller than one give an integer
hit on every source grid. The weighted occupancy is eventually
exactly one whenever the total weight is eventually positive.
-/

namespace GrossCrossings.Directional.PartnerGridScale

open PartnerScale PartnerIncidence PartnerSieve Filter Finset
open scoped Topology

variable {η a b : ℝ}

/-- The pointwise bound survives summation against arbitrary nonnegative
weights, without a lower bound for the normalizing mean. -/
theorem long_weighted {s : ℝ → Finset ℕ} (hs : Box s)
    (he : 1 < η) (hab : a < b) :
    ∀ᶠ R in atTop, ∀ (m : ℕ → ℕ) (w : ℕ → ℕ → ℝ),
      (∀ D ∈ s R, ∀ j ∈ range D, 0 ≤ w D j) →
      discrepancy (s R) w (fun D j => K (s R) m a b (X η R) D j)
          (mean (s R) m a b (X η R)) ≤
        R^(-((η-1)/2)) *
          ∑ D ∈ s R, ∑ j ∈ range D, w D j * mean (s R) m a b (X η R) D := by
  filter_upwards [long_grid hs he hab] with R h
  intro m w hw
  rw [discrepancy, mul_sum]
  apply sum_le_sum
  intro D hD
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  exact (mul_le_mul_of_nonneg_left (h D hD m j) (hw D hD j hj)).trans_eq (by ring)

variable (Ω : Rect)

/-- Once the window is long, even a nonunit source numerator has a
partner with a unit target numerator and coprime target determinant. -/
theorem long_hit (he : 1 < η) (hab : a < b) :
    ∀ᶠ R in atTop, ∀ D ∈ Ω.support R, ∀ j : ℕ,
      0 < K (Ω.support R) (Ω.mult R) a b (X η R) D j := by
  filter_upwards [long_grid Ω.box he hab, Ω.unit_mass, Ω.box.rows,
    eventually_gt_atTop (1:ℝ)] with R hgrid hm hrows hr
  have hR : 0 < R := zero_lt_one.trans hr
  have hsmall : R^(-((η-1)/2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith only [he])
  have hT : 0 < T R := by rw [T_eq hR]; positivity
  have hc := Ω.massConst_pos
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hx : 0 < X η R := by unfold X; positivity
  have ha := sub_pos.mpr hab
  intro D hD j
  have hd := (hrows D hD).1
  have hunit : 0 < unitMass (Ω.support R) (Ω.mult R) D :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (hm D hD)) (sq_nonneg _)
  have hmean : 0 < mean (Ω.support R) (Ω.mult R) a b (X η R) D := by
    change 0 < (b-a)*X η R/D * unitMass (Ω.support R) (Ω.mult R) D
    positivity
  have hk := (hgrid D hD (Ω.mult R) j).trans_lt
    (mul_lt_of_lt_one_left hmean hsmall)
  have hi := (abs_lt.mp hk).1
  exact Nat.cast_pos (α := ℝ) |>.mp (by linarith only [hi])

theorem probability_eq_one (he : 1 < η) (hab : a < b) (w : ℝ → ℕ → ℕ → ℝ)
    (hm : ∀ᶠ R in atTop, 0 < total (Ω.support R) (w R)) :
    ∀ᶠ R in atTop, probability (Ω.support R)
      (K (Ω.support R) (Ω.mult R) a b (X η R)) (w R) = 1 := by
  filter_upwards [long_hit Ω he hab,hm] with R hh ht
  have heq : occupied (Ω.support R) (K (Ω.support R) (Ω.mult R) a b (X η R)) (w R) =
      total (Ω.support R) (w R) := by
    unfold occupied total
    refine sum_congr rfl fun D hD => ?_
    unfold PartnerPresence.occupied
    exact sum_congr rfl fun j _ => by rw [if_pos (hh D hD j),mul_one]
  rw [probability,heq,div_self ht.ne']

theorem probability_one (he : 1 < η) (hab : a < b) (w : ℝ → ℕ → ℕ → ℝ)
    (hm : ∀ᶠ R in atTop, 0 < total (Ω.support R) (w R)) :
    Tendsto (fun R => probability (Ω.support R)
      (K (Ω.support R) (Ω.mult R) a b (X η R)) (w R)) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [probability_eq_one Ω he hab w hm] with R h
  exact h.symm

end GrossCrossings.Directional.PartnerGridScale
