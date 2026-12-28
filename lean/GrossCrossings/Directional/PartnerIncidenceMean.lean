import GrossCrossings.Directional.PartnerIncidence
import GrossCrossings.Directional.PartnerThreshold

/-!
# The small-window obstruction for the actual partner counts

No analytic input enters these finite inequalities. The hypothesis
on the width is expressed in terms of the actual total multiplicity
and the actual source denominators. A single positively weighted source
and one coprime partner block already suffice for normalization.
-/

namespace GrossCrossings.Directional.PartnerIncidence

open Finset
noncomputable section

def mainMass (S : Finset ℕ) (m : ℕ → ℕ) (a b X : ℝ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ D ∈ S, ∑ j ∈ range D, w D j * mean S m a b X D

def errorMass (S : Finset ℕ) (m : ℕ → ℕ) (a b X : ℝ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ D ∈ S, ∑ j ∈ range D, w D j * |(K S m a b X D j : ℝ) - mean S m a b X D|

def relativeError (S : Finset ℕ) (m : ℕ → ℕ) (a b X : ℝ) (w : ℕ → ℕ → ℝ) : ℝ :=
  errorMass S m a b X w / mainMass S m a b X w

variable {a b X : ℝ}

theorem mean_nonneg (S : Finset ℕ) (m : ℕ → ℕ) (D : ℕ) (h : 0 ≤ (b-a)*X) :
    0 ≤ mean S m a b X D := by
  unfold mean
  exact mul_nonneg (div_nonneg h (Nat.cast_nonneg _)) (sum_nonneg (fun _ _ => by positivity))

theorem mean_le (S : Finset ℕ) (m : ℕ → ℕ) (D : ℕ) (h : 0 ≤ (b-a)*X) :
    mean S m a b X D ≤ (b-a)*X/D * ∑ E ∈ S, (m E : ℝ) := by
  apply mul_le_mul_of_nonneg_left _ (div_nonneg h (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ E ∈ S.filter (Nat.Coprime D), (m E : ℝ) := by
      apply sum_le_sum
      intro E _
      by_cases hE : E = 0
      · subst E
        simp
      · have hpos : (0:ℝ) < E := by exact_mod_cast Nat.pos_of_ne_zero hE
        rw [div_le_iff₀ hpos]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.totient_le E)) (Nat.cast_nonneg _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)

theorem mean_pos (S : Finset ℕ) (m : ℕ → ℕ) {D E : ℕ}
    (h : 0 < (b-a)*X) (hd : 0 < D) (he : E ∈ S) (he0 : 0 < E)
    (hc : D.Coprime E) (hm : 0 < m E) : 0 < mean S m a b X D := by
  unfold mean
  apply mul_pos (div_pos h (by positivity))
  apply sum_pos' (fun _ _ => by positivity)
  have htot := Nat.totient_pos.mpr he0
  exact ⟨E,mem_filter.mpr ⟨he,hc⟩,by positivity⟩

/-- Positivity needs support at a single grid point and one admissible
partner denominator. No occupied point in the sharp window is assumed. -/
theorem mainMass_pos (S : Finset ℕ) (m : ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (h : 0 < (b-a)*X) (hw : ∀ D ∈ S, ∀ j ∈ range D, 0 ≤ w D j)
    (hp : ∃ D ∈ S, ∃ j ∈ range D, 0 < w D j ∧
      ∃ E ∈ S, 0 < E ∧ D.Coprime E ∧ 0 < m E) :
    0 < mainMass S m a b X w := by
  have hn : ∀ D ∈ S, ∀ j ∈ range D, 0 ≤ w D j * mean S m a b X D :=
    fun D hD j hj => mul_nonneg (hw D hD j hj) (mean_nonneg S m D h.le)
  obtain ⟨D,hD,j,hj,hwj,E,hE,he,hc,hm⟩ := hp
  have hd := lt_of_le_of_lt (Nat.zero_le j) (mem_range.mp hj)
  exact sum_pos' (fun d h' => sum_nonneg (hn d h'))
    ⟨D,hD,sum_pos' (hn D hD) ⟨j,hj,mul_pos hwj (mean_pos S m h hd hE he hc hm)⟩⟩

theorem mean_half (S : Finset ℕ) (m : ℕ → ℕ) (D : ℕ) (h : 0 ≤ (b-a)*X)
    (hs : (b-a)*X * (∑ E ∈ S, (m E : ℝ)) ≤ (D:ℝ)/2) :
    mean S m a b X D ≤ 1/2 := by
  apply (mean_le S m D h).trans
  by_cases hd : D = 0
  · subst D
    simp
  have hpos : (0:ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hd
  rw [div_mul_eq_mul_div,div_le_iff₀ hpos]
  linarith only [hs]

/-- The weighted L¹ discrepancy of the sharp integer counts cannot
be smaller than the whole mean mass when every mean is at most half. -/
theorem mainMass_le_errorMass (S : Finset ℕ) (m : ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (hw : ∀ D ∈ S, ∀ j ∈ range D, 0 ≤ w D j)
    (hm : ∀ D ∈ S, mean S m a b X D ≤ 1/2) :
    mainMass S m a b X w ≤ errorMass S m a b X w := by
  apply sum_le_sum
  intro D hD
  exact PartnerThreshold.weighted (range D) (K S m a b X D) (fun _ => mean S m a b X D)
    (w D) (fun _ _ => hm D hD) (hw D hD)

/-- A sufficient finite width criterion for relative error at least one. -/
theorem relativeError_ge_one (S : Finset ℕ) (m : ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (h : 0 ≤ (b-a)*X) (hw : ∀ D ∈ S, ∀ j ∈ range D, 0 ≤ w D j)
    (hs : ∀ D ∈ S, (b-a)*X * (∑ E ∈ S, (m E : ℝ)) ≤ (D:ℝ)/2)
    (hp : 0 < mainMass S m a b X w) : 1 ≤ relativeError S m a b X w :=
  (one_le_div hp).mpr (mainMass_le_errorMass S m w hw (fun D hD => mean_half S m D h (hs D hD)))

end
end GrossCrossings.Directional.PartnerIncidence
