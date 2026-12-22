import GrossCrossings.Directional.SignFiberArcCount
import GrossCrossings.Directional.SignFiberMobius
import GrossCrossings.Directional.SignFiberPrimitive

/-!
# Vertical arcs for an actual primitive residue pair

An unconditioned primitive pair satisfies every arc estimate, with any
choice at the endpoints. Removing the rows on which twice the vertical
coordinate vanishes costs at most the probability of those rows. The
central versions use the probability measures required by the profile
integral. The conditional result here concerns a single input order.
-/

namespace GrossCrossings.Directional.SignFiberVertical

open Finset MeasureTheory SignFiberJordan SignFiberArcCount SignFiberMobius
open scoped ENNReal

noncomputable section

variable {N : ℕ} {a b h : ℝ}

/-- The sample remaining after excluding a free sign. -/
def retained (N : ℕ) :=
  (primitivePairs N).filter fun x => ¬ N ∣ 2 * x.2

def freq (S : Finset (ℕ × ℕ)) (P : ℕ → Prop) [DecidablePred P] : ℝ :=
  ((S.filter fun x => P x.2).card : ℝ) / S.card

def uniform (S : Finset (ℕ × ℕ)) : Measure (ℕ × ℕ) :=
  (S.card : ℝ≥0∞)⁻¹ • Measure.count.restrict (↑S : Set (ℕ × ℕ))

theorem uniform_probability (S : Finset (ℕ × ℕ)) (hS : 0 < S.card) :
    IsProbabilityMeasure (uniform S) := by
  constructor
  rw [uniform, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Measure.count_apply_finset, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)

theorem uniform_real (S : Finset (ℕ × ℕ)) (P : ℕ → Prop) [DecidablePred P] :
    (uniform S).real {x | P x.2} = freq S P := by
  have he : {x : ℕ × ℕ | P x.2} ∩ (↑S : Set (ℕ × ℕ)) =
      ↑(S.filter fun x => P x.2) := by
    ext x
    simp [and_comm]
  rw [Measure.real_def, uniform, Measure.smul_apply,
    Measure.restrict_apply (Set.to_countable _).measurableSet, he,
    Measure.count_apply_finset, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, freq, div_eq_inv_mul]

theorem primitive_probability (hN : 0 < N) :
    IsProbabilityMeasure (uniform (primitivePairs N)) :=
  uniform_probability _ (SignFiberJordan.card_pos hN)

theorem retained_pos (hN : 3 ≤ N) : 0 < (retained N).card := by
  refine Finset.card_pos.mpr ⟨(1,1), ?_⟩
  have h₁ : 1 < N := by omega
  have h₂ : ¬ N ∣ 2 := fun h => (Nat.le_of_dvd (by decide) h).not_gt hN
  simp [retained, primitivePairs, h₁, h₂]

theorem retained_probability (hN : 3 ≤ N) :
    IsProbabilityMeasure (uniform (retained N)) :=
  uniform_probability _ (retained_pos hN)

/-- Unconditional discrepancy for any interval of length at most one,
with its endpoints included or excluded independently. -/
theorem primitive_arc (hN : 0 < N) (P : ℕ → Prop) [DecidablePred P]
    (hab : a ≤ b) (hlen : b - a ≤ 1)
    (hin : ∀ i : ℕ, i < N → ∀ z : ℤ, a < i / (N : ℝ) + z →
      i / (N : ℝ) + z < b → P i)
    (hout : ∀ i : ℕ, i < N → P i → ∃ z : ℤ,
      a ≤ i / (N : ℝ) + z ∧ i / (N : ℝ) + z ≤ b) :
    |freq (primitivePairs N) P - (b - a)| ≤ 4 / Real.sqrt N :=
  vertical_probability hN P (subgrid_count hN P hab hlen hin hout)

/-- A direct input to the section integral on the unconditioned grid. -/
theorem primitive_arcBound (hN : 0 < N) (t : ℝ) (hh : h ≤ 1 / 2) :
    SignFiberArc.ArcBound (uniform (primitivePairs N))
      (fun x => shifted N t x.2) h (4 / Real.sqrt N) := by
  intro a ha
  rw [uniform_real _ (fun i => |shifted N t i| ≤ a)]
  exact vertical_probability hN (fun i => |shifted N t i| ≤ a) (v := 2 * a)
    (centered_subgrid_count hN t ha.1 (ha.2.trans hh))

/-- Both useful bounds for the mass of the excluded rows. -/
theorem free_bounds (hN : 3 ≤ N) :
    freq (primitivePairs N) (fun i => N ∣ 2 * i) ≤ 1 / 3 ∧
    freq (primitivePairs N) (fun i => N ∣ 2 * i) ≤ 2 / (N : ℝ) := by
  have hp : 0 < N := by omega
  let n := N / Nat.gcd N 2
  have hn : N ≤ 2 * n := by
    have h := Nat.le_of_dvd (by decide : 0 < 2) (Nat.gcd_dvd_right N 2)
    calc
      _ = Nat.gcd N 2 * n := (Nat.mul_div_cancel' (Nat.gcd_dvd_left N 2)).symm
      _ ≤ _ := Nat.mul_le_mul_right n h
  have hn' : 2 ≤ n := by omega
  have hm := SignFiberMaximum.psi_lower
    ((Nat.minFac_prime (show n ≠ 1 by omega)).mem_primeFactors
      (Nat.minFac_dvd n) (by omega))
  have hc : (N : ℝ) ≤ 2 * n := by exact_mod_cast hn
  have hc' : (2 : ℝ) ≤ n := by exact_mod_cast hn'
  have hψ : 0 < SignFiberMaximum.psi n := by linarith
  rw [freq, SignFiberPrimitive.card_eq_freeCount hp, SignFiberLocal.local_ratio hp]
  constructor
  · exact one_div_le_one_div_of_le (by norm_num) (show 3 ≤ SignFiberMaximum.psi n by linarith)
  · rw [div_le_div_iff₀ hψ (by positivity)]
    change 1 * (N : ℝ) ≤ 2 * SignFiberMaximum.psi n
    linarith

private theorem deletion {A B U V : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hU : 0 ≤ U) (hUA : U ≤ A) (hV : 0 ≤ V) (hVB : V ≤ B) :
    |V / B - (U + V) / (A + B)| ≤ A / (A + B) := by
  have e : V / B - (U + V) / (A + B) = (A * (V / B) - U) / (A + B) := by
    field_simp
    ring
  have hs := mul_le_of_le_one_right hA ((div_le_one hB).mpr hVB)
  have ht := mul_nonneg hA (div_nonneg hV hB.le)
  rw [e, abs_div, abs_of_pos (add_pos_of_nonneg_of_pos hA hB)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)

/-- Conditioning on a nonfree sign changes the probability of any event
by no more than the removed mass. -/
theorem conditioned_change (hN : 3 ≤ N) (P : ℕ → Prop) [DecidablePred P] :
    |freq (retained N) P - freq (primitivePairs N) P| ≤
      freq (primitivePairs N) (fun i => N ∣ 2 * i) := by
  let F := (primitivePairs N).filter fun x => N ∣ 2 * x.2
  let T (x : ℕ × ℕ) := P x.2
  let B (x : ℕ × ℕ) := N ∣ 2 * x.2
  have hcount : ((primitivePairs N).card : ℝ) = (F.card : ℝ) + (retained N).card := by
    exact_mod_cast (card_filter_add_card_filter_not (s := primitivePairs N) B).symm
  have hhits : (((primitivePairs N).filter T).card : ℝ) =
      ((F.filter T).card : ℝ) + ((retained N).filter T).card := by
    have h := (card_filter_add_card_filter_not (s := (primitivePairs N).filter T) B).symm
    rw [filter_comm T B, filter_comm T (fun x => ¬B x)] at h
    exact_mod_cast h
  change |(((retained N).filter T).card : ℝ) / (retained N).card -
    (((primitivePairs N).filter T).card : ℝ) / (primitivePairs N).card| ≤
      (F.card : ℝ) / (primitivePairs N).card
  rw [hcount, hhits]
  exact deletion (by positivity) (Nat.cast_pos.mpr (retained_pos hN)) (by positivity)
    (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)
    (Nat.cast_le.mpr (card_filter_le _ _))

/-- Apply the conditioning estimate after any unconditioned test. -/
theorem conditioned_bound (hN : 3 ≤ N) (P : ℕ → Prop) [DecidablePred P] {v : ℝ}
    (h : |freq (primitivePairs N) P - v| ≤ 4 / Real.sqrt N) :
    |freq (retained N) P - v| ≤ 6 / Real.sqrt N := by
  have h₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hs : Real.sqrt N ≤ (N : ℝ) :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
  have h₂ := (conditioned_change hN P).trans (free_bounds hN).2
  have h₃ := h₂.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hs)
  refine (abs_sub_le _ (freq (primitivePairs N) P) _).trans ((add_le_add h₃ h).trans_eq ?_)
  rw [← add_div]
  norm_num

/-- Arbitrary arcs after conditioning on 2b ≠ 0, for a single input. -/
theorem retained_arc (hN : 3 ≤ N) (P : ℕ → Prop) [DecidablePred P]
    (hab : a ≤ b) (hlen : b - a ≤ 1)
    (hin : ∀ i : ℕ, i < N → ∀ z : ℤ, a < i / (N : ℝ) + z →
      i / (N : ℝ) + z < b → P i)
    (hout : ∀ i : ℕ, i < N → P i → ∃ z : ℤ,
      a ≤ i / (N : ℝ) + z ∧ i / (N : ℝ) + z ≤ b) :
    |freq (retained N) P - (b - a)| ≤ 6 / Real.sqrt N :=
  conditioned_bound hN P (primitive_arc (by omega) P hab hlen hin hout)

/-- The centered conditional test in the form needed by the profile integral. -/
theorem retained_arcBound (hN : 3 ≤ N) (t : ℝ) (hh : h ≤ 1 / 2) :
    SignFiberArc.ArcBound (uniform (retained N))
      (fun x => shifted N t x.2) h (6 / Real.sqrt N) := by
  intro a ha
  rw [uniform_real _ (fun i => |shifted N t i| ≤ a)]
  apply conditioned_bound hN (fun i => |shifted N t i| ≤ a)
  exact vertical_probability (by omega : 0 < N) (fun i => |shifted N t i| ≤ a) (v := 2 * a)
    (centered_subgrid_count (by omega : 0 < N) t ha.1 (ha.2.trans hh))

open SignFiberArc

/-- Unconditional vertical comparison, uniformly in the translation and the
moment order. No discrepancy hypothesis is needed for the primitive grid. -/
theorem primitive_profile (hN : 0 < N) (t : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 2)
    {z : ℝ} (hz : 0 < z) {r : ℕ} (hr : 0 < r) :
    |(∫ x, profile z r (shifted N t x.2 / h) ∂uniform (primitivePairs N)) -
      h * ∫ y in (-1 : ℝ)..1, profile z r y| ≤ 4 / Real.sqrt N := by
  let hμ := primitive_probability hN
  exact vertical_compare (measurable_of_countable _) hh hz hr (primitive_arcBound hN t hh')

/-- Conditional vertical comparison for a single input of order at least 3. -/
theorem retained_profile (hN : 3 ≤ N) (t : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 2)
    {z : ℝ} (hz : 0 < z) {r : ℕ} (hr : 0 < r) :
    |(∫ x, profile z r (shifted N t x.2 / h) ∂uniform (retained N)) -
      h * ∫ y in (-1 : ℝ)..1, profile z r y| ≤ 6 / Real.sqrt N := by
  let hμ := retained_probability hN
  exact vertical_compare (measurable_of_countable _) hh hz hr (retained_arcBound hN t hh')

end
end GrossCrossings.Directional.SignFiberVertical
