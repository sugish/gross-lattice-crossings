import LawMeasure
import GrossCrossings.Directional.TailJumps
import Mathlib

/-!
# Atoms of a measure satisfying the strict tail formula

The formula for closed half-lines is assumed throughout. Increasing x
decreases the slope. Approaching x from above therefore gives the mass of
the open half-line, which excludes the atom at the original slope.
-/

namespace LowerLaw

open MeasureTheory Filter Set Topology GrossCrossings.Directional.Tail

private theorem slope_anti {x y : ℝ} (hx : 0 < x) (h : x < y) : slope y < slope x := by
  have he : 1 / (6*y) < 1 / (6*x) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith only [h])
  unfold GrossCrossings.Directional.Tail.slope
  linarith only [he]

variable (μ : ProbabilityMeasure ℝ)
    (h : ∀ x : ℝ, 20 < x → (μ : Measure ℝ).real (Iic (slope x)) = mass x)

include h

private theorem atom_of_step {x δ η : ℝ} (hx : 20 < x) (hη : 0 < η)
    (he : ∀ y, x < y → y ≤ x+η → mass x - mass y = δ) :
    (μ : Measure ℝ).real {slope x} = δ := by
  have hx0 : 0 < x := by linarith only [hx]
  obtain ⟨u, hu, hu', hux⟩ := exists_seq_strictAnti_tendsto x
  have lim : Tendsto (fun n => slope (u n)) atTop (𝓝 (slope x)) := by
    unfold GrossCrossings.Directional.Tail.slope
    exact tendsto_const_nhds.add (tendsto_const_nhds.div
      (tendsto_const_nhds.mul hux) (by positivity))
  have mono : Monotone (fun n => Iic (slope (u n))) := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact Iic_subset_Iic.mpr (slope_anti (hx0.trans (hu' j)) (hu hlt)).le
  have heq : (⋃ n, Iic (slope (u n))) = Iio (slope x) := by
    ext y
    simp only [mem_iUnion, mem_Iic, mem_Iio]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.trans_lt (slope_anti hx0 (hu' n))
    · intro hy
      obtain ⟨n, hn⟩ := (lim.eventually (Ioi_mem_nhds hy)).exists
      exact ⟨n, le_of_lt (show y < slope (u n) from hn)⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := (μ : Measure ℝ)) mono
  rw [heq] at hlim
  have hl : Tendsto (fun n => (μ : Measure ℝ).real (Iic (slope (u n)))) atTop
      (𝓝 ((μ : Measure ℝ).real (Iio (slope x)))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim
  have hn : ∀ᶠ n in atTop, (μ : Measure ℝ).real (Iic (slope (u n))) = mass x - δ := by
    filter_upwards [hux.eventually (Iio_mem_nhds (show x < x+η by linarith))] with n hn
    rw [h (u n) (hx.trans (hu' n))]
    linarith only [he (u n) (hu' n) (show u n < x+η from hn).le]
  have hoop : (μ : Measure ℝ).real (Iio (slope x)) = mass x - δ :=
    tendsto_nhds_unique_of_eventuallyEq hl tendsto_const_nhds hn
  rw [← Iic_sdiff_Iio_same, measureReal_sdiff Iio_subset_Iic_self measurableSet_Iio, h x hx, hoop]
  ring

theorem atom_at_point {i : Row} {q : ℕ} (hq : Good i q) (hx : 20 < point i q) :
    (μ : Measure ℝ).real {slope (point i q)} = dropAt i (point i q) :=
  atom_of_step μ h hx (by norm_num : (0:ℝ) < 1/75)
    (fun _ hy hz => jump_exact hq hx hy hz)

theorem atom_off_points {x : ℝ} (hx : 20 < x)
    (hoff : ¬∃ i q, Good i q ∧ point i q = x) :
    (μ : Measure ℝ).real {slope x} = 0 := by
  let z := ((⌊75*x⌋₊ : ℝ)+1)/75
  have hz : x < z := by dsimp [z]; linarith only [Nat.lt_floor_add_one (75*x)]
  refine atom_of_step μ h hx (sub_pos.mpr hz) ?_
  intro y hy hyz
  have hcut : 75*y ≤ (⌊75*x⌋₊ : ℝ)+1 := by dsimp [z] at hyz; linarith only [hyz]
  have hflat (i : Row) : count i y = count i x := by
    suffices he : startsBefore i y = startsBefore i x by rw [count, count, he]
    apply Set.Subset.antisymm
    · rintro q ⟨hq,hpt⟩
      have he : coeff i*q ≤ ⌊75*x⌋₊ := by
        unfold point at hpt
        have hn : coeff i*q < ⌊75*x⌋₊ + 1 := by
          exact_mod_cast (show ((coeff i*q:ℕ) : ℝ) < (⌊75*x⌋₊ : ℝ)+1 by linarith only [hpt,hcut])
        omega
      have hh : point i q ≤ x := by
        unfold point
        linarith only [(Nat.cast_le (α := ℝ)).mpr he,
          Nat.floor_le (show 0 ≤ 75*x by linarith only [hx])]
      exact ⟨hq, hh.lt_of_ne (fun e => hoff ⟨i,q,hq,e⟩)⟩
    · exact fun _ hq => ⟨hq.1,hq.2.trans hy⟩
  simp only [mass,N,N',hflat,sub_self]

theorem atom_pos_iff {x : ℝ} (hx : 20 < x) :
    0 < (μ : Measure ℝ).real {slope x} ↔ ∃ i q, Good i q ∧ point i q = x := by
  constructor
  · intro ha
    by_contra hnone
    exact ha.ne' (atom_off_points μ h hx hnone)
  · rintro ⟨i,q,hq,rfl⟩
    rw [atom_at_point μ h hq hx]
    exact drop_pos _ _

end LowerLaw

#print axioms LowerLaw.atom_at_point
#print axioms LowerLaw.atom_off_points
#print axioms LowerLaw.atom_pos_iff
