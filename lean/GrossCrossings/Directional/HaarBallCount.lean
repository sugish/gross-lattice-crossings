import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Pointwise asymptotic for the nonzero lattice-point count

Apply the lattice Riemann sum to the punctured closed unit ball. Its
boundary is contained in the unit sphere together with the origin.
-/

namespace GrossCrossings.Directional.HaarBallCount

open MeasureTheory Metric Set Filter Module
open scoped Topology Pointwise

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

def N (L : Submodule ℤ E) (m : ℕ) : ℕ :=
  Nat.card {x : L // x ≠ 0 ∧ ‖(x : E)‖ ≤ (m : ℝ)}

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def punctured (E : Type*) [NormedAddCommGroup E] : Set E :=
  closedBall 0 1 \ {(0 : E)}

private theorem null_boundary [Nontrivial E] : volume (frontier (punctured E)) = 0 := by
  have hsub : frontier (punctured E) ⊆ sphere (0 : E) 1 ∪ {0} := by
    rw [punctured, sdiff_eq]
    refine (frontier_inter_subset _ _).trans ?_
    rw [frontier_compl]
    apply Set.union_subset_union
    · exact inter_subset_left.trans frontier_closedBall_subset_sphere
    · exact inter_subset_right.trans (frontier_subset_closure.trans_eq isClosed_singleton.closure_eq)
  exact measure_mono_null hsub (measure_union_null (volume.addHaar_sphere _ _) (measure_singleton _))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem count_eq (L : Submodule ℤ E) {m : ℕ} (hm : 0 < m) :
    N L m = Nat.card (punctured E ∩ (m : ℝ)⁻¹ • (L : Set E) : Set E) := by
  have h : 0 < (m : ℝ) := by exact_mod_cast hm
  refine Nat.card_congr
    { toFun := fun x => ⟨(m : ℝ)⁻¹ • (x.val : E), ?_⟩
      invFun := fun y => ⟨⟨(m : ℝ) • y.val, ?_⟩, ?_⟩
      left_inv := fun x => by ext; exact smul_inv_smul₀ h.ne' _
      right_inv := fun y => by ext; exact inv_smul_smul₀ h.ne' _ }
  · have hx : (x.val : E) ≠ 0 := fun hx => x.property.1 (Subtype.ext hx)
    refine ⟨⟨?_, smul_ne_zero (inv_ne_zero h.ne') hx⟩, Set.smul_mem_smul_set x.val.property⟩
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr h), inv_mul_le_iff₀ h, mul_one]
    exact x.property.2
  · have hy := y.property.2
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero h.ne'), inv_inv] at hy
    exact hy
  · have hy : y.val ≠ 0 := y.property.1.2
    have hb := y.property.1.1
    rw [mem_closedBall, dist_zero_right] at hb
    constructor
    · intro heq
      exact smul_ne_zero h.ne' hy (congrArg Subtype.val heq)
    · change ‖(m : ℝ) • y.val‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h]
      exact mul_le_of_le_one_right h.le hb

theorem limit (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hu : ZLattice.covolume L = 1) (hn : 0 < finrank ℝ E) :
    Tendsto (fun m : ℕ => (N L m : ℝ) / (m : ℝ) ^ finrank ℝ E)
      atTop (𝓝 (volume.real (closedBall (0 : E) 1))) := by
  have : Nontrivial E := nontrivial_of_finrank_pos hn
  have ht := ZLattice.covolume.tendsto_card_div_pow' L (s := punctured E)
    (isBounded_closedBall.subset sdiff_subset)
    (measurableSet_closedBall.diff (measurableSet_singleton _)) null_boundary
  have hv : volume.real (punctured E) = volume.real (closedBall (0 : E) 1) := by
    rw [measureReal_def, punctured, measure_sdiff_null (measure_singleton _), measureReal_def]
  rw [hu, div_one, hv] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [count_eq L hm]

end

end GrossCrossings.Directional.HaarBallCount
