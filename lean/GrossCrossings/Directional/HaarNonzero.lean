import GrossCrossings.Directional.HaarUnfold

/-!
# Nonzero lattice points in a closed ball

For a real determinant-one matrix, the integral linear combinations of
its columns give all points of its lattice, without multiplicity.
Summing over a fixed countable set of integer vectors then establishes
measurability in the matrix even on a sphere of ties.
-/

noncomputable section

namespace GrossCrossings.Directional.HaarNonzero

open MeasureTheory Module WindowBasis HaarUnfold
open scoped ENNReal

variable {n : ℕ}

/-- The integral coordinate map of the actual column lattice. -/
def coordinates (g : G n) : (Fin n → ℤ) ≃ₗ[ℤ] lattice g :=
  ((basis g).restrictScalars ℤ).equivFun.symm

theorem coordinates_apply (g : G n) (v : Fin n → ℤ) :
    (coordinates g v : E n) = WithLp.toLp 2 (g.val.mulVec (fun i => (v i : ℝ))) := by
  rw [coordinates, Basis.equivFun_symm_apply, Submodule.coe_sum]
  ext i
  let P : E n →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin n => ℝ) i
  change P (∑ j, (↑(v j • (basis g).restrictScalars ℤ j) : E n)) =
    g.val.mulVec (fun j => (v j : ℝ)) i
  rw [map_sum, Matrix.mulVec_apply_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Submodule.coe_smul_of_tower, Basis.restrictScalars_apply, basis_eq, map_zsmul,
    zsmul_eq_mul, mul_comm]
  rfl

theorem finite_points (g : G n) (m : ℕ) :
    Finite {x : lattice g // x ≠ 0 ∧ ‖(x : E n)‖ ≤ (m : ℝ)} := by
  let S := Metric.closedBall (0 : E n) (m : ℝ) ∩ (lattice g : Set (E n))
  have hs : S.Finite := by
    change (_ ∩ ((lattice g).toAddSubgroup : Set (E n))).Finite
    have : DiscreteTopology (lattice g).toAddSubgroup :=
      (inferInstance : DiscreteTopology (lattice g))
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  let : Finite S := hs
  let f : {x : lattice g // x ≠ 0 ∧ ‖(x : E n)‖ ≤ (m : ℝ)} → S := fun x =>
    ⟨x.val.val, mem_closedBall_zero_iff.mpr x.property.2, x.val.property⟩
  exact Finite.of_injective f fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun y : S => y.val) h))

/-- Nonzero integer vectors in the preimage and actual nonzero short points
are in bijection, with inequality on the norm inclusive. -/
def pointEquiv (g : G n) (m : ℕ) :
    {v : {v : Fin n → ℤ // v ≠ 0} //
      WithLp.toLp 2 (g.val.mulVec (fun i => (v.val i : ℝ))) ∈ Metric.closedBall (0 : E n) (m : ℝ)}
    ≃ {x : lattice g // x ≠ 0 ∧ ‖(x : E n)‖ ≤ (m : ℝ)} := by
  refine Equiv.ofBijective (fun v => ⟨coordinates g v.val.val,
    (map_ne_zero_iff (coordinates g) (coordinates g).injective).mpr v.val.property, ?_⟩) ?_
  · rw [coordinates_apply]
    exact mem_closedBall_zero_iff.mp v.property
  constructor
  · intro u v h
    exact Subtype.ext (Subtype.ext ((coordinates g).injective (congrArg Subtype.val h)))
  · rintro ⟨x, hx, hm⟩
    obtain ⟨v, rfl⟩ := (coordinates g).surjective x
    have hv : v ≠ 0 := by
      intro hz
      exact hx (by rw [hz, map_zero])
    refine ⟨⟨⟨v, hv⟩, ?_⟩, rfl⟩
    rw [coordinates_apply] at hm
    exact mem_closedBall_zero_iff.mpr hm

theorem count_orbit (g : G n) (m : ℕ) :
    (Nat.card {x : lattice g // x ≠ 0 ∧ ‖(x : E n)‖ ≤ (m : ℝ)} : ℝ≥0∞) =
      ∑' v : {v : Fin n → ℤ // v ≠ 0}, (Metric.closedBall (0 : E n) (m : ℝ)).indicator 1
        (WithLp.toLp 2 (g.val.mulVec (fun i => (v.val i : ℝ)))) := by
  let S := {v : {v : Fin n → ℤ // v ≠ 0} |
    WithLp.toLp 2 (g.val.mulVec (fun i => (v.val i : ℝ))) ∈ Metric.closedBall (0 : E n) (m : ℝ)}
  have : Finite {x : lattice g // x ≠ 0 ∧ ‖(x : E n)‖ ≤ (m : ℝ)} := finite_points g m
  let : Finite S := Finite.of_equiv _ (pointEquiv g m).symm
  calc
    _ = (Nat.card S : ℝ≥0∞) :=
      congrArg (fun k : ℕ => (k : ℝ≥0∞)) (Nat.card_congr (pointEquiv g m).symm)
    _ = ∑' _ : S, (1 : ℝ≥0∞) := by
      rw [ENNReal.tsum_one, ENat.card_eq_coe_natCard, ENat.toENNReal_coe]
    _ = ∑' v : {v : Fin n → ℤ // v ≠ 0}, S.indicator 1 v :=
      tsum_subtype S (1 : {v : Fin n → ℤ // v ≠ 0} → ℝ≥0∞)
    _ = _ := by
      apply tsum_congr
      intro v
      simp [Set.indicator, S]

theorem continuous_action (v : Fin n → ℤ) :
    Continuous (fun g : G n => (WithLp.toLp 2 (g.val.mulVec (fun i => (v i : ℝ))) : E n)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
  apply continuous_pi
  intro i
  simp_rw [Matrix.mulVec_apply_eq_sum]
  fun_prop

variable [MeasurableSpace (G n)] [BorelSpace (G n)]

theorem measurable_count_ennreal (m : ℕ) :
    Measurable (fun g : G n =>
      (Nat.card {x : lattice g // x ≠ 0 ∧ ‖(x : E n)‖ ≤ (m : ℝ)} : ℝ≥0∞)) := by
  simp_rw [count_orbit]
  exact Measurable.tsum fun v =>
    (measurable_one.indicator measurableSet_closedBall).comp (continuous_action v.val).measurable

theorem measurable_count (m : ℕ) :
    Measurable (fun g : G n =>
      (Nat.card {x : lattice g // x ≠ 0 ∧ ‖(x : E n)‖ ≤ (m : ℝ)} : ℝ)) := by
  simpa only [ENNReal.toReal_natCast] using (measurable_count_ennreal (n := n) m).ennreal_toReal

end GrossCrossings.Directional.HaarNonzero
