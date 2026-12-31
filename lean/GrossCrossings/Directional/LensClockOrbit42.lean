import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.Algebra.ConstMulAction

/-! # An invariant clock from a finite group action -/

namespace GrossCrossings.Directional.LensClockOrbit42

variable {X : Type} [TopologicalSpace X]

/-- Taking the product over the group preserves the value one on a
whole orbit and the value zero whenever the original clock vanishes. -/
theorem invariant (G : Type) [Group G] [Fintype G] [MulAction G X] [ContinuousConstSMul G X]
    (u : X → unitInterval) (hu : Continuous u) :
    ∃ v : X → unitInterval, Continuous v ∧
      (∀ (g : G) x, v (g • x) = v x) ∧
      (∀ x, (∀ g : G, u (g • x) = 1) → v x = 1) ∧
      ∀ x, u x = 0 → v x = 0 := by
  refine ⟨fun x => ∏ g : G, u (g • x), ?_, ?_, ?_, ?_⟩
  · exact continuous_finsetProd _ fun g _ => hu.comp (continuous_const_smul g)
  · intro g x
    simp only [← mul_smul]
    exact Equiv.prod_comp (Equiv.mulRight g) (fun h => u (h • x))
  · intro x hx
    exact Finset.prod_eq_one fun g _ => hx g
  · intro x hx
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (by rw [one_smul, hx])

#print axioms invariant

end GrossCrossings.Directional.LensClockOrbit42
