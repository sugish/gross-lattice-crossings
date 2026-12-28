import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Instances.Int

/-!
# A Borel fundamental domain for the right action of the integral group

Use a countable cover by open sets, each meeting every orbit at most once.
Keep a point if its chart is the first chart met by its orbit. The resulting
Borel set is a transversal pointwise, simultaneously for all measures.
-/

namespace GrossCrossings.Directional.HaarDomain
open MeasureTheory Set Topology
noncomputable section

section Transversal
variable {X H : Type*} [TopologicalSpace X] [LindelofSpace X]
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  [Group H] [MulAction H X] [ContinuousConstSMul H X]

/-- A countable family of local charts for a free action gives an exact Borel
transversal. Each earlier chart is removed along with its entire orbit. -/
theorem transversal (localChart : ∀ x : X, ∃ U ∈ 𝓝 x,
    ∀ g : H, ((g • ·) '' U ∩ U).Nonempty → g = 1) :
    ∃ D : Set X, MeasurableSet D ∧ ∀ x : X, ∃! g : H, g • x ∈ D := by
  classical
  choose V hv hdis using localChart
  have hcov : (univ : Set X) ⊆ ⋃ x, interior (V x) := fun x _ =>
    mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hv x)⟩
  obtain ⟨f,hf⟩ := isLindelof_univ.indexed_countable_subcover
    (fun x => interior (V x)) (fun _ => isOpen_interior) hcov
  let U (i : ℕ) := interior (V (f i))
  let A (i : ℕ) := ⋃ j < i, ⋃ g : H, (g • ·) ⁻¹' U j
  have hA (i : ℕ) : IsOpen (A i) := isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_iUnion fun g => isOpen_interior.preimage (continuous_const_smul g)
  have ha (x : X) (i : ℕ) : x ∈ A i ↔ ∃ j < i, ∃ g : H, g • x ∈ U j := by
    simp only [A,mem_iUnion,mem_preimage,exists_prop]
  refine ⟨⋃ i, U i \ A i, MeasurableSet.iUnion (fun i =>
    isOpen_interior.measurableSet.diff (hA i).measurableSet),?_⟩
  intro x
  have hex : ∃ i, ∃ g : H, g • x ∈ U i := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hf (mem_univ x))
    exact ⟨i,1,by rwa [one_smul]⟩
  let i := Nat.find hex
  obtain ⟨g,hg⟩ : ∃ g : H, g • x ∈ U i := Nat.find_spec hex
  refine ⟨g,mem_iUnion.mpr ⟨i,hg,?_⟩,?_⟩
  · intro hm
    obtain ⟨j,hj,k,hk⟩ := (ha _ _).mp hm
    rw [smul_smul] at hk
    exact Nat.find_min hex hj ⟨k*g,hk⟩
  intro k hk
  obtain ⟨j,hj,hj'⟩ := mem_iUnion.mp hk
  have hij : i ≤ j := Nat.find_min' hex ⟨k,hj⟩
  have hji : j ≤ i := by
    by_contra! h
    apply hj'
    exact (ha _ _).mpr ⟨i,h,g*k⁻¹,by rwa [mul_smul, inv_smul_smul]⟩
  have hji' := le_antisymm hji hij
  subst j
  apply mul_inv_eq_one.mp
  apply hdis (f i) (k*g⁻¹)
  exact ⟨k • x,⟨g • x,interior_subset hg,by simp only [mul_smul,inv_smul_smul]⟩,interior_subset hj⟩

end Transversal

/-- The opposite subgroup acts by multiplication on the right. -/
theorem discrete_domain {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [LindelofSpace X] [MeasurableSpace X] [BorelSpace X] (H : Subgroup X)
    (hd : IsDiscrete (H : Set X)) :
    ∃ D : Set X, MeasurableSet D ∧ ∀ μ : Measure X, IsFundamentalDomain H.op D μ := by
  have hc := H.isQuotientCoveringMap hd
  let : ContinuousConstSMul H.op X := hc.toContinuousConstSMul
  obtain ⟨D,hD,hx⟩ := transversal hc.disjoint
  exact ⟨D,hD,fun _ => IsFundamentalDomain.mk' hD.nullMeasurableSet hx⟩

abbrev G (n : ℕ) := Matrix.SpecialLinearGroup (Fin n) ℝ

def Γ (n : ℕ) : Subgroup (G n) :=
  (Matrix.SpecialLinearGroup.map (n := Fin n) (Int.castRingHom ℝ)).range

theorem discrete (n : ℕ) : IsDiscrete (Γ n : Set (G n)) := by
  have hi : IsClosedEmbedding (Int.castRingHom ℝ) := Int.isClosedEmbedding_coe_real
  exact (hi.specialLinearGroup_map (n := Fin n)).isEmbedding.isInducing.isDiscrete_range

theorem discrete_topology (n : ℕ) : DiscreteTopology (Γ n) :=
  SetLike.isDiscrete_iff_discreteTopology.mp (discrete n)

/-- One Borel domain works for every measure, in particular for Haar measure. -/
theorem exists_domain (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] :
    ∃ D : Set (G n), MeasurableSet D ∧ ∀ μ : Measure (G n),
      IsFundamentalDomain (Γ n).op D μ := by
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  let : SecondCountableTopology (G n) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology
  exact discrete_domain (Γ n) (discrete n)

end
end GrossCrossings.Directional.HaarDomain
