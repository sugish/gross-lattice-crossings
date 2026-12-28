import GrossCrossings.Directional.WindowBasis
import GrossCrossings.Directional.WindowCircuit
import GrossCrossings.Directional.WindowDet
import GrossCrossings.Directional.WindowThree

/-!
# Rigidity up to the hexagonal threshold

The only mean identity in the three-dimensional formula is the
classical primitive-pair mean. Rigidity itself is pointwise in every
positive dimension, regardless of ties.
-/

namespace GrossCrossings.Directional.WindowRigidity

open Module MeasureTheory WindowBasis

noncomputable section

variable {n : ℕ} [NeZero n] {L : Submodule ℤ (E n)} [DiscreteTopology L] [IsZLattice ℝ L]

/-- In the open window every short vector lies on a line of the frame.
No assumption that the frame extends to an integral basis is required. -/
theorem lines {b : ℝ} (hvol : ZLattice.covolume L = 1) (hb : b ^ n < 2 / Real.sqrt 3)
    (v : Fin n → E n) (hv : ∀ i, v i ∈ L) (hli : LinearIndependent ℝ v)
    (hvsmall : ∀ i, ‖v i‖ ≤ b) (x : E n) (hx : x ∈ L) (hxsmall : ‖x‖ ≤ b) :
    ∃ i, ∃ c : ℝ, c • v i = x := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let B := basisOfLinearIndependentOfCardEqFinrank hli finrank_euclideanSpace.symm
  have hB : ⇑B = v := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  have hne : e.toBasis.det v ≠ 0 := hB ▸ (e.toBasis.isUnit_det B).ne_zero
  refine rigid_of_replacements hvol v hv hli x hx e ?_
  intro i j hneij hi hj
  have hlo := WindowDet.det_lower (e.toBasis.toMatrix v) (e.toBasis.repr x)
    i j hneij (unit_le e hvol v hv hne) hi hj
  have h₁ (l : Fin n) : (∑ k, (e.toBasis.toMatrix v k l) ^ 2) ≤ b ^ 2 := by
    simp_rw [Basis.toMatrix_apply]
    rw [coords_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hvsmall l) _
  have h₂ : (∑ k, (e.toBasis.repr x k) ^ 2) ≤ b ^ 2 := by
    rw [coords_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hxsmall _
  have h := hlo.trans (WindowCircuit.weighted_det_le _ _ i j hneij h₁ h₂)
  rw [Fintype.card_fin, ← pow_mul, Nat.mul_comm, pow_mul] at h
  have hh := pow_lt_pow_left₀ hb (pow_nonneg ((norm_nonneg x).trans hxsmall) n) (by decide : 2 ≠ 0)
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hh
  norm_num at hh
  exact (not_lt.mpr h) hh

open ThreeIncidence ThreeZetaIntensity

/-- The upper endpoint is admissible here, even though its pointwise
analogue fails for the orthogonal sum of a hexagonal plane and a line. -/
theorem correction {Ω : Type*} [MeasurableSpace Ω] (Λ : Ω → Lattice)
    [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]
    {μ : Measure Ω} [IsFiniteMeasure μ] [μ.IsComplete]
    (hu : ∀ᵐ ω ∂μ, ZLattice.covolume (Λ ω) = 1)
    (hm : ThreeNull.FrameMean μ (ThreeFrameRealization.primitive ∘ Λ) primitiveIntensity)
    {b : ℝ} (hb : 0 < b) (hmax : b ^ 3 ≤ 2 / Real.sqrt 3) :
    μ.real {ω | jointEvent (Λ ω) b b} = b ^ 6 / (2 * zetaThree) -
      2 * μ.real {ω | triple (Λ ω) b b} := by
  apply WindowThree.correction_closed Λ hb hm
  filter_upwards [hu] with ω hω
  intro t ht htb
  exact lines hω ((pow_lt_pow_left₀ htb ht.le (by decide : 3 ≠ 0)).trans_le hmax)

end

end GrossCrossings.Directional.WindowRigidity
