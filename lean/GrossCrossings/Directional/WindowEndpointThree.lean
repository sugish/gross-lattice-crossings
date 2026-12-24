import GrossCrossings.Directional.WindowEndpoint
import GrossCrossings.Directional.WindowExceptional

/-!
# No endpoint configurations in almost every sampled unimodular 3-lattice

We use the covolume-one hypothesis to supply every required determinant
bound. A replacement is tested only for linear independence.
-/

namespace GrossCrossings.Directional.WindowEndpointThree

open Module MeasureTheory ThreeIncidence ThreeNull ThreeFrameRealization
open scoped ENNReal

noncomputable section

private def columns (v : Fin 3 → E) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => v j i

private theorem volume_one {L : Lattice} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ZLattice.covolume L = 1) (v : Fin 3 → E) (hv : ∀ j, v j ∈ L)
    (hi : LinearIndependent ℝ v) : 1 ≤ |(columns v).det| := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let B := basisOfLinearIndependentOfCardEqFinrank hi finrank_euclideanSpace.symm
  have hB : ⇑B = v := coe_basisOfLinearIndependentOfCardEqFinrank hi _
  have hne : e.toBasis.det v ≠ 0 := hB ▸ (e.toBasis.isUnit_det B).ne_zero
  obtain ⟨n,hn⟩ := ThreePlaneUnique.det_multiple e v hv
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp [hne] at hn
  change 1 ≤ |e.toBasis.det v|
  rw [hn,hL,one_mul]
  exact_mod_cast Int.one_le_abs hn0

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {intensity : ℝ≥0∞}

/-- Simultaneously exclude both squared-radius thresholds for every short
independent triple and every short extra vector with enough replacements. -/
theorem null (Λ : Ω → Lattice) [∀ ω, DiscreteTopology (Λ ω)]
    [∀ ω, IsZLattice ℝ (Λ ω)] (hL : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hm : FrameMean μ (primitive ∘ Λ) intensity) :
    μ {ω | ∃ (b : ℝ) (v : Fin 3 → E) (x : E) (S : Finset (Fin 3)),
      (∀ j, v j ∈ Λ ω) ∧ x ∈ Λ ω ∧ (∀ j, ‖v j‖ ≤ b) ∧ ‖x‖ ≤ b ∧
      LinearIndependent ℝ v ∧ (∀ j ∈ S, LinearIndependent ℝ (Function.update v j x)) ∧
      ((S.card = 2 ∧ b ^ 6 = 4/3) ∨ (S.card = 3 ∧ b ^ 6 = 27/16))} = 0 := by
  refine measure_mono_null ?_ (WindowExceptional.equal_or_right_null Λ hm)
  rintro ω ⟨b,v,x,S,hv,hx,hB,hx',hi,hr,he⟩
  have hrep (j : Fin 3) (hj : j ∈ S) :
      1 ≤ |((columns v).updateCol j (⇑x)).det| := by
    have hu : ∀ i, Function.update v j x i ∈ Λ ω := by
      intro i
      by_cases hij : i = j
      · simpa [hij] using hx
      · simpa [hij] using hv i
    have hh : (columns v).updateCol j (⇑x) = columns (Function.update v j x) := by
      ext i k
      by_cases hkj : k = j <;> simp [columns, Matrix.updateCol, hkj]
    rw [hh]
    exact volume_one (hL ω) _ hu (hr j hj)
  have hcols (j : Fin 3) : (∑ k, (columns v k j) ^ 2) ≤ b ^ 2 := by
    simpa only [EuclideanSpace.real_norm_sq_eq,columns,Matrix.of_apply] using
      pow_le_pow_left₀ (norm_nonneg _) (hB j) 2
  have hx2 : (∑ k, x k ^ 2) ≤ b ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) hx' 2
  have hl := WindowEndpoint.both_endpoints (columns v) (⇑x) S hcols hx2
    (volume_one (hL ω) v hv hi) hrep (by simpa only [Fintype.card_fin, ← pow_mul] using he)
  have hs (j : Fin 3) : ‖v j‖ ^ 2 = b ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact hl.1 j
  refine ⟨v 0,hv 0,v 1,hv 1,Or.inl ⟨?_,?_⟩⟩
  · have hu := hi.comp (Fin.castSucc : Fin 2 → Fin 3) (Fin.castSucc_injective 2)
    have hh : v ∘ (Fin.castSucc : Fin 2 → Fin 3) = ![v 0,v 1] := by
      funext i
      fin_cases i <;> rfl
    rwa [hh] at hu
  · exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hs 0).trans (hs 1).symm)

end
end GrossCrossings.Directional.WindowEndpointThree
