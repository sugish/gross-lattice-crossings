import GrossCrossings.Directional.ExcessCount

/-!
# Agreement with the half-open shear convention

In the signed variables of the pair test, the parallel coordinate of the
second vector is the inner product divided by the length of the first.
The half-open strip agrees with the closed strip on primitive pairs off
the same shear-null set used in the incidence calculation.
-/

namespace GrossCrossings.Directional.ExcessCount

open ThreeIncidence ThreeFrameRealization PlaneExcess MeasureTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section

def halfOpen (b : ℝ) : Set (V × V) :=
  {p | ‖p.1‖ ≤ b ∧ ‖p.2‖ < ‖p.1‖ ∧
    ⟪p.1,p.2⟫ / ‖p.1‖ ∈ Set.Ico (-‖p.1‖/2) (‖p.1‖/2)}

theorem halfOpen_eq {L : Lattice} (hr : NoShear L) (b : ℝ) :
    primitive L ∩ halfOpen b = primitive L ∩ test b := by
  ext ⟨u,v⟩
  apply and_congr_right
  intro hp
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (hp.2.2.1.ne_zero 0)
  have hs : 2 * |⟪u,v⟫| ≠ ‖u‖^2 := hr _ hp
  simp only [halfOpen,test,Set.mem_ofPred_eq,Set.mem_Ico,le_div_iff₀ hu,div_lt_iff₀ hu]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h
    rcases le_total 0 ⟪u,v⟫ with h' | h'
    · rw [abs_of_nonneg h']
      linarith
    · rw [abs_of_nonpos h']
      linarith
  · intro h
    have h' := lt_of_le_of_ne h hs
    constructor <;> linarith only [h',le_abs_self ⟪u,v⟫,neg_le_abs ⟪u,v⟫]

theorem halfOpen_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Λ : Ω → Lattice) [∀ ω, DiscreteTopology (Λ ω)] {c : ℝ≥0∞}
    (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) c) (b : ℝ) :
    ∀ᵐ ω ∂μ, (primitive (Λ ω) ∩ halfOpen b).ncard = 4 * excess (Λ ω) b := by
  filter_upwards [hm.ae_regular b b,count_ae Λ hm b] with ω h he
  rw [halfOpen_eq (L := Λ ω) (fun p hp => (h p hp).2.1),he]

end

end GrossCrossings.Directional.ExcessCount
