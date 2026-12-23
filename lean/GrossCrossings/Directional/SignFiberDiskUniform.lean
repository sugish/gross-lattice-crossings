import GrossCrossings.Directional.SignFiberDiskBridge
import GrossCrossings.Directional.SignFiberUniformRows

/-!
# Moving cutoffs in the disk experiment

Unlike a collection of fixed-cutoff observations, this input uses the
same rates and eventual threshold for every cutoff in [2,3]. Only the
observed restricted moment is required. The auxiliary full row has its
own model identity and is never identified with an empirical total.
-/

namespace GrossCrossings.Directional.SignFiberDiskUniform

open Real Filter Finset MeasureTheory SignFiberDiskBridge SignFiberAssembly
  SignFiberAssemblyRate SignFiberRowBridge SignFiberFormula SignFiberShape

noncomputable section

universe w'

variable {δ γ v : ℝ} {I : ℕ → Finset ℕ} {α : ℕ → ℕ → ℝ}
  {r : ℕ → ℕ} {B : ℕ → ℝ → ℝ}

/-- The path mixture and its two outside terms may vary with the cutoff.
The rates and the threshold from which the identities hold may not. -/
def Observation (I : ℕ → Finset ℕ) (α : ℕ → ℕ → ℝ) (r : ℕ → ℕ)
    (δ γ : ℝ) (B : ℕ → ℝ → ℝ) : Prop :=
  ∃ (L : Rates γ) (_ : Setup L δ), L.ε < log 2 ∧
    ∀ᶠ n in atTop, ∀ a ∈ Set.Icc (2:ℝ) 3,
      ∃ (Ξ : Type w') (_ : MeasurableSpace Ξ) (μ : Measure Ξ)
        (D : Design Ξ (I n)) (o t : ℝ), IsProbabilityMeasure μ ∧
        Outside L (I n).card 0 o t ∧
        B n a = (component D μ (r n) a o t).read (I n) (α n)

theorem local_rows (hm : Tendsto (fun i => (I i).card) atTop atTop)
    (hr : Tendsto r atTop atTop) (hrm : ∀ᶠ i in atTop, r i ≤ (I i).card)
    (h : Observation I α r δ γ B) :
    SignFiberUniformRows.Local I α r δ γ B := by
  obtain ⟨L,S,he,hobs⟩ := h
  refine ⟨L,?_⟩
  filter_upwards [SignFiberDiskBridge.rows S he hm hr hrm,
    S.eventually_geometry he hm 3,hobs] with n hn hg ho
  intro a ha
  obtain ⟨Ξ,hΞ,μ,D,o,t,hμ,hout,hB⟩ := ho a ha
  have ht : Outside L (I n).card 1 1 0 := by
    have hC := L.C_nonneg
    constructor <;> simp only [sub_self,abs_zero] <;> positivity
  have hfull : Identified L (I n) (r n) a μ
      (component D μ (r n) a o t)
      (component D μ (r n) (exp (L.ε * (I n).card)) 1 0) := ⟨hout,ht,D,rfl,rfl⟩
  exact ⟨_,_,_,hn μ a (le_trans (by norm_num) ha.1) (ha.2.trans hg.2.2.1) _ _ hfull,hB⟩

/-- In particular, the error is exponentially small uniformly for
the moving cutoffs used by the conditional edge law. -/
theorem approx (H : Weights I α r δ γ v)
    (hm : Tendsto (fun i => (I i).card) atTop atTop)
    (hr : Tendsto r atTop atTop) (hrm : ∀ᶠ i in atTop, r i ≤ (I i).card)
    (h : Observation I α r δ γ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, SignFiberEdgeUniform.Approx (r n) (B n)
      (A * score (I n) (α n) (r n)) (exp (-η * (I n).card)) :=
  SignFiberUniformRows.approx H hm hr (local_rows hm hr hrm h)

end
end GrossCrossings.Directional.SignFiberDiskUniform
