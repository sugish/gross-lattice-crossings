import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# From a sequential rectangle test to the product distribution

No density or conditioning on a null event is used. At each step we test
only a measurable rectangle of earlier coordinates against a measurable
set for the current one. The output identifies the law on every measurable
subset of the finite product, not only rectangles.
-/

namespace GrossCrossings.Directional.WindowConditioning

noncomputable section

open MeasureTheory ProbabilityTheory Finset

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {n : ℕ} {μ : Measure Ω} {X : Fin n → Ω → E} {ν : Fin n → Measure E}

/-- The event specified by the coordinates strictly before i. -/
def past (X : Fin n → Ω → E) (i : Fin n) (S : Fin n → Set E) : Set Ω :=
  {ω | ∀ j, j < i → X j ω ∈ S j}

/-- Conditional law in a division-free form. The witnesses S j for
j ≥ i have no effect. -/
def Step (μ : Measure Ω) (X : Fin n → Ω → E) (ν : Fin n → Measure E) : Prop :=
  ∀ (i : Fin n) (S : Fin n → Set E), (∀ j, j < i → MeasurableSet (S j)) →
    ∀ T : Set E, MeasurableSet T →
      μ (past X i S ∩ (X i ⁻¹' T)) = μ (past X i S) * ν i T

/-- The condition on previous boxes applies to every subcollection
of earlier indices by filling omitted entries with the whole space. -/
theorem Step.subset (h : Step μ X ν) (i : Fin n) (J : Finset (Fin n))
    (hJ : ∀ j ∈ J, j < i) (S : Fin n → Set E) (hs : ∀ j ∈ J, MeasurableSet (S j))
    (T : Set E) (ht : MeasurableSet T) :
    μ ({ω | ∀ j ∈ J, X j ω ∈ S j} ∩ (X i ⁻¹' T)) =
      μ {ω | ∀ j ∈ J, X j ω ∈ S j} * ν i T := by
  let S' := fun j => if j ∈ J then S j else Set.univ
  have hs' : ∀ j, j < i → MeasurableSet (S' j) := by
    intro j _
    unfold S'
    split
    · exact hs j ‹j ∈ J›
    · exact MeasurableSet.univ
  have he : past X i S' = {ω | ∀ j ∈ J, X j ω ∈ S j} := by
    ext ω
    constructor
    · intro hp j hj
      simpa only [S', if_pos hj] using hp j (hJ j hj)
    · intro hp j _
      by_cases hj : j ∈ J
      · simpa only [S', if_pos hj] using hp j hj
      · simp [S', hj]
  simpa only [he] using h i S' hs' T ht

variable [IsProbabilityMeasure μ]

theorem Step.box (h : Step μ X ν) (J : Finset (Fin n)) (S : Fin n → Set E)
    (hs : ∀ j ∈ J, MeasurableSet (S j)) :
    μ {ω | ∀ j ∈ J, X j ω ∈ S j} = ∏ j ∈ J, ν j (S j) := by
  induction J using Finset.induction_on_max with
  | empty => simp
  | insert i J hJ ih =>
    have hnot : i ∉ J := fun hi => (hJ i hi).false
    have hj : ∀ j ∈ J, MeasurableSet (S j) := fun j hj => hs j (mem_insert_of_mem hj)
    have he : {ω | ∀ j ∈ insert i J, X j ω ∈ S j} =
        {ω | ∀ j ∈ J, X j ω ∈ S j} ∩ (X i ⁻¹' S i) := by
      ext ω
      simp [and_comm]
    rw [he, h.subset i J hJ S hj (S i) (hs i (mem_insert_self ..)), ih hj,
      prod_insert hnot, mul_comm]

/-- The one-coordinate target measures are forced by the tests. -/
theorem Step.marginal (h : Step μ X ν) (hX : ∀ i, Measurable (X i)) (i : Fin n) :
    μ.map (X i) = ν i := by
  ext T ht
  rw [Measure.map_apply (hX i) ht]
  simpa using h.subset i ∅ (by simp) (fun _ => Set.univ) (by simp) T ht

theorem Step.independent (h : Step μ X ν) : iIndepFun X μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro J S hs
  have he : (⋂ i ∈ J, X i ⁻¹' S i) = {ω | ∀ i ∈ J, X i ω ∈ S i} := by
    ext ω
    simp
  rw [he, h.box J S hs]
  refine prod_congr rfl fun i hi => ?_
  simpa using (h.subset i ∅ (by simp) (fun _ => Set.univ) (by simp) (S i) (hs i hi)).symm

/-- The joint pushforward equals the prescribed product measure. Neither
sigma-finiteness nor normalization of the targets needs to be assumed. -/
theorem Step.map_pi (h : Step μ X ν) (hX : ∀ i, Measurable (X i)) :
    μ.map (fun ω i => X i ω) = Measure.pi ν := by
  have he : (fun i => μ.map (X i)) = ν := funext (h.marginal hX)
  exact (h.independent.map_fun_eq_pi_map (fun i => (hX i).aemeasurable)).trans
    (congrArg Measure.pi he)

/-- In particular every measurable event of the whole tuple has the
same probability as in the independent product model. -/
theorem Step.preimage (h : Step μ X ν) (hX : ∀ i, Measurable (X i))
    {B : Set (Fin n → E)} (hB : MeasurableSet B) :
    μ ((fun ω i => X i ω) ⁻¹' B) = Measure.pi ν B := by
  rw [← h.map_pi hX, Measure.map_apply (measurable_pi_lambda _ hX) hB]

/-- The observed history before coordinate i. -/
def history (X : Fin n → Ω → E) (i : Fin n) (ω : Ω) (j : {j : Fin n // j < i}) : E :=
  X j.1 ω

/-- The sigma-algebra of the past, without completion. -/
abbrev previous (X : Fin n → Ω → E) (i : Fin n) : MeasurableSpace Ω :=
  MeasurableSpace.comap (history X i) inferInstance

omit [MeasurableSpace Ω] in
theorem past_measurable (X : Fin n → Ω → E) (i : Fin n) (S : Fin n → Set E)
    (hs : ∀ j, j < i → MeasurableSet (S j)) :
    MeasurableSet[previous X i] (past X i S) := by
  let T := fun j : {j : Fin n // j < i} => S j.1
  refine ⟨Set.univ.pi T, MeasurableSet.univ_pi (fun j => hs j.1 j.2), ?_⟩
  ext ω
  constructor
  · intro h j hj
    exact h (i := ⟨j,hj⟩) (Set.mem_univ _)
  · intro h j _
    exact h j.1 j.2

/-- A direct formulation with arbitrary past events, in particular
applicable to real coordinates with beta marginal laws. -/
theorem map_pi_of_history (hX : ∀ i, Measurable (X i))
    (h : ∀ (i : Fin n) (A : Set Ω), MeasurableSet[previous X i] A →
      ∀ T : Set E, MeasurableSet T → μ (A ∩ X i ⁻¹' T) = μ A * ν i T) :
    μ.map (fun ω i => X i ω) = Measure.pi ν :=
  Step.map_pi (fun i S hs => h i _ (past_measurable X i S hs)) hX

end

end GrossCrossings.Directional.WindowConditioning
