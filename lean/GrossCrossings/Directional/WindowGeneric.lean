import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Almost sure independence of sampled columns

Up to the ambient dimension, the span of the previous columns is always
a proper subspace. An absolutely continuous column misses it almost surely.
The independence event is open, so Fubini applies to the whole event.
-/

namespace GrossCrossings.Directional.WindowGeneric

open MeasureTheory Module Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [ν.IsAddHaarMeasure]

theorem ae_notMem_span {n : ℕ} (hn : n < finrank ℝ E) {μ : Measure E} (hμ : μ ≪ ν)
    (v : Fin n → E) :
    ∀ᵐ x ∂μ, x ∉ Submodule.span ℝ (range v) := by
  have hne : Submodule.span ℝ (range v) ≠ ⊤ := by
    intro h
    exact hn.not_ge (by simpa using finrank_le_of_span_eq_top h)
  rw [ae_iff]
  simpa using hμ (ν.addHaar_submodule _ hne)

theorem ae_linearIndependent_pi {n : ℕ} (hn : n ≤ finrank ℝ E)
    (μ : Fin n → Measure E) [∀ i, SigmaFinite (μ i)] (hμ : ∀ i, μ i ≪ ν) :
    ∀ᵐ v ∂Measure.pi μ, LinearIndependent ℝ v := by
  induction n with
  | zero => exact .of_forall fun _ => linearIndependent_empty_type
  | succ n ih =>
    have hp := (measurePreserving_piFinSuccAbove (α := fun _ => E) μ 0).symm
    have hm : MeasurableSet {v : Fin (n + 1) → E | LinearIndependent ℝ v} :=
      isOpen_setOfPred_linearIndependent.measurableSet
    rw [← hp.map_eq, ae_map_iff hp.measurable.aemeasurable hm]
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0).symm
    have hm' : MeasurableSet {p : E × (Fin n → E) | LinearIndependent ℝ (e p)} :=
      hm.preimage hp.measurable
    apply (Measure.ae_prod_iff_ae_ae hm').mpr
    apply (Measure.ae_ae_comm (p := fun x v => LinearIndependent ℝ (e (x, v))) hm').mpr
    filter_upwards [ih (Nat.le_of_succ_le hn) (fun i => μ ((0 : Fin (n + 1)).succAbove i))
      (fun i => hμ _)] with v hv
    filter_upwards [ae_notMem_span hn (hμ 0) v] with x hx
    simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero] using hv.finCons hx

theorem iid {n : ℕ} (hn : n ≤ finrank ℝ E) {μ : Measure E} [SigmaFinite μ] (hμ : μ ≪ ν) :
    ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), LinearIndependent ℝ v :=
  ae_linearIndependent_pi hn (fun _ => μ) (fun _ => hμ)

end GrossCrossings.Directional.WindowGeneric
