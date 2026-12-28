import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Normal directions of contacts with necessarily zero weights

The positive normals are indexed by ι, the remaining normals by κ.
Average witnesses of positivity before asking which normals can affect
the dimension. A strict separator exists even for dependent normals.
-/

namespace GrossCrossings.Directional.SimultaneousSupport

open Set Filter Topology
noncomputable section

variable {ι κ V : Type*} [Fintype ι] [Fintype κ]

/-- The index set consists of all contacts that can receive positive weight.
For each such index use its own supporting decomposition and then average. -/
theorem common_weights [Nonempty ι] [AddCommGroup V] [Module ℝ V]
    {P : ι → V} {x : V}
    (hh : ∀ i, ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ 0 < w i ∧ ∑ j, w j • P j = x) :
    ∃ w : ι → ℝ, (∀ j, 0 < w j) ∧ ∑ j, w j • P j = x := by
  choose w hw hp he using hh
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨fun j => (Fintype.card ι : ℝ)⁻¹ * ∑ i, w i j, fun j => ?_, ?_⟩
  · refine mul_pos (inv_pos.mpr hn) ?_
    exact lt_of_lt_of_le (hp j) (Finset.single_le_sum (f := fun i => w i j)
      (fun i _ => hw i j) (Finset.mem_univ j))
  · simp_rw [mul_smul, Finset.sum_smul]
    rw [← Finset.smul_sum, Finset.sum_comm]
    simp_rw [he, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [inv_smul_smul₀ hn.ne']

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- No alternative nonnegative representation can spend weight on Q. -/
def ForcedZero (P : ι → V) (Q : κ → V) (x : V) : Prop :=
  ∀ (u : ι → ℝ) (v : κ → ℝ), (∀ i, 0 ≤ u i) → (∀ j, 0 ≤ v j) →
    (∑ i, u i • P i) + (∑ j, v j • Q j) = x → ∀ j, v j = 0

variable {P : ι → V} {Q : κ → V} {w : ι → ℝ} {x : V}

/-- A nonnegative combination of the forced-zero normals in the positive
span is trivial. Perturb the positive weights along any such relation. -/
theorem no_positive_relation (hw : ∀ i, 0 < w i) (he : ∑ i, w i • P i = x)
    (hQ : ForcedZero P Q x) {v : κ → ℝ} (hv : ∀ j, 0 ≤ v j)
    (hspan : (∑ j, v j • Q j) ∈ Submodule.span ℝ (range P)) :
    ∀ j, v j = 0 := by
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ε * d i < w i := by
    refine eventually_all.mpr fun i => ?_
    have h : Tendsto (fun ε : ℝ => ε * d i) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0)).mul_const (d i)
    exact h.eventually (gt_mem_nhds (hw i))
  obtain ⟨ε, hε, hε'⟩ := (hpos.and self_mem_nhdsWithin).exists
  have hεpos : 0 < ε := hε'
  have heq : (∑ i, (w i - ε * d i) • P i) + (∑ j, (ε * v j) • Q j) = x := by
    simp_rw [sub_smul, mul_smul]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum, he, hd, sub_add_cancel]
  have hzero := hQ _ _ (fun i => (sub_pos.mpr (hε i)).le)
    (fun j => mul_nonneg hεpos.le (hv j)) heq
  exact fun j => (mul_eq_zero.mp (hzero j)).resolve_left hεpos.ne'

/-- The dual formulation of a point in the interior of the residual cone. -/
theorem strict_direction [FiniteDimensional ℝ V]
    (hw : ∀ i, 0 < w i) (he : ∑ i, w i • P i = x) (hQ : ForcedZero P Q x) :
    ∃ f : V →L[ℝ] ℝ, (∀ i, f (P i) = 0) ∧ (∀ j, f (Q j) < 0) := by
  classical
  let A : (κ → ℝ) →ₗ[ℝ] V := ∑ j, (LinearMap.proj (R := ℝ) j).smulRight (Q j)
  let W := A '' stdSimplex ℝ κ
  let E := Submodule.span ℝ (range P)
  have hdis : Disjoint W (E : Set V) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ hE
    have hspan : (∑ j, v j • Q j) ∈ E := by
      simpa [A, LinearMap.sum_apply] using hE
    have hv0 := no_positive_relation hw he hQ hv.1 hspan
    have hsum : ∑ j, v j = 1 := hv.2
    simp [hv0] at hsum
  obtain ⟨f, u, v, hu, huv, hv⟩ := geometric_hahn_banach_compact_closed
    ((convex_stdSimplex ℝ κ).linear_image A)
    ((isCompact_stdSimplex ℝ κ).image A.continuous_of_finiteDimensional)
    E.convex E.closed_of_finiteDimensional hdis
  refine ⟨f, fun i => ?_, fun j => ?_⟩
  · have hi : P i ∈ E := Submodule.subset_span (Set.mem_range_self i)
    by_contra h
    have hbad := hv _ (E.smul_mem (v / f (P i)) hi)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at hbad
    exact lt_irrefl _ hbad
  · have hj : Q j ∈ W := by
      refine ⟨fun i => if i = j then 1 else 0, ⟨fun i => ?_, ?_⟩, ?_⟩
      · by_cases h : i = j <;> simp [h]
      · simp
      · simp [A, LinearMap.sum_apply, ite_smul]
    have hzero := hv 0 E.zero_mem
    rw [map_zero] at hzero
    exact (hu _ hj).trans (huv.trans hzero)

end
end GrossCrossings.Directional.SimultaneousSupport
