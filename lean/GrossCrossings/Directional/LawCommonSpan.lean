import GrossCrossings.Directional.GrossSandwich
import GrossCrossings.Directional.OrderRealization
import GrossCrossings.Directional.CommonPresentation

/-!
# Transferring a cutoff between orders with a common rational presentation

The bound B need only apply to spans of trace-basis orders. For a given
matrix pair the marked planes identify their two rational algebras.
There is no classification hypothesis on other rational algebras.
-/

open Matrix
namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderGram OrderPresentation OrderSubring

/-- Move the second order into the span of the first. Conjugacy there
implies isometry of the original lattices. All other pairs are covered
by the intrinsic maximum in that one span. -/
theorem span_excess_of_iso {p B : ℕ} {S T : Subring H}
    (hp : p.Prime) (hs : 1468408 ≤ p) (O : TraceBasis p S) (U : TraceBasis p T)
    (hB : maximalMaximum (Algebra.adjoin ℚ (S : Set H)) ≤ B)
    (e : (Algebra.adjoin ℚ (T : Set H)) ≃ₐ[ℚ] Algebra.adjoin ℚ (S : Set H)) :
    Isometric S T ∨ ∃ n : ℤ, 0 < n ∧ n ≤ (B:ℤ) ∧ reps T n < reps S n := by
  let A := Algebra.adjoin ℚ (S : Set H)
  obtain ⟨T',ht,hU,he⟩ := copy_in hp.pos U e
  have hm : MaximalIn A T' := (maximal_iff_trace hp O).mpr ⟨ht,hU⟩
  by_cases h : InAlgebraConjugate A S T'
  · obtain ⟨v,hv⟩ := h
    obtain ⟨f,hf⟩ := isometric_of_conjugate (S := S) (T := T') ⟨_,hv⟩
    obtain ⟨g,hg⟩ := isometric_of_conjugate he
    refine Or.inl ⟨f.trans g.symm,fun x => ?_⟩
    change Quaternion.normSq (g.symm (f x)).val = _
    rw [← hg,g.apply_symm_apply,hf]
  · obtain ⟨n,hn,hle,hlt⟩ := maximal_cover_model hp hs O rfl S T'
      (trace_maximal hp O) hm h
    rw [← reps_eq_of_isometric (isometric_of_conjugate he)] at hlt
    exact Or.inr ⟨n,hn,hle.trans (by exact_mod_cast hB),hlt⟩

/-- A common norm on axis 2 and an isomorphism of the plane symbols
for axes 2 and 1 suffice to transfer the ordered excess to matrices.
The two plane determinants may differ. -/
theorem common_span_excess {p B a b b' : ℕ} {M N : Mat}
    (hp : p.Prime) (hs : 1468408 ≤ p)
    (hB : ∀ S : Subring H, Nonempty (TraceBasis p S) →
      maximalMaximum (Algebra.adjoin ℚ (S : Set H)) ≤ B)
    (hm : Admissible p M) (hn : Admissible p N)
    (ha : 0 < a) (hb : 0 < b) (hb' : 0 < b')
    (hx : M.adjugate 2 2 = (a:ℤ))
    (hd : M.adjugate 2 2 * M.adjugate 1 1 - M.adjugate 2 1 ^ 2 = (b:ℤ))
    (hx' : N.adjugate 2 2 = (a:ℤ))
    (hd' : N.adjugate 2 2 * N.adjugate 1 1 - N.adjugate 2 1 ^ 2 = (b':ℤ))
    (he : Nonempty (QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(4*b' : ℚ)) ≃ₐ[ℚ]
      QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(4*b : ℚ)))) :
    (∃ Q : Mat, N.adjugate = Qᵀ * M.adjugate * Q) ∨
      ∃ n : ℤ, 0 < n ∧ n ≤ (B:ℤ) ∧ count N n < count M n := by
  obtain ⟨V,hV⟩ := realize hp.pos hm
  obtain ⟨W,hW⟩ := realize hp.pos hn
  obtain ⟨O,_,hO⟩ := subring_realization hp.pos V
  obtain ⟨U,_,hU⟩ := subring_realization hp.pos W
  have hg : integralGram O.T = M.adjugate := hO.symm ▸ hV
  have hg' : integralGram U.T = N.adjugate := hU.symm ▸ hW
  obtain ⟨f⟩ := plane_presentation_axes (i := 2) (j := 1) hp.pos O ha hb
    (by rwa [hg]) (by rwa [hg])
  obtain ⟨g⟩ := plane_presentation_axes (i := 2) (j := 1) hp.pos U ha hb'
    (by rwa [hg']) (by rwa [hg'])
  obtain ⟨e⟩ := he
  have h := span_excess_of_iso hp hs O U (hB _ ⟨O⟩) ((g.symm.trans e).trans f)
  rwa [isometric_iff hp.pos O U hm hn hg hg', reps_eq_count hp.pos O hg,
    reps_eq_count hp.pos U hg'] at h

end GrossCrossings.Directional.GrossBridge

#print axioms GrossCrossings.Directional.GrossBridge.span_excess_of_iso
#print axioms GrossCrossings.Directional.GrossBridge.common_span_excess
