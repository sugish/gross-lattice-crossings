import GrossCrossings.Directional.OrderInclusion
import GrossCrossings.Directional.OrderNonunit
import GrossCrossings.Directional.OrderTraceIntegral
import GrossCrossings.Directional.OrderUnitBasis

/-!
# Maximality of prime-discriminant Hamilton orders

An overring with a four-element integral basis is equal to the order.
We do not require trace data, a preferred basis or a discriminant
condition on the overring.
-/

namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderSubring Module

variable {p : ℕ} {S T : Subring H}

/-- A proper overorder would have trace determinant one. -/
theorem maximal_of_rank_four (hp : p.Prime) (O : TraceBasis p S)
    (h : S ≤ T) (b : Basis Four ℤ T) : S = T := by
  obtain ⟨b',h1⟩ := unit_basis b
  obtain ⟨R,hR⟩ := trace_matrix_integral b' (overorder_det_ne_zero hp O h b')
  rcases order_inclusion_eq_or_one hp O h b' R hR with he|hd
  · exact he
  · exact (no_discriminant_one (S := T) ⟨b',h1,R,hR,by simpa using hd⟩).elim

private theorem subring_free (T : Subring H) [Module.Finite ℤ T] : Free ℤ T := by
  let F := (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)).toLinearMap.restrictScalars ℤ
  let f := F.comp T.subtype.toAddMonoidHom.toIntLinearMap
  have hi : Function.Injective f :=
    (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)).injective.comp
      (show Function.Injective (fun t : T => (t : H)) from Subtype.val_injective)
  let : Module.IsTorsionFree ℤ T := hi.moduleIsTorsionFree f (fun r x => f.map_smul r x)
  infer_instance

/-- Clearing a separate denominator for each basis element preserves
linear independence, so the rank cannot increase in the rational span. -/
theorem overorder_rank [Module.Finite ℤ T] (a : Basis Four ℤ S) (h : S ≤ T)
    (hr : ∀ x ∈ T, ∃ n : ℕ, 0 < n ∧ n • x ∈ S) : finrank ℤ T = 4 := by
  let : Free ℤ T := subring_free T
  let : Module.Finite ℤ S := Module.Finite.of_basis a
  let f := (Subring.inclusion h).toAddMonoidHom.toIntLinearMap
  have hf : Function.Injective f := Subring.inclusion_injective h
  have hs : finrank ℤ S = 4 := (finrank_eq_card_basis a).trans (Fintype.card_fin _)
  apply le_antisymm
  · let b := finBasis ℤ T
    choose n hn hb using fun i => hr _ (b i).property
    let g (i : Fin (finrank ℤ T)) : S := ⟨n i • (b i : H), hb i⟩
    have hg (i) : f (g i) = (n i : ℤ) • b i := by
      rw [natCast_zsmul]
      rfl
    have hl : LinearIndependent ℤ g := by
      rw [Fintype.linearIndependent_iff]
      intro u hu i
      have hz := congrArg f hu
      rw [map_sum,map_zero] at hz
      simp only [map_zsmul,hg,←mul_smul] at hz
      have hx := (Fintype.linearIndependent_iff.mp b.linearIndependent)
        (fun j => u j * (n j : ℤ)) hz i
      exact (mul_eq_zero.mp hx).resolve_right (Int.natCast_ne_zero.mpr (hn i).ne')
    simpa only [Fintype.card_fin,hs] using hl.fintype_card_le_finrank
  · exact hs.ge.trans (LinearMap.finrank_le_finrank_of_injective hf)

/-- Maximality in the rational algebra spanned by S. The last hypothesis
expresses membership in that algebra by clearing a positive denominator. -/
theorem maximal_in_rational_span [Module.Finite ℤ T] (hp : p.Prime)
    (O : TraceBasis p S) (h : S ≤ T)
    (hr : ∀ x ∈ T, ∃ n : ℕ, 0 < n ∧ n • x ∈ S) : S = T := by
  let : Free ℤ T := subring_free T
  exact maximal_of_rank_four hp O h (finBasisOfFinrankEq ℤ T (overorder_rank O.basis h hr))

end GrossCrossings.Directional.GrossBridge
