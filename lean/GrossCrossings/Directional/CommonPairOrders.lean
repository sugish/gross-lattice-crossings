import GrossCrossings.Directional.OrderRealization
import GrossCrossings.Directional.GrossLatticeBridge
import GrossCrossings.Directional.CommonPairData
import GrossCrossings.Directional.CommonPresentation
import GrossCrossings.Directional.Axis31Equiv

/-!
# Realizing the lower-bound pair in isomorphic rational algebras

The two embedded orders keep their own trace bases and primitive
representation counts. We identify their rational spans by the marked
plane, including the unequal determinants on the axis of norm 31.
-/

open Matrix
namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderGram OrderPresentation OrderSubring

private theorem symbol_equiv {p a b b' : ℕ} (hp : 0 < p)
    (h : b = b' ∨ (a = 31 ∧ b = 8*p ∧ b' = 4*p)) :
    Nonempty (QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(4*b' : ℚ)) ≃ₐ[ℚ]
      QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(4*b : ℚ))) := by
  rcases h with rfl | ⟨rfl,rfl,rfl⟩
  · exact ⟨AlgEquiv.refl⟩
  · exact axis31_equiv hp

/-- Two nonisometric Gross lattices of trace-basis orders of discriminant
p², with no strict excess in the indicated direction below p/6.
The final isomorphism identifies the rational algebras, without choosing
a classification of all quaternion algebras over the rationals. -/
theorem common_pair_orders {p : ℕ} (hp : p.Prime) (hs : 1468408 ≤ p) :
    ∃ S T : Subring H, Nonempty (TraceBasis p S) ∧ Nonempty (TraceBasis p T) ∧
      ¬ Isometric S T ∧ (∀ n : ℤ, 0 < n → 6*n < (p : ℤ) → reps S n ≤ reps T n) ∧
      Nonempty ((Algebra.adjoin ℚ (T : Set H)) ≃ₐ[ℚ] Algebra.adjoin ℚ (S : Set H)) := by
  obtain ⟨M,N,hm,hn,hne,hcounts,i,j,a,b,b',ha,hb,hb',hx,hd,hx',hd',hpair⟩ :=
    common_pair_data hp hs
  obtain ⟨V,hV⟩ := realize hp.pos hm
  obtain ⟨W,hW⟩ := realize hp.pos hn
  obtain ⟨O,_,hO⟩ := subring_realization hp.pos V
  obtain ⟨U,_,hU⟩ := subring_realization hp.pos W
  have hg : integralGram O.T = M.adjugate := hO.symm ▸ hV
  have hg' : integralGram U.T = N.adjugate := hU.symm ▸ hW
  refine ⟨embedded V, embedded W, ⟨O⟩, ⟨U⟩, ?_, ?_, ?_⟩
  · exact fun hi => hne ((isometric_iff hp.pos O U hm hn hg hg').mp hi)
  · rwa [reps_eq_count hp.pos O hg, reps_eq_count hp.pos U hg']
  · obtain ⟨f⟩ := plane_presentation_axes (i := i) (j := j) hp.pos O ha hb
      (by rwa [hg]) (by rwa [hg])
    obtain ⟨g⟩ := plane_presentation_axes (i := i) (j := j) hp.pos U ha hb'
      (by rwa [hg']) (by rwa [hg'])
    obtain ⟨e⟩ := symbol_equiv hp.pos hpair
    exact ⟨(g.symm.trans e).trans f⟩

end GrossCrossings.Directional.GrossBridge
