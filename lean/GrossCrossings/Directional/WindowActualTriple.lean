import GrossCrossings.Directional.WindowShortestCompletion
import GrossCrossings.Directional.ThreeFrameRealization
import GrossCrossings.Directional.ThreeJointLaw

/-!
# The Voronoi description for every three-dimensional lattice

Start with a full discrete lattice. Its third length, defined using all
independent triples, is realized by the shortest point off the plane of
any ordered minimizing pair. A basis of the lattice and the Voronoi data
are obtained at once. No genericity or probability hypotheses occur here.
-/

namespace GrossCrossings.Directional.WindowVoronoi

open Module ThreeSaturation

noncomputable section

variable {L : Submodule ℤ Space} {u v a : Space}

/-- Closed radii admitting three independent lattice vectors. -/
def thirdRadii (L : Submodule ℤ Space) : Set ℝ :=
  {b | ∃ f : Fin 3 → Space, LinearIndependent ℝ f ∧ ∀ i, f i ∈ L ∧ ‖f i‖ ≤ b}

private theorem some_out (h : Frame L u v) {f : Fin 3 → Space}
    (hi : LinearIndependent ℝ f) :
    ∃ i, f i ∉ Submodule.span ℝ ({u,v} : Set Space) := by
  by_contra! hh
  have hle : Submodule.span ℝ (Set.range f) ≤ Submodule.span ℝ (Set.range ![u,v]) := by
    rw [Matrix.range_cons_cons_empty, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact hh i
  have hf := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hi, finrank_span_eq_card h.indep] at hf
  norm_num at hf

namespace Shortest

variable (H : Shortest L u v a)
include H

theorem third_least : IsLeast (thirdRadii L) ‖a‖ := by
  refine ⟨⟨Fin.cons a ![u,v], H.independent, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨H.top, le_rfl⟩
    · exact ⟨H.pair.left, H.pair.ordered.trans H.ordered⟩
    · exact ⟨H.pair.right, H.ordered⟩
  · rintro b ⟨f,hi,hf⟩
    obtain ⟨i,ho⟩ := some_out H.pair hi
    exact (H.least _ (hf i).1 ho).trans (hf i).2

theorem integral_span :
    Submodule.span ℤ (Set.range (Fin.cons a ![u,v] : Fin 3 → Space)) = L := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact H.top
    · exact H.pair.left
    · exact H.pair.right
  · intro x hx
    obtain ⟨k,m,n,rfl⟩ := H.generates x hx
    let f : Fin 3 → Space := Fin.cons a ![u,v]
    let S := Submodule.span ℤ (Set.range f)
    have hm (i : Fin 3) : f i ∈ S := Submodule.subset_span (Set.mem_range_self i)
    exact S.add_mem (S.smul_mem k (hm 0))
      (S.add_mem (S.smul_mem m (hm 1)) (S.smul_mem n (hm 2)))

/-- The generators are a basis over the integers, with the third
direction listed first in accordance with the Fin.cons convention. -/
theorem integer_basis :
    ∃ B : Basis (Fin 3) ℤ L, (B 0 : Space) = a ∧ (B 1 : Space) = u ∧ (B 2 : Space) = v := by
  let B := (Basis.span (H.independent.restrict_scalars' (R := ℤ))).map
    (LinearEquiv.ofEq _ _ H.integral_span)
  have he (i : Fin 3) :
      (B i : Space) = (Fin.cons a ![u,v] : Fin 3 → Space) i := by
    unfold B
    rw [Basis.map_apply, Basis.span_apply]
    rfl
  exact ⟨B,he 0,he 1,he 2⟩

end Shortest

variable [DiscreteTopology L] [IsZLattice ℝ L]

/-- Minimize off a prescribed plane in a finite ball. -/
theorem extend_pair (h : Frame L u v) : ∃ a, Shortest L u v a := by
  let B : Basis (Fin 3) ℤ L := (Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq
    (by rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ, finrank_euclideanSpace]))
  let e := B.ofZLatticeBasis ℝ L
  obtain ⟨i,hi⟩ := some_out h e.linearIndependent
  have hm : e i ∈ L := by
    rw [show e i = (B i : Space) from B.ofZLatticeBasis_apply ℝ L i]
    exact (B i).property
  let S := {x : Space | x ∈ L ∧ x ∉ Submodule.span ℝ ({u,v} : Set Space) ∧ ‖x‖ ≤ ‖e i‖}
  have hb : (Metric.closedBall (0 : Space) ‖e i‖ ∩ (L : Set Space)).Finite := by
    change (_ ∩ (L.toAddSubgroup : Set Space)).Finite
    have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  have hs : S.Finite := hb.subset fun _ hx => ⟨mem_closedBall_zero_iff.mpr hx.2.2,hx.1⟩
  obtain ⟨a,ha,hmin⟩ := Set.exists_min_image S norm hs ⟨e i,hm,hi,le_rfl⟩
  refine ⟨a,h,ha.1,ha.2.1,?_⟩
  intro x hx ho
  rcases le_total ‖x‖ ‖e i‖ with he | he
  · exact hmin x ⟨hx,ho,he⟩
  exact ha.2.2.trans he

/-- Every full lattice has an integral completion with Voronoi shift.
The lengths agree with the joint-law variables and the third ball threshold. -/
theorem actual_triple (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ u v z w : Space, Completion L u v z w ∧ Shortest L u v (z+w) ∧
      ThreeJointLaw.minima L = (‖u‖, ‖v‖) ∧ IsLeast (thirdRadii L) ‖z+w‖ := by
  obtain ⟨x,hx,y,hy,hi,_⟩ := (ThreeJointLaw.second_le L _).mp le_rfl
  obtain ⟨u,v,h⟩ := ThreeFrameRealization.exists_frame hx hy hi
  obtain ⟨a,ha⟩ := extend_pair h
  obtain ⟨z,w,rfl,hc⟩ := ha.completion
  refine ⟨u,v,z,w,hc,ha,?_,ha.third_least⟩
  apply Prod.ext
  · refine le_antisymm ((ThreeJointLaw.first_le L _).mpr
      ⟨u,h.left,h.indep.ne_zero 0,le_rfl⟩) ?_
    obtain ⟨q,hq,h₀,hb⟩ := (ThreeJointLaw.first_le L _).mp le_rfl
    exact (h.first q hq h₀).trans hb
  · refine le_antisymm ((ThreeJointLaw.second_le L _).mpr
      ⟨u,h.left,v,h.right,h.indep,h.ordered,le_rfl⟩) ?_
    obtain ⟨p,hp,q,hq,hpq,hb,hc'⟩ := (ThreeJointLaw.second_le L _).mp le_rfl
    exact (ThreeFrameRealization.second_le_max h hp hq hpq).trans (max_le hb hc')

end

end GrossCrossings.Directional.WindowVoronoi
