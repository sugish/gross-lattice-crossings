import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Homotopy.Basic

/-! Descend a motion planner defined on one open set of representative pairs. -/
namespace GrossCrossings.Directional.LensGluing30
open Topology

variable {B X Y : Type*} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]

theorem glue (q : B → X) (hq : IsOpenQuotientMap q)
    (V : Set B) (hV : IsOpen V)
    (H : B × unitInterval → Y) (hH : ContinuousOn H {z | z.1 ∈ V})
    (hconst : ∀ x ∈ V, ∀ y ∈ V, q x = q y → ∀ t, H (x,t) = H (y,t)) :
    ∃ F : (↥(q '' V)) × unitInterval → Y, Continuous F ∧
      ∀ z : (↥(q '' V)) × unitInterval, ∀ b ∈ V, q b = z.1.val → F z = H (b,z.2) := by
  let r : V → (q '' V) := fun v => ⟨q v.val, v.val, v.property, rfl⟩
  have hr : IsOpenQuotientMap r := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, b, hb, rfl⟩
      exact ⟨⟨b,hb⟩, rfl⟩
    · exact (hq.continuous.comp continuous_subtype_val).subtype_mk _
    · intro W hW
      have he : r '' W = Subtype.val ⁻¹' (q '' (Subtype.val '' W)) := by
        ext z
        constructor
        · rintro ⟨x,hx,rfl⟩
          exact ⟨x.val,⟨x,hx,rfl⟩,rfl⟩
        · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
          exact ⟨x,hx,Subtype.ext he⟩
      rw [he]
      exact (hq.isOpenMap _ (hV.isOpenMap_subtype_val W hW)).preimage continuous_subtype_val
  choose s hs using hr.surjective
  let F : (↥(q '' V)) × unitInterval → Y := fun z => H ((s z.1).1,z.2)
  have hv : ∀ z : (↥(q '' V)) × unitInterval, ∀ b ∈ V, q b = z.1.val → F z = H (b,z.2) := by
    intro z b hb h
    exact hconst _ (s z.1).2 b hb ((congrArg Subtype.val (hs z.1)).trans h.symm) z.2
  refine ⟨F, ?_, hv⟩
  apply (hr.prodMap (IsOpenQuotientMap.id (X := unitInterval))).continuous_comp_iff.mp
  have he : F ∘ Prod.map r (id : unitInterval → unitInterval) =
      fun z : V × unitInterval => H (z.1.1,z.2) := by
    funext z
    exact hv (r z.1,z.2) z.1 z.1.2 rfl
  rw [he]
  exact hH.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun z => z.1.2)

end GrossCrossings.Directional.LensGluing30
