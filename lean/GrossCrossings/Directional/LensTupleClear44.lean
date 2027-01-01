import GrossCrossings.Directional.LensTupleDomain44
import GrossCrossings.Directional.LensThinAtlas44
import GrossCrossings.Directional.LensThinLabels44
import GrossCrossings.Directional.LensTupleAction44
import GrossCrossings.Directional.LensClearInv43

/-! # Invariant separation of the horizontal parts of a finite tuple

The two cyclic actions on the base are symmetries of the approximation.
The action of the label group only changes the label, and no two distinct
labels have vanishing horizontal parts at the same base point and time.
-/

noncomputable section
namespace GrossCrossings.Directional.LensTupleClear44

open LensSphere31 LensTupleDomain44 LensTupleAction44
open LensTupleAtlas44 (tag tag_ne tag_self)
open LensProductDomain43 (B right)
open scoped LensProductDomain43

attribute [local instance] labelAction labelSMul continuous_label

variable {L : Type*} {p N k n : ℕ}

theorem tag_injective : Function.Injective (tag (L := L)) := by
  intro i j h
  by_contra hne
  have hz : tag j i = 0 := tag_ne hne
  rw [← h, tag_self] at hz
  exact one_ne_zero hz

variable [Fintype (C p)]
    [Group L] [Fintype L] [TopologicalSpace L] [DiscreteTopology L]

theorem clear (hd : k + 1 < 4 * n)
    (F : Z p N k L → E n × ℝ) (hc : Continuous F)
    (hL : ∀ (a : C p) x l t, F ((a • x,l),t) = F ((x,l),t))
    (hR : ∀ (b : C p) x l t, F ((right b x,l),t) = F ((x,l),t)) :
    ∃ a : Z p N k L → E n, Continuous a ∧
      (∀ z, dist (a z) (F z).1 < 1 / 2) ∧
      (∀ g : L, g ≠ 1 → ∀ (z : B p N k × L) t, a (z,t) ≠ 0 ∨ a (g • z,t) ≠ 0) ∧
      (∀ (u : C p) x l t, a ((u • x,l),t) = a ((x,l),t)) ∧
      ∀ (v : C p) x l t, a ((right v x,l),t) = a ((x,l),t) := by
  let _ := action p N k L
  let _ := ambientAction p N L
  obtain ⟨I, hI, K, g, hK, hg, hcover⟩ := LensThinAtlas44.atlas p N k
  obtain ⟨J, hJ, D, hβ, cover⟩ := LensThinLabels44.exists_atlas L I K g hK hg hcover
  have hdim : Module.finrank ℝ (LensThinAtlas44.U k) < 2 * Module.finrank ℝ (E n) := by
    simp only [LensThinAtlas44.finrank_U, E, finrank_real_of_complex, finrank_euclideanSpace_fin]
    omega
  have hF (a : C p × C p) (z : Z p N k L) : (F (a • z)).1 = (F z).1 := by
    obtain ⟨⟨x,l⟩,t⟩ := z
    exact congrArg Prod.fst ((hR a.2 (a.1 • x) l t).trans (hL a.1 x l t))
  obtain ⟨h, hh, hnear, hinv, hclear⟩ :=
    LensClearInv43.approx (emb tag) (closed_emb tag tag_injective)
      (fun z => (F z).1) hc.fst D hdim (smooth_smul L)
      (emb_equivariant tag) hF (fun i a w => hβ i (turn a w).1 w.1 w.2)
      (by norm_num : (0 : ℝ) < 1 / 2)
  let a (z : Z p N k L) := h (emb tag z)
  have both (u v : C p) (x : B p N k) (l : L) (t : unitInterval) :
      a ((right v (u • x),l),t) = a ((x,l),t) :=
    (congrArg h (emb_equivariant tag (u,v) ((x,l),t))).trans
      (hinv (u,v) (emb tag ((x,l),t)))
  refine ⟨a, hh.continuous.comp (continuous_emb tag), hnear, ?_, ?_, ?_⟩
  · rintro g hg ⟨x,l⟩ t
    have hne : l ≠ g * l := fun e => hg (mul_right_cancel (e.symm.trans (one_mul l).symm))
    obtain ⟨i, y, hy, h₀, h₁⟩ := cover x t l (g*l) hne
    have hs := hclear i y hy
    rw [h₀, h₁] at hs
    exact hs
  · intro u x l t
    have hr : right 1 (u • x) = u • x :=
      Subtype.ext (Prod.ext rfl (LensJoinAction41.act_one _))
    simpa only [hr] using both u 1 x l t
  · intro v x l t
    simpa only [one_smul] using both 1 v x l t

#print axioms tag_injective
#print axioms clear

end GrossCrossings.Directional.LensTupleClear44
