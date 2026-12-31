import GrossCrossings.Directional.LensCap39
import GrossCrossings.Directional.LensWedge39

/-!
# Applying a fixed cap to equivariant sections

Postcomposition acts continuously on the section space. A height bound
on one member of a pair at each point suffices to separate the supports.
-/

noncomputable section

namespace GrossCrossings.Directional.LensCapped39

open LensSphere31 LensPoleClass38 LensWedge39 LensCap39

variable {p q n : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}
  {a : ℝ} (ha : 0 < a) (ha' : a < 1)

/-- Postcompose with the cap of height `a`. -/
def capped (f : Sections p q n Z hs) : Sections p q n Z hs := by
  refine ⟨ContinuousMap.comp ⟨cap a, continuous_cap n a⟩ f.val, ?_, ?_⟩
  · exact fun z => sphere ha ha' (f.val z) (f.property.1 z)
  · intro u v x y h
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, f.property.2 u v x y h]
    exact equiv a _ _

theorem capped_apply (f : Sections p q n Z hs) (z : Z) :
    (capped ha ha' f).val z = cap a (f.val z) := rfl

theorem continuous_capped :
    Continuous (capped (n := n) (hs := hs) ha ha') := by
  have h : Continuous (fun f : Sections p q n Z hs => (capped ha ha' f).val) :=
    (ContinuousMap.continuous_postcomp
      (⟨cap a, continuous_cap n a⟩ : ContinuousMap (E n × ℝ) (E n × ℝ))).comp
        continuous_subtype_val
  exact h.subtype_mk _

theorem continuous_family {U : Type*} [TopologicalSpace U] {s : U → Sections p q n Z hs}
    (h : Continuous s) : Continuous (fun t => capped ha ha' (s t)) :=
  (continuous_capped ha ha').comp h

theorem apart_of_height {f g : Sections p q n Z hs}
    (h : ∀ z, (f.val z).2 ≤ a ∨ (g.val z).2 ≤ a) :
    apart (capped ha ha' f) (capped ha ha' g) := by
  intro z
  exact (h z).imp (LensCap39.south _) (LensCap39.south _)

theorem apart_capped {f g : Sections p q n Z hs} (h : apart f g) :
    apart (capped ha ha' f) (capped ha ha' g) := by
  apply apart_of_height
  intro z
  have hl : (-1 : ℝ) ≤ a := (neg_nonpos.mpr zero_le_one).trans ha.le
  rcases h z with hf | hg
  · exact Or.inl (hf.symm ▸ hl : (f.val z).2 ≤ a)
  · exact Or.inr (hg.symm ▸ hl : (g.val z).2 ≤ a)

private theorem add_poles (u : E n × ℝ) : u + (0, -1) + (0, 1) = u := by
  apply Prod.ext <;> simp

theorem fold_capped (f g : Sections p q n Z hs) (h : apart f g) :
    fold _ _ (apart_capped ha ha' h) = capped ha ha' (fold f g h) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  have hp : cap a ((0 : E n), -1) = (0, -1) :=
    LensCap39.south _ ((neg_nonpos.mpr zero_le_one).trans ha.le)
  simp only [fold_apply, capped_apply]
  rcases h z with hf | hg
  · rw [hf, hp, add_comm (0, -1), add_comm (0, -1), add_poles, add_poles]
  · rw [hg, hp, add_poles, add_poles]

#print axioms capped
#print axioms continuous_capped
#print axioms continuous_family
#print axioms apart_of_height
#print axioms apart_capped
#print axioms fold_capped

end GrossCrossings.Directional.LensCapped39
