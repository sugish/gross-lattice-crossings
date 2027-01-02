import GrossCrossings.Directional.LensConeMove59
import GrossCrossings.Directional.LensConeFiber59
import GrossCrossings.Directional.LensConeNorm59

/-!
# Extending a section to the pair of radial disks

Both radii may vanish. At the corner (1,1) the section has norm one,
whereas on either zero axis it lands in the zero section. This proves
the extension step for the indicated quotient spaces. No cohomology
or characteristic class is used.
-/

noncomputable section
namespace GrossCrossings.Directional.LensCone59
open LensSphere31

variable {p n K : ℕ} [NeZero p]

def graph {F : S n × S n → S K}
    (he : ∀ (a b : C p) x y, F (a • x, b • y) = (a*b) • F (x,y)) :
    Disk p n → Total p n K :=
  Quot.lift (fun z => Quot.mk (fiberRel p) (z, cone F z)) (by
    rintro z z' ⟨a,b,h⟩
    apply Quot.sound
    exact ⟨a,b,h,cone_move he h⟩)

theorem continuous_graph {F : S n × S n → S K} (hc : Continuous F)
    (he : ∀ (a b : C p) x y, F (a • x, b • y) = (a*b) • F (x,y)) :
    Continuous (graph he) := by
  unfold graph
  apply continuous_quot_lift
  exact continuous_quot_mk.comp (continuous_id.prodMk (continuous_cone hc))

theorem graph_section {F : S n × S n → S K}
    (he : ∀ (a b : C p) x y, F (a • x, b • y) = (a*b) • F (x,y))
    (t : Disk p n) : projection p n K (graph he t) = t := by
  induction t using Quot.inductionOn
  rfl

def Extended (p n K : ℕ) [NeZero p] : Prop :=
  ∃ s : Disk p n → Total p n K, Continuous s ∧
    (∀ t, projection p n K (s t) = t) ∧
    (∀ z : Dom n, size p n K (s (Quot.mk (baseRel p) z)) = z.1.val * z.2.1.val) ∧
    ∃ F : S n × S n → S K, Continuous F ∧
      (∀ (a b : C p) x y, F (a • x,b • y) = (a*b) • F (x,y)) ∧
      ∀ x y : S n, s (Quot.mk (baseRel p) (1,1,x,y)) =
        Quot.mk (fiberRel p) ((1,1,x,y), (F (x,y)).val)

theorem of_axial (h : LensPlanner52.Axial p n K) : Extended p n K := by
  obtain ⟨F,_,hc,_,he,_⟩ := h
  refine ⟨graph he,continuous_graph hc he,graph_section he,
    fun z => norm_cone F z, F,hc,he,?_⟩
  intro x y
  change Quot.mk (fiberRel p) ((1,1,x,y), cone F (1,1,x,y)) = _
  rw [cone_one]

theorem of_section (h : LensSection36.HasSection p n K) : Extended p n K :=
  of_axial (LensPlanner52.axial_of_difference (LensSection36.from_section h))

theorem on_corner (h : Extended p n K) :
    ∃ s : Disk p n → Total p n K, Continuous s ∧
      (∀ t, projection p n K (s t) = t) ∧
      ∀ x y : S n, size p n K (s (Quot.mk (baseRel p) (1,1,x,y))) = 1 := by
  obtain ⟨s,hc,hs,hn,_⟩ := h
  refine ⟨s,hc,hs,fun x y => ?_⟩
  rw [hn]
  exact one_mul (1 : ℝ)

#print axioms graph_section
#print axioms of_section
#print axioms on_corner

end GrossCrossings.Directional.LensCone59
