import GrossCrossings.Directional.LensAdjust39
import GrossCrossings.Directional.LensCapped39
import GrossCrossings.Directional.LensDescent39
import GrossCrossings.Directional.LensTrio39
import GrossCrossings.Directional.LensSpread39
import GrossCrossings.Directional.LensMask39
import GrossCrossings.Directional.LensSumPath39
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Choose

/-! Simultaneous separation of three equivariant sphere sections.
The three indices are perturbed independently even for repeated classes. -/

namespace GrossCrossings.Directional.LensTriple39

open LensSphere31 LensPoleClass38 LensTilt37

variable {p q n : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

private theorem initial (hc : IsClosed Z) (s : Fin 3 → Sections p q n Z hs) :
    ∃ f : Fin 3 → Space q × ℝ → E n, (∀ i, ContDiff ℝ 1 (f i)) ∧
      (∀ i, correct p (f i)) ∧ ∀ i (z : Z), dist (atTime (f i) (z.val,0)) ((s i).val z).1 < 1/4 := by
  choose f hf he hd using fun i =>
    LensSpread39.approx_lt hc (fun _ => s i) continuous_const (ε := 1/4) (by norm_num)
  exact ⟨f,hf,he,fun i z => hd i z 0⟩

private theorem lower (s : Sections p q n Z hs) (z : Z)
    (h : (s.val z).2 ≠ 1) : (s.val z).2 < 1 := by
  apply lt_of_le_of_ne _ h
  nlinarith [s.property.1 z, sq_nonneg ‖(s.val z).1‖]

private theorem threshold (hc : IsClosed Z) (s : Fin 3 → Sections p q n Z hs)
    (sep : ∀ i j, i ≠ j → ∀ z, ((s i).val z).2 < 1 ∨ ((s j).val z).2 < 1) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      (∀ z, ((s 0).val z).2 ≤ a ∨ ((s 1).val z).2 ≤ a) ∧
      (∀ z, ((s 0).val z).2 ≤ a ∨ ((s 2).val z).2 ≤ a) ∧
       ∀ z, ((s 1).val z).2 ≤ a ∨ ((s 2).val z).2 ≤ a := by
  let : CompactSpace ↥Z := isCompact_iff_compactSpace.mp hc.isCompact
  have h i := (s i).val.continuous.snd
  have hgap := LensMask39.gap (((h 0).min (h 1)).max
    (((h 0).min (h 2)).max ((h 1).min (h 2)))) (fun z =>
      max_lt (min_lt_iff.mpr (sep 0 1 (by decide) z))
        (max_lt (min_lt_iff.mpr (sep 0 2 (by decide) z))
          (min_lt_iff.mpr (sep 1 2 (by decide) z))))
  obtain ⟨a,ha,ha',hb⟩ := hgap
  refine ⟨a,ha,ha',fun z => ?_,fun z => ?_,fun z => ?_⟩
  · exact min_le_iff.mp (max_le_iff.mp (hb z)).1
  · exact min_le_iff.mp (max_le_iff.mp (max_le_iff.mp (hb z)).2).1
  · exact min_le_iff.mp (max_le_iff.mp (max_le_iff.mp (hb z)).2).2

private theorem separate (hc : IsClosed Z) (hq : q < n) (s : Fin 3 → Sections p q n Z hs) :
    ∃ u : Fin 3 → Sections p q n Z hs,
      (∀ i, ZerothHomotopy.mk (u i) = ZerothHomotopy.mk (s i)) ∧
      ∀ i j, i ≠ j → ∀ z, ((u i).val z).2 < 1 ∨ ((u j).val z).2 < 1 := by
  obtain ⟨f,hf,ef,df⟩ := initial hc s
  obtain ⟨F,hF,eF,dF,hsep⟩ := LensTrio39.perturb hq f hf ef (ε := 1/4) (by norm_num)
  let V (i : Fin 3) (z : Z) := atTime (F i) (z.val,0)
  have hv (i : Fin 3) : Continuous (V i) :=
    (evaluation (hF i).continuous).comp (continuous_subtype_val.prodMk continuous_const)
  have he (i : Fin 3) (a b : C p) (x y : S q) (h : (x,y) ∈ Z) :
      V i ⟨(a • x,b • y),hs a b x y h⟩ = ((a⁻¹*b).val : ℂ) • V i ⟨(x,y),h⟩ :=
    eF i a b x y 0
  have hd (i : Fin 3) (z : Z) : dist (V i z) ((s i).val z).1 < 1/2 := by
    calc
      _ ≤ dist (V i z) (atTime (f i) (z.val,0)) +
          dist (atTime (f i) (z.val,0)) ((s i).val z).1 := dist_triangle _ _ _
      _ < 1/4 + 1/4 := add_lt_add (dF i (z.val,0)) (df i z)
      _ = 1/2 := by norm_num
  let u i := LensAdjust39.adjust (s i) (V i) (hv i) (he i) (hd i)
  refine ⟨u,fun i => LensAdjust39.adjust_class (s i) (V i) (hv i) (he i) (hd i),?_⟩
  have hlow (i : Fin 3) (z : Z) (h : V i z ≠ 0) : ((u i).val z).2 < 1 :=
    lower (u i) z fun hz => h (LensAdjust39.height_one (s i) (V i) (hv i) (he i) (hd i) z hz).1
  intro i j hij z
  exact (hsep i j hij (z.val,0)).imp (hlow i z) (hlow j z)

/-- Three classes, possibly repeated, have pairwise apart representatives.
One cap height works for all three pairs on the compact base. -/
theorem triple (hc : IsClosed Z) (hq : q < n) : LensDescent39.Triple n hs := by
  intro f g h
  let s : Fin 3 → Sections p q n Z hs := ![f,g,h]
  obtain ⟨u,hu,sep⟩ := separate hc hq s
  obtain ⟨a,ha,ha',h01,h02,h12⟩ := threshold hc u sep
  let c i := LensCapped39.capped ha ha' (u i)
  have he (i : Fin 3) : ZerothHomotopy.mk (c i) = ZerothHomotopy.mk (s i) :=
    (LensSumPath39.capped_class ha ha' (u i)).trans (hu i)
  exact ⟨c 0,c 1,c 2,he 0,he 1,he 2,
    LensCapped39.apart_of_height ha ha' h01,
    LensCapped39.apart_of_height ha ha' h02,
    LensCapped39.apart_of_height ha ha' h12⟩

#print axioms triple

end GrossCrossings.Directional.LensTriple39
