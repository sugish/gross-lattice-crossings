import GrossCrossings.Directional.LensSphere31
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.CompactOpen

/-! The pole classes in the actual space of equivariant sections, with
the topology induced by compact-open convergence. -/

noncomputable section

namespace GrossCrossings.Directional.LensPoleClass38

open LensSphere31

/-- Sections of the unit sphere of the difference representation with one
trivial real coordinate, written on the lifted invariant subset. -/
abbrev Sections (p q n : ℕ) [NeZero p] (Z : Set (S q × S q))
    (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z) :=
  { f : ContinuousMap ↥Z (E n × ℝ) //
    (∀ z, ‖(f z).1‖ ^ 2 + (f z).2 ^ 2 = 1) ∧
    ∀ (a b : C p) x y (h : (x,y) ∈ Z),
      f ⟨(a • x,b • y),hs a b x y h⟩ =
        (((a⁻¹*b).val : ℂ) • (f ⟨(x,y),h⟩).1, (f ⟨(x,y),h⟩).2) }

/-- Path components of the equivariant section space. -/
def Classes (p q n : ℕ) [NeZero p] (Z : Set (S q × S q))
    (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z) :=
  ZerothHomotopy (Sections p q n Z hs)

variable {p q n : ℕ} [NeZero p] {Z : Set (S q × S q)}

def pole (n : ℕ) (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z)
    (s : ℝ) (h : s ^ 2 = 1) : Sections p q n Z hs :=
  ⟨ContinuousMap.const _ (0,s), by simp [h]⟩

def north (n : ℕ) (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z) :
    Classes p q n Z hs :=
  ZerothHomotopy.mk (pole n hs 1 (by simp))

def south (n : ℕ) (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z) :
    Classes p q n Z hs :=
  ZerothHomotopy.mk (pole n hs (-1) (by simp))

/-- Equality of the pole classes gives a jointly continuous local homotopy.
Closedness supplies local compactness for evaluation. -/
theorem path (hc : IsClosed Z)
    (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z)
    (he : north n hs = south n hs) :
    ∃ (V : Z × unitInterval → E n) (H : Z × unitInterval → ℝ),
      Continuous V ∧ Continuous H ∧
      (∀ (a b : C p) x y (h : (x,y) ∈ Z) t,
        V (⟨(a • x,b • y),hs a b x y h⟩,t) = ((a⁻¹*b).val : ℂ) • V (⟨(x,y),h⟩,t)) ∧
      (∀ (a b : C p) x y (h : (x,y) ∈ Z) t,
        H (⟨(a • x,b • y),hs a b x y h⟩,t) = H (⟨(x,y),h⟩,t)) ∧
      (∀ x, H (x,0) = 1) ∧ (∀ x, H (x,1) = -1) ∧ ∀ z, H z = 0 → V z ≠ 0 := by
  have hj : Joined (pole n hs 1 (by simp)) (pole n hs (-1) (by simp)) :=
    Quotient.exact (s := pathSetoid (Sections p q n Z hs)) he
  obtain ⟨γ⟩ := hj
  let : LocallyCompactSpace ↥Z := hc.locallyCompactSpace
  have hγ : Continuous (fun t => (γ t).val) := continuous_subtype_val.comp γ.continuous
  have hF : Continuous (fun z : Z × unitInterval => (γ z.2).val z.1) :=
    (hγ.comp continuous_snd).eval continuous_fst
  refine ⟨_, _, hF.fst, hF.snd, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a b x y h t => congrArg Prod.fst ((γ t).property.2 a b x y h)
  · intro a b x y h t
    have hheight := congrArg Prod.snd ((γ t).property.2 a b x y h)
    exact hheight
  · intro x
    change ((γ 0).val x).2 = 1
    rw [γ.source]
    rfl
  · intro x
    change ((γ 1).val x).2 = -1
    rw [γ.target]
    rfl
  · intro z hh hv
    have hsph := (γ z.2).property.1 z.1
    simp [hh, hv] at hsph

end GrossCrossings.Directional.LensPoleClass38
