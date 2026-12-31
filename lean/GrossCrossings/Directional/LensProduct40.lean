import GrossCrossings.Directional.LensDescent39
import GrossCrossings.Directional.LensNormalize39
import GrossCrossings.Directional.LensSmash40
import GrossCrossings.Directional.LensPermute40

/-! # Finite products of equivariant sections

Work on compact subsets for the compact-open topology. No closedness or
local compactness hypothesis on the original invariant set is needed.
-/

noncomputable section

namespace GrossCrossings.Directional.LensProduct40

open LensSphere31 LensPoleClass38 LensWedge39 LensNormalize39 LensDescent39

variable {p q n t : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

universe u

private theorem continuous_pointwise {m : ℕ}
    (op : (Fin t → E n × ℝ) → E m × ℝ)
    (G : (Fin t → Sections p q n Z hs) → Sections p q m Z hs)
    (hG : ∀ s z, (G s).val z = op (fun i => (s i).val z))
    {X : Type u} [TopologicalSpace X] {F : X → Fin t → Sections p q n Z hs}
    (hF : ∀ i, Continuous fun x => F x i)
    (hop : ∀ {Y : Type u} [TopologicalSpace Y] {f : Y → Fin t → E n × ℝ},
      Continuous f → (∀ y i, normSq (f y i) = 1) → Continuous (fun y => op (f y))) :
    Continuous fun x => G (F x) := by
  suffices h : Continuous (fun x => (G (F x)).val) from h.subtype_mk _
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, ContinuousMap.tendsto_compactOpen_iff_forall]
  intro K hK
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  suffices h : Continuous (fun x => (G (F x)).val.restrict K) from h.continuousAt
  apply ContinuousMap.continuous_of_continuous_uncurry
  let u : X × ↥K → Fin t → E n × ℝ := fun z i => (F z.1 i).val z.2.val
  have hu : Continuous u := by
    apply continuous_pi
    intro i
    have c : Continuous (fun x => (F x i).val.restrict K) :=
      (ContinuousMap.continuous_restrict K).comp (continuous_subtype_val.comp (hF i))
    exact (c.comp continuous_fst).eval continuous_snd
  change Continuous fun z : X × ↥K => (G (F z.1)).val z.2.val
  simp only [hG]
  exact hop hu (fun z i => (F z.1 i).property.1 z.2.val)

private theorem classes {m : ℕ}
    (G : (Fin t → Sections p q n Z hs) → Sections p q m Z hs)
    (hG : Continuous G) {s s' : Fin t → Sections p q n Z hs}
    (hc : ∀ i, mk (s i) = mk (s' i)) : mk (G s) = mk (G s') := by
  have hj : ∀ i, Joined (s i) (s' i) :=
    fun i => Quotient.exact (s := pathSetoid (Sections p q n Z hs)) (hc i)
  let γ : Path (G s) (G s') := {
    toFun := fun u => G (fun i => (hj i).somePath u)
    continuous_toFun := hG.comp (continuous_pi fun i => (hj i).somePath.continuous)
    source' := congrArg G (funext fun i => (hj i).somePath.source)
    target' := congrArg G (funext fun i => (hj i).somePath.target)
  }
  exact ZerothHomotopy.sound γ

/-- Take the smash of all slots at the same point of the invariant set. -/
def product (s : Fin t → Sections p q n Z hs) : Sections p q (t*n) Z hs := by
  let f (z : Z) (i : Fin t) := (s i).val z
  have hf : Continuous f := continuous_pi fun i => (s i).val.continuous
  have hu (z : Z) (i : Fin t) : normSq (f z i) = 1 := (s i).property.1 z
  refine ⟨⟨fun z => LensSmash40.smash (f z), LensSmash40.continuous_smash hf hu⟩,
    fun z => LensSmash40.sphere (hu z), ?_⟩
  intro a b x y h
  have he : f ⟨(a • x,b • y),hs a b x y h⟩ =
      fun i => (((a⁻¹*b).val : ℂ) • (f ⟨(x,y),h⟩ i).1, (f ⟨(x,y),h⟩ i).2) :=
    funext fun i => (s i).property.2 a b x y h
  exact (congrArg LensSmash40.smash he).trans (LensSmash40.equiv (a⁻¹*b) (f ⟨(x,y),h⟩))

theorem product_apply (s : Fin t → Sections p q n Z hs) (z : Z) :
    (product s).val z = LensSmash40.smash (fun i => (s i).val z) := rfl

theorem product_congr_at {s s' : Fin t → Sections p q n Z hs} (z : Z)
    (h : ∀ i, (s i).val z = (s' i).val z) : (product s).val z = (product s').val z :=
  congrArg LensSmash40.smash (funext h)

theorem product_north (t n : ℕ)
    (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z) :
    product (fun _ : Fin t => pole n hs 1 (by simp)) = pole (t*n) hs 1 (by simp) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  rw [product_apply]
  exact LensSmash40.north (fun _ => rfl)

theorem product_south_at (s : Fin t → Sections p q n Z hs) (z : Z) (i : Fin t)
    (hi : (s i).val z = (0,-1)) : (product s).val z = (0,-1) :=
  LensSmash40.south (x := fun j => (s j).val z) (fun j => (s j).property.1 z) i hi

/-- The absorbing slot may vary from point to point. -/
theorem product_south (s : Fin t → Sections p q n Z hs)
    (h : ∀ z, ∃ i, (s i).val z = (0,-1)) : product s = southPole (t*n) hs := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  obtain ⟨i, hi⟩ := h z
  exact product_south_at s z i hi

theorem continuous_product {X : Type*} [TopologicalSpace X]
    {F : X → Fin t → Sections p q n Z hs} (hF : ∀ i, Continuous fun x => F x i) :
    Continuous fun x => product (F x) :=
  continuous_pointwise LensSmash40.smash product product_apply hF
    (fun hf hu => LensSmash40.continuous_smash hf hu)

theorem class_eq {s s' : Fin t → Sections p q n Z hs}
    (hc : ∀ i, mk (s i) = mk (s' i)) : mk (product s) = mk (product s') :=
  classes product (continuous_product (F := id) (fun i => continuous_apply i)) hc

/-- A permutation of the slots permutes complex coordinate blocks and
leaves the real coordinate unchanged, hence preserves the path component. -/
theorem class_eq_permute (s : Fin t → Sections p q n Z hs) (σ : Equiv.Perm (Fin t)) :
    mk (product (s ∘ σ)) = mk (product s) := by
  have h (z : Z) : (product (s ∘ σ)).val z =
      (LensFlatten40.perm n σ ((product s).val z).1, ((product s).val z).2) :=
    LensSmash40.permute σ (fun i => (s i).val z)
  apply LensPermute40.class_eq_of_coords (product (s ∘ σ)) (product s) (LensFlatten40.indexPerm n σ)
  · intro z i
    rw [h]
    exact LensFlatten40.perm_apply σ _ i
  · intro z
    rw [h]

#print axioms product
#print axioms product_north
#print axioms product_south
#print axioms continuous_product
#print axioms class_eq
#print axioms class_eq_permute

end GrossCrossings.Directional.LensProduct40
