import GrossCrossings.Directional.LensPrimary46Select
import GrossCrossings.Directional.LensRay46Scalar

/-! # The representatives of a layer and their local comparison

A common frame for each cardinality is enough. The canonical term has a
slot fixed by the second action and hence is killed by p. Every other
term has its class by a chain of relative one-slot replacements.
-/

noncomputable section

namespace GrossCrossings.Directional.LensPrimary46

open LensSphere31 LensProductDomain43 LensJoinDim41 LensPrimarySwap43
open LensMixed44 LensBased44 LensAddition44 LensFactor45 LensRay46Frame
open Filter Topology

variable {p N n : ℕ} [Fintype (C p)]

abbrev Primary (p N n : ℕ) [Fintype (C p)] := Rep p N (2*n) n (2*n-2)

def Phases (p N n : ℕ) [Fintype (C p)] : Prop :=
  ∀ A : Finset (Fin n), ∃ U : Frame (lower p N (2*n) (2*n-2)) n,
    Continuous (fun z : ↥((lower p N (2*n) (2*n-2))ᶜ : Set (B p N (2*n))) × E n =>
      U z.1 z.2) ∧
    (∀ g : C p, Cancels U (fun x => g • x)
      (fun i => if i ∈ A then ((χ true g).val : ℂ) else 1)) ∧
    ∀ g : C p, Cancels U (right g) (fun i => if i ∈ A then 1 else ((χ false g).val : ℂ))

theorem Layer.north_iff {k s : ℕ} {A : Finset (Fin n)} (D : Layer p N k n s A)
    {f : Fin n → Fin n} (hf : Distinct A f) (x : B p N k) :
    (D.term f hf).val x = (0,1) ↔ D.vec f x = 0 := by
  change scalar _ _ _ _ _ = _ ↔ _
  by_cases hx : x ∈ lower p N k s
  · rw [scalar_mem hx]
    exact iff_of_false (by norm_num) (D.avoids f hf x hx)
  rw [scalar_out hx, LensFactor45.north_iff (D.hp x)
    (fun h => (hx ((D.hz x).mp h)).elim), map_eq_zero_iff _ (D.U ⟨x,hx⟩).injective]
  exact ⟨fun h => congrArg WithLp.ofLp h,fun h => by rw [h]; rfl⟩

theorem Layer.horizontal {k s : ℕ} {A : Finset (Fin n)} (D : Layer p N k n s A)
    {f : Fin n → Fin n} (hf : Distinct A f) {x : B p N k} (hx : D.vec f x = 0) :
    Horizontal (D.term f hf) x (D.vec f) := by
  have hρ : 0 < D.ρ x := lt_of_le_of_ne (D.hp x)
    (fun he => D.avoids f hf x ((D.hz x).mp he.symm) hx)
  exact Horizontal.of_scalar (.of_eq rfl) D.hU D.hr D.hz hρ

variable (a : ListData p N n true) (b : ListData p N n false)

def IsProduct (z : Primary p N n) : Prop :=
  (∀ x, z.val x = (0,1) ↔ product a b x = 0) ∧
  ∀ x, product a b x = 0 → Horizontal z x (product a b)

def Piece (z : Primary p N n) (I : Finset (Fin n)) (u : Primary p N n) : Prop :=
  (∀ x, u.val x = (0,1) ↔ stratum a b I x) ∧
  ∀ x, stratum a b I x → FramePair z u x

theorem piece_of_horizontal {z u : Primary p N n} (hz : IsProduct a b z)
    {A I : Finset (Fin n)} {f : Fin n → Fin n} (hf : Function.Bijective f)
    (ha : ∀ i, i ∈ A ↔ f i ∈ I)
    (hn : ∀ x, u.val x = (0,1) ↔ (fun i => select a b A x i (f i)) = 0)
    (hu : ∀ x, (fun i => select a b A x i (f i)) = 0 →
      Horizontal u x (fun y i => select a b A y i (f i))) :
    Piece a b z I u := by
  refine ⟨fun x => (hn x).trans (select_zero a b hf.2 ha x),?_⟩
  intro x hx
  have h₁ := hz.2 x ((product_zero a b x).mpr ⟨I,hx⟩)
  have h₂ := hu x ((select_zero a b hf.2 ha x).mpr hx)
  exact FramePair.of_horizontal (c := complement a b A f) h₁ h₂ f hf
    (fun i => (continuous_apply i).comp (continuous_complement a b A f))
    (complement_ne a b ha hx)
    (Eventually.of_forall fun y i => product_eq a b A f y i)

theorem layer (hn : 0 < n) (hP : Phases p N n) (A : Finset (Fin n)) :
    ∃ D : Layer p N (2*n) n (2*n-2) A, D.v = select a b A ∧
      ∀ i ∈ A, ∀ g, D.χR g i = 1 := by
  obtain ⟨U,hU,hL,hR⟩ := hP A
  refine ⟨{
    hsk := by omega
    v := select a b A
    cont := continuous_select a b A
    ρ := weight (2*n-2)
    hr := continuous_weight _
    hp := weight_nonneg _
    hz := weight_zero _
    U := U
    hU := hU
    χL := fun g i => if i ∈ A then ((χ true g).val : ℂ) else 1
    χR := fun g i => if i ∈ A then 1 else ((χ false g).val : ℂ)
    hrL := weight_left _
    hrR := weight_right _
    haL := ?_
    haR := ?_
    hUL := hL
    hUR := hR
    hne := fun _ hf => select_nonzero a b hf
    hfin := fun _ hf => select_finite a b hf },rfl,?_⟩
  · intro g x i j
    by_cases hi : i ∈ A <;> simp [select,hi,a.equiv]
  · intro g x i j
    by_cases hi : i ∈ A <;> simp [select,hi,b.equiv]
  · intro i hi g
    exact if_pos hi

theorem mixed_layer [NeZero p] {z : Primary p N n} (hz : IsProduct a b z)
    (hP : Phases p N n) (hd : 2*n+3 < 4*n) (j : ℕ) (hj : 0 < j) (hjn : j < n) :
    letI := addition p N (2*n) n (2*n-2) (by omega)
    ∃ u : Primary p N n, p • cls u = 0 ∧
      ∀ I : Finset (Fin n), I.card = j → ∃ v : Primary p N n, Piece a b z I v ∧ cls v = cls u := by
  obtain ⟨A,_,hA⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := j) (by simpa using hjn.le)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (hA.symm ▸ hj)
  obtain ⟨D,hv,hχ⟩ := layer a b (by omega) hP A
  refine ⟨D.term id (id_distinct A),D.torsion hd (hχ i hi),?_⟩
  intro I hI
  obtain ⟨f,hf,ha,hr⟩ := match_lists A I (hA.trans hI.symm)
  have he : Distinct A f := by simpa only [restore_empty] using hr ∅
  have hv' : D.vec f = fun y i => select a b A y i (f i) := by
    funext y i
    change D.v y i (f i) = _
    rw [hv]
  refine ⟨D.term f he,piece_of_horizontal a b hz hf ha ?_ ?_,cls_eq_iff.mpr (D.aligned f he hr)⟩
  · intro x
    exact (D.north_iff he x).trans (iff_of_eq (congrArg (fun v => v x = 0) hv'))
  · intro x hx
    change (fun y i => select a b A y i (f i)) x = 0 at hx
    rw [← hv'] at hx ⊢
    exact D.horizontal he hx

#print axioms piece_of_horizontal
#print axioms layer
#print axioms mixed_layer

end GrossCrossings.Directional.LensPrimary46
