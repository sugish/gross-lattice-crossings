import GrossCrossings.Directional.LensChart45
import GrossCrossings.Directional.LensJoinPole41

/-! # Removing the frame from the endpoint of the pole homotopy

The inverse frame is only needed off the lower skeleton. The endpoint
is already south there and on the next layer, so pasting the inverse
produces an invariant representative with the extra vanishing layer.
-/

noncomputable section
namespace GrossCrossings.Directional.LensUntwist45

open LensSphere31 LensJoinModel41 LensJoinAction41 LensProductDomain43
open LensBased44 LensBridge45 LensFramePaste42 LensChart45

variable {p N m n : ℕ} [NeZero p] [Fintype (C p)]

/-- Untwisting the endpoint uses the same chart that witnesses the pole condition. -/
theorem untwist (U : ↥(band p N m n) → (E n ≃ E n))
    (hU : Continuous (fun z : ↥(band p N m n) × E n => U z.1 z.2))
    (hu : ∀ x v, ‖U x v‖ = ‖v‖)
    (he : ∀ (a b : C p) (x y : ↥(band p N m n)), MovesBy a b (raw x.val) (raw y.val) →
      ∀ v, U y v = ((a⁻¹*b).val : ℂ) • U x v)
    (hI : Continuous (fun z : ↥(band p N m n) × E n => (U z.1).symm z.2))
    (hn : 0 < n) : ∃ z, Low z ∧ Pole (chart U hU hu he) z := by
  obtain ⟨H,hH,heq,hunit,hzero,O,_,hsub,hend⟩ := LensJoinPole41.pole p N hn
  let D := chart U hU hu he
  have hval : ∀ (x : ↥(band p N m n)) (v : E n × ℝ), D.V x.val v = (U x v.1,v.2) :=
    chart_val U hU hu he
  let A : Set (B p N m) := {x | ht (raw x) ≤ 2*n-2}
  let f := fun x : B p N m => H (raw x,1)
  let W := fun (x : ↥(Aᶜ : Set (B p N m))) v => (U x).symm v
  let g := paste (A := A) f W
  have hc : Continuous (raw (p := p) (N := N) (m := m)) :=
    (continuous_subtype_val.comp continuous_subtype_val.fst).prodMk
      (continuous_subtype_val.comp continuous_subtype_val.snd)
  have hclosed : IsClosed A := LensJoinSublevel41.isClosed_add_dim_le hc.fst hc.snd (2*n-2)
  have hf : Continuous f := hH.comp (hc.prodMk continuous_const)
  have hs : ∀ x, ht (raw x) < 2*n → f x = (0,-1) := by
    intro x hx
    exact hend _ (hsub ⟨(LensBridge45.mem x).1,by omega⟩)
  have hA : ∀ x ∈ A, f x = (0,-1) := by
    intro x hx
    change ht (raw x) ≤ 2*n-2 at hx
    exact hs x (by omega)
  have hw : ∀ x v, ‖W x v‖ = ‖v‖ := by
    intro x v
    exact (hu x ((U x).symm v)).symm.trans (congrArg norm ((U x).apply_symm_apply v))
  have endpoint : ∀ x, f x = D.V x (g x) := by
    intro x
    by_cases hx : x ∈ A
    · rw [show g x = (0,-1) from paste_of_mem f W hx, D.south, hA x hx]
    · rw [hval ⟨x,hx⟩,show g x = _ from paste_of_notMem f W hx]
      exact Prod.ext ((U ⟨x,hx⟩).apply_symm_apply _).symm rfl
  have inv : ∀ (a b : C p) (x y : B p N m), MovesBy a b (raw x) (raw y) → g y = g x := by
    intro a b x y h
    have hmem : y ∈ A ↔ x ∈ A := by
      change ht (raw y) ≤ 2*n-2 ↔ ht (raw x) ≤ 2*n-2
      rw [h.ht_eq]
    by_cases hx : x ∈ A
    · exact (paste_of_mem f W (hmem.mpr hx)).trans (paste_of_mem f W hx).symm
    · have hy : y ∉ A := mt hmem.mp hx
      have hv : D.V y (g y) = D.V y (g x) := by
        rw [← endpoint y, D.equiv a b x y h (g x) (fun h' => (hx h').elim), ← endpoint x]
        exact heq a b _ _ h 1
      rw [hval ⟨y,hy⟩,hval ⟨y,hy⟩] at hv
      have hsnd := congrArg Prod.snd hv
      exact Prod.ext ((U ⟨y,hy⟩).injective (congrArg Prod.fst hv)) hsnd
  have south : ∀ x, ht (raw x) < 2*n → g x = (0,-1) :=
    fun x hx => (south_iff f W hA hw x).mpr (hs x hx)
  let z : Rep p N m n (2*n-2) := {
    val := g
    cont := continuous_paste f W hA hw hclosed hf hI
    unit := fun x => (normSq_paste f W hA hw x).trans (hunit _ _)
    left := fun a x => inv a 1 x (a • x)
      ⟨act_apply a x.val.1,fun i g => congrArg (x.val.2.val i) (one_mul g)⟩
    rightInv := fun a x => inv 1 a x (right a x)
      ⟨fun i g => congrArg (x.val.1.val i) (one_mul g),act_apply a x.val.2⟩
    low := by
      intro x hx
      change ht (raw x) ≤ 2*n-2 at hx
      exact south x (by omega) }
  exact ⟨z,south,H,hH.continuousOn,fun a b u v t _ h => heq a b u v h t,
    fun u _ => hunit u,fun u _ => hzero u,endpoint⟩

#print axioms untwist

end GrossCrossings.Directional.LensUntwist45
