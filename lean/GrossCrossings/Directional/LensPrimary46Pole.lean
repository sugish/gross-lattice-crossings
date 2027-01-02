import GrossCrossings.Directional.LensPrimary46Path

/-! # Untwisting the product path in the same coordinates as the pure terms

Keep the linear map underlying the radial normalization. Its inverse
provides exactly the local horizontal description used in the expansion.
-/

noncomputable section

namespace GrossCrossings.Directional.LensPrimary46

open LensSphere31 LensProductDomain43 LensJoinDim41 LensJoinAction41 LensProject41
open LensJoinModel41 LensBridge45 LensNormalize39 LensRadial42 LensFramePaste42
open LensChart45 LensBased44 LensRay46Frame LensRestrictClass44

variable {p N n m c : ℕ} [NeZero p] [Fintype (C p)]

structure BandChart (p N m n : ℕ) [NeZero p] [Fintype (C p)] where
  T : ↥(band p N m n) → E n ≃ₗ[ℂ] E n
  cont : Continuous (fun z : ↥(band p N m n) × E n => T z.1 z.2)
  inv : Continuous (fun z : ↥(band p N m n) × E n => (T z.1).symm z.2)
  equiv : ∀ (g h : C p) (x y : ↥(band p N m n)), MovesBy g h (raw x.val) (raw y.val) →
    ∀ v, T y v = ((g⁻¹*h).val : ℂ) • T x v

theorem bandChart (hn : 0 < n) (hm : m ≤ 2*n+2*c-1)
    (hF : LensChart37.Frame (LensJoinBand41.bandAct p N n c) n) :
    Nonempty (BandChart p N m n) := by
  obtain ⟨T,hu,hi,he,_⟩ := LensRadialFrame42.linear_frame hF
  let row (x : ↥(band p N m n)) : ↥(lowSet p N m) := ⟨raw x.val,mem x.val⟩
  let j (x : ↥(band p N m n)) : LensJoinBand41.Band p N n c :=
    LensFramed42.liftBand hn hm ⟨row x,x.property⟩
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hpair : Continuous (fun z : ↥(band p N m n) × E n => (j z.1,z.2)) :=
    (hj.comp continuous_fst).prodMk continuous_snd
  refine ⟨fun x => T (j x),hu.comp hpair,hi.comp hpair,?_⟩
  intro g h x y hxy v
  have hmove : j y = LensJoinBand41.bandAct p N n c g h (j x) :=
    Subtype.ext (LensJoinBottom41.rows_move g h (row x) (row y) hxy)
  rw [hmove,he]

namespace BandChart

variable (D : BandChart p N m n)

def U (x : ↥(band p N m n)) : E n ≃ E n where
  toFun := radial (D.T x)
  invFun := radial (D.T x).symm
  left_inv := radial_symm (D.T x)
  right_inv := radial_symm (D.T x).symm

theorem continuous_U : Continuous (fun z : ↥(band p N m n) × E n => D.U z.1 z.2) :=
  continuous_radial (T := D.T) D.cont

theorem norm_U (x : ↥(band p N m n)) (v : E n) : ‖D.U x v‖ = ‖v‖ :=
  norm_radial (D.T x) v

theorem equiv_U (g h : C p) (x y : ↥(band p N m n)) (hxy : MovesBy g h (raw x.val) (raw y.val))
    (v : E n) : D.U y v = ((g⁻¹*h).val : ℂ) • D.U x v :=
  radial_smul (norm_scalar (g⁻¹*h)) (D.equiv g h x y hxy) v

def coordinates : Chart p N m n := chart D.U D.continuous_U D.norm_U D.equiv_U

variable (a : ListData p N n true) (b : ListData p N n false)

set_option maxHeartbeats 800000 in
theorem pole (hn : 0 < n) (hk : 2*n ≤ m) :
    ∃ z, Low z ∧ Pole D.coordinates z ∧ IsProduct a b (restrict hk z) := by
  let A : Set (B p N m) := {x | ht (raw x) ≤ 2*n-2}
  let f (x : B p N m) := joint a b (x,1)
  let T := fun x : ↥(Aᶜ : Set (B p N m)) => (D.T x).symm
  let W := fun x => radial (T x)
  let g := paste (A := A) f W
  have hclosed : IsClosed A := LensProductDomain43.closed_skeleton.preimage
    (continuous_subtype_val (p := fun z : J p N × J p N => dim z.1.val + dim z.2.val ≤ m))
  have hf : Continuous f := (continuous_joint a b hn).comp (continuous_id.prodMk continuous_const)
  have hs (x : B p N m) (hx : ht (raw x) < 2*n) : f x = (0,-1) := joint_south a b hn x hx
  have hA : ∀ x ∈ A, f x = (0,-1) := by
    intro x hx
    change ht (raw x) ≤ 2*n-2 at hx
    exact hs x (by omega)
  have hw : ∀ x v, ‖W x v‖ = ‖v‖ := fun x v => norm_radial (T x) v
  have hval : ∀ (x : ↥(band p N m n)) (v : E n × ℝ),
      D.coordinates.V x.val v = (D.U x v.1,v.2) :=
    chart_val D.U D.continuous_U D.norm_U D.equiv_U
  have endpoint : ∀ x, f x = D.coordinates.V x (g x) := by
    intro x
    by_cases hx : x ∈ A
    · rw [show g x = (0,-1) from paste_of_mem f W hx,D.coordinates.south,hA x hx]
    rw [hval ⟨x,hx⟩,show g x = _ from paste_of_notMem f W hx]
    exact Prod.ext ((D.U ⟨x,hx⟩).apply_symm_apply _).symm rfl
  have hinv : ∀ (u v : C p) (x y : B p N m), MovesBy u v (raw x) (raw y) → g y = g x := by
    intro u v x y h
    have hmem : y ∈ A ↔ x ∈ A := by
      change ht (raw y) ≤ 2*n-2 ↔ ht (raw x) ≤ 2*n-2
      rw [h.ht_eq]
    by_cases hx : x ∈ A
    · exact (paste_of_mem f W (hmem.mpr hx)).trans (paste_of_mem f W hx).symm
    have hy := mt hmem.mp hx
    have hv : D.coordinates.V y (g y) = D.coordinates.V y (g x) := by
      rw [← endpoint y,D.coordinates.equiv u v x y h (g x) (fun h' => (hx h').elim),
        ← endpoint x]
      exact joint_move a b u v x y h 1
    rw [hval ⟨y,hy⟩,hval ⟨y,hy⟩] at hv
    have hv' := congrArg Prod.snd hv
    exact Prod.ext ((D.U ⟨y,hy⟩).injective (congrArg Prod.fst hv)) hv'
  have south : ∀ x, ht (raw x) < 2*n → g x = (0,-1) :=
    fun x hx => (south_iff f W hA hw x).mpr (hs x hx)
  let z : Rep p N m n (2*n-2) := {
    val := g
    cont := continuous_paste f W hA hw hclosed hf (continuous_radial (T := T) D.inv)
    unit := fun x => (normSq_paste f W hA hw x).trans (joint_unit a b hn x 1)
    left := fun u x => hinv u 1 x (u • x)
      ⟨act_apply u x.val.1,fun i j => congrArg (x.val.2.val i) (one_mul j)⟩
    rightInv := fun v x => hinv 1 v x (right v x)
      ⟨fun i j => congrArg (x.val.1.val i) (one_mul j),act_apply v x.val.2⟩
    low := by
      intro x hx
      change ht (raw x) ≤ 2*n-2 at hx
      exact south x (by omega) }
  obtain ⟨P,hc,he,hu,hz,hend⟩ := full_path a b hn m
  refine ⟨z,south,⟨P,hc,he,hu,hz,fun x => (hend x 1).trans (endpoint x)⟩,?_,?_⟩
  · intro x
    let y := incl hk x
    have hv : (g y).1 = 0 ↔ (f y).1 = 0 := by
      unfold g
      rw [← norm_eq_zero,norm_fst_paste _ _ hA hw,norm_eq_zero]
    have hw' : (g y).2 = (f y).2 := snd_paste _ _ hA _
    have hh : g y = (0,1) ↔ f y = (0,1) := by
      rw [Prod.ext_iff,Prod.ext_iff,hw']
      exact and_congr_left' hv
    exact hh.trans (joint_north a b hn y)
  · intro x hx
    have hdim : 2*n ≤ dim x.val.1.val + dim x.val.2.val :=
      le_of_not_gt (fun h => nonzero_low a b x h hx)
    have hax : incl hk x ∉ A := by
      change ¬ dim x.val.1.val + dim x.val.2.val ≤ 2*n-2
      omega
    have hr : 0 < weight (2*n-1) (incl hk x) := by
      refine lt_of_le_of_ne (weight_nonneg _ _) ?_
      intro he'
      have hm : dim x.val.1.val + dim x.val.2.val ≤ 2*n-1 := (weight_zero _ _).mp he'.symm
      omega
    exact Horizontal.of_paste (f := restrict hk z) (L := A) (j := incl hk) (U := T)
      (v := vector a b) (ρ := weight (2*n-1)) (.of_eq rfl) (continuous_incl hk)
      hclosed hax D.inv (continuous_weight _) hr (Filter.Eventually.of_forall (fun _ => rfl))

end BandChart

#print axioms bandChart
#print axioms BandChart.pole

end GrossCrossings.Directional.LensPrimary46
