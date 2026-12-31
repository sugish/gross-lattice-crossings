import GrossCrossings.Directional.LensRadialFrame42
import GrossCrossings.Directional.LensFramePaste42
import GrossCrossings.Directional.LensJoinBottom41
import GrossCrossings.Directional.LensJoinClosed41

/-! # Turning invariant scalar representatives into twisted sections

The transformation is chosen once on the band. Its horizontal part is
norm preserving, even though the input frame need only be invertible.
All scalar representatives fixed at south on the lower skeleton use
this same transformation. No limit of the frame at that skeleton is needed.
-/

noncomputable section
namespace GrossCrossings.Directional.LensFramed42

open LensSphere31 LensNormalize39 LensJoinModel41 LensJoinBottom41
open LensJoinBand41 LensFramePaste42

variable {p N n c m : ℕ} [NeZero p] [Fintype (C p)]

def lower (n : ℕ) : Set ↥(lowSet p N m) := {x | ht x.val ≤ 2*n-2}

def liftBand (hn : 0 < n) (hm : m ≤ 2*n+2*c-1)
    (x : ↥((lower n)ᶜ : Set ↥(lowSet p N m))) : Band p N n c := by
  refine ⟨rows x.val, ?_⟩
  change 2*n-1 ≤ LensFlag37.faceDim (LensJoinAction41.arr (rows x.val).1) +
    LensFlag37.faceDim (LensJoinAction41.arr (rows x.val).2) ∧ _
  simp only [faceDim_arr]
  have h : ¬ ht x.val.val ≤ 2*n-2 := x.property
  have h' : ht x.val.val ≤ m := x.val.property.2
  change 2*n-1 ≤ ht x.val.val ∧ ht x.val.val ≤ 2*n+2*c-1
  omega

/-- One choice of the map works for all labels and preserves the
entire south locus, hence all three kinds of support bounds. -/
theorem transport (hn : 0 < n) (hm : m ≤ 2*n+2*c-1)
    (hF : LensChart37.Frame (bandAct p N n c) n) :
    let Y := ↥(lowSet p N m)
    ∃ Ψ : (Y → E n × ℝ) → Y → E n × ℝ,
      ∀ f, Continuous f → (∀ x ∈ lower n, f x = (0,-1)) →
      (∀ (a b : C p) (x y : Y), MovesBy a b x.val y.val → f y = f x) →
      Continuous (Ψ f) ∧ (∀ x, normSq (Ψ f x) = normSq (f x)) ∧
      (∀ x, Ψ f x = (0,-1) ↔ f x = (0,-1)) ∧
      ∀ (a b : C p) (x y : Y), MovesBy a b x.val y.val →
        Ψ f y = (((a⁻¹*b).val : ℂ) • (Ψ f x).1, (Ψ f x).2) := by
  intro Y
  obtain ⟨U,hu,_,hnorm,he,_⟩ := LensRadialFrame42.frame hF
  let A : Set Y := lower n
  let W : ↥(Aᶜ : Set Y) → E n → E n := fun x v => U (liftBand hn hm x) v
  have hc : IsClosed A := (LensJoinClosed41.isClosed_ht_le p N (2*n-2)).preimage
    continuous_subtype_val
  have hw : ∀ x v, ‖W x v‖ = ‖v‖ := fun x v => hnorm _ v
  have hL : Continuous (liftBand (p := p) (N := N) hn hm) :=
    (continuous_rows.comp continuous_subtype_val).subtype_mk _
  have hW : Continuous (Function.uncurry W) :=
    hu.comp ((hL.comp continuous_fst).prodMk continuous_snd)
  refine ⟨fun f => paste f W, fun f hf hA hi =>
    ⟨continuous_paste f W hA hw hc hf hW,normSq_paste f W hA hw,
      south_iff f W hA hw,?_⟩⟩
  intro a b x y e
  have hy : y ∈ A ↔ x ∈ A := by
    change ht y.val ≤ _ ↔ ht x.val ≤ _
    rw [e.ht_eq]
  by_cases hx : x ∈ A
  · simp only [paste_of_mem f W hx,paste_of_mem f W (hy.mpr hx),smul_zero]
  · let x' : ↥(Aᶜ : Set Y) := ⟨x,hx⟩
    let y' : ↥(Aᶜ : Set Y) := ⟨y,mt hy.mp hx⟩
    have hmove : liftBand hn hm y' = bandAct p N n c a b (liftBand hn hm x') :=
      Subtype.ext (rows_move a b x y e)
    dsimp only
    rw [paste_of_notMem f W hx,paste_of_notMem f W (mt hy.mp hx), hi a b x y e]
    exact Prod.ext ((congrArg (fun z => U z (f x).1) hmove).trans (he _ _ _ _)) rfl

#print axioms transport
end GrossCrossings.Directional.LensFramed42
