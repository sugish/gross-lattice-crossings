import GrossCrossings.Directional.LensBridge45
import GrossCrossings.Directional.LensFramePaste42
import GrossCrossings.Directional.LensJoinClosed41

/-! # Extending a change of frame over the lower skeleton

The chart is fixed at the south pole on the lower skeleton. For any path
fixed there, norm preservation ensures continuity of the framed path.
-/

noncomputable section
namespace GrossCrossings.Directional.LensChart45

open LensSphere31 LensNormalize39 LensJoinModel41 LensProductDomain43
open LensBridge45 LensFramePaste42

def band (p N m n : ℕ) [NeZero p] [Fintype (C p)] : Set (B p N m) :=
  {x | ¬ ht (raw x) ≤ 2*n-2}

variable {p N m n : ℕ} [NeZero p] [Fintype (C p)]
  (U : ↥(band p N m n) → (E n ≃ E n))
  (hU : Continuous (fun z : ↥(band p N m n) × E n => U z.1 z.2))
  (hu : ∀ x v, ‖U x v‖ = ‖v‖)
  (he : ∀ (a b : C p) (x y : ↥(band p N m n)), MovesBy a b (raw x.val) (raw y.val) →
    ∀ v, U y v = ((a⁻¹*b).val : ℂ) • U x v)

private def eval (x : B p N m) (v : E n × ℝ) : E n × ℝ :=
  if hx : ht (raw x) ≤ 2*n-2 then (0,-1) else (U ⟨x,hx⟩ v.1, v.2)

def chart : Chart p N m n where
  V := eval U
  south x := by
    have hz (y : ↥(band p N m n)) : U y 0 = 0 :=
      norm_eq_zero.mp ((hu y 0).trans norm_zero)
    unfold eval
    split
    · rfl
    · simp only [hz]
  unit x v hv := by
    unfold eval
    split
    · next hx => rw [hv hx]
    · simp only [normSq, hu]
  equiv a b x y h v _ := by
    by_cases hx : ht (raw x) ≤ 2*n-2
    · have hy := h.ht_eq.trans_le hx
      simp only [eval, dif_pos hx, dif_pos hy, smul_zero]
    · have hy : ¬ ht (raw y) ≤ 2*n-2 := by rwa [h.ht_eq]
      simp only [eval, dif_neg hx, dif_neg hy]
      exact congrArg (fun z => (z,v.2)) (he a b ⟨x,hx⟩ ⟨y,hy⟩ h v.1)
  path H hH hl := by
    let A : Set (B p N m × unitInterval) := {z | ht (raw z.1) ≤ 2*n-2}
    let pr : ↥(Aᶜ : Set (B p N m × unitInterval)) → ↥(band p N m n) :=
      fun z => ⟨z.val.1,z.property⟩
    let W := fun z v => U (pr z) v
    have hc : Continuous (raw (p := p) (N := N) (m := m)) :=
      continuous_subtype_val.fst.subtype_val.prodMk continuous_subtype_val.snd.subtype_val
    have hA : IsClosed A :=
      (LensJoinClosed41.isClosed_ht_le p N (2*n-2)).preimage (hc.comp continuous_fst)
    have hp : Continuous pr := continuous_subtype_val.fst.subtype_mk _
    have hw : Continuous (Function.uncurry W) :=
      hU.comp ((hp.comp continuous_fst).prodMk continuous_snd)
    refine (continuous_paste H W (fun z hz => hl z.1 hz z.2)
      (fun z v => hu (pr z) v) hA hH hw).congr ?_
    intro z
    by_cases hz : ht (raw z.1) ≤ 2*n-2
    · rw [paste_of_mem H W (show z ∈ A from hz), eval, dif_pos hz]
    · rw [paste_of_notMem H W (show z ∉ A from hz), eval, dif_neg hz]

theorem chart_val (x : ↥(band p N m n)) (v : E n × ℝ) :
    (chart U hU hu he).V x.val v = (U x v.1,v.2) := by
  exact dif_neg x.property

#print axioms chart
#print axioms chart_val

end GrossCrossings.Directional.LensChart45
