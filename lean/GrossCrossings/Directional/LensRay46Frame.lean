import GrossCrossings.Directional.LensRay46
import GrossCrossings.Directional.LensRadial42
import GrossCrossings.Directional.LensProject41
import Mathlib.Analysis.Normed.Ring.Units

/-! # Comparing stereographic endpoints in moving radial frames

The three linear changes need only be defined in the indicated open
neighbourhood. Evaluation is jointly continuous there. The two radii and
the common vector in the local formula need no further regularity.
-/

noncomputable section
namespace GrossCrossings.Directional.LensRay46Frame

open Filter Topology LensSphere31 LensNormalize39 LensRadial42 LensBased44
open LensProductDomain43 LensProject41

variable {n : ℕ}

theorem radial_project (T : E n ≃ₗ[ℂ] E n) (x : E n) {r : ℝ} (hr : 0 < r) :
    ∃ b : ℝ, 0 < b ∧ radial T (H x r 1).1 = b • T x := by
  have hx : (H x r 1).1 = (2*r / D x r 1) • x := by
    simp [H, d, v]
  rw [hx]
  by_cases hz : x = 0
  · exact ⟨1, one_pos, by simp [hz]⟩
  let c := 2*r / D x r 1
  have hc : 0 < c := div_pos (mul_pos two_pos hr)
    (D_pos hr.le (fun e => (hr.ne' e).elim) 1)
  have hv : c • x ≠ 0 := smul_ne_zero hc.ne' hz
  have ht : 0 < ‖c • x‖ / ‖T (c • x)‖ :=
    div_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr (T.map_ne_zero_iff.mpr hv))
  have he : T (c • x) = c • T x := map_smul (T.restrictScalars ℝ) c x
  refine ⟨_, mul_pos ht hc, ?_⟩
  change radial T (c • x) = _
  rw [radial, he, smul_smul]

variable {X : Type} [TopologicalSpace X]

/-- Joint evaluation suffices even for the inverse of the second frame. -/
private theorem inverse_cont (U : X → (E n ≃ₗ[ℂ] E n))
    (hU : Continuous (fun z : X × E n => U z.1 z.2)) :
    Continuous (fun z : X × E n => (U z.1).symm z.2) := by
  let u : X → (E n →L[ℂ] E n)ˣ := fun x => (U x).toContinuousLinearEquiv.toUnit
  have hu : Continuous u := by
    apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
    apply continuous_clm_apply.mpr
    intro v
    exact hU.comp (continuous_id.prodMk (continuous_const (y := v)))
  have hi : Continuous (fun x => Units.val (u x)⁻¹) :=
    Units.continuous_val.comp (continuous_inv.comp hu)
  exact (hi.comp continuous_fst).clm_apply continuous_snd

variable {p N m s : ℕ} [Fintype (C p)]

def FramePair (f g : Rep p N m n s) (x : B p N m) : Prop :=
  ∃ U : Set (B p N m), IsOpen U ∧ x ∈ U ∧
    ∃ A D G : U → (E n ≃ₗ[ℂ] E n),
      Continuous (fun z : U × E n => A z.1 z.2) ∧
      Continuous (fun z : U × E n => D z.1 z.2) ∧
      Continuous (fun z : U × E n => G z.1 z.2) ∧
      ∀ y : U, f.val y.val ≠ (0,1) →
        ∃ (v : E n) (ρ σ : ℝ), 0 < ρ ∧ 0 < σ ∧
        (f.val y.val).1 = radial (A y) (H (D y v) ρ 1).1 ∧
        (g.val y.val).1 = radial (G y) (H v σ 1).1

/-- Only the germs of the two representatives are relevant. -/
theorem FramePair.congr {f g f' g' : Rep p N m n s} {x : B p N m}
    (h : FramePair f g x) (hf : f.val =ᶠ[𝓝 x] f'.val)
    (hg : g.val =ᶠ[𝓝 x] g'.val) : FramePair f' g' x := by
  obtain ⟨U,ho,hU,A,D,G,ha,hd,hg₀,he⟩ := h
  obtain ⟨W,hw,hwo,hx⟩ := mem_nhds_iff.mp (hf.and hg)
  let V := U ∩ W
  let i : V → U := fun y => ⟨y.val, y.property.1⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hj : Continuous (fun z : V × E n => (i z.1,z.2)) :=
    (hi.comp continuous_fst).prodMk continuous_snd
  refine ⟨V,ho.inter hwo,⟨hU,hx⟩,A ∘ i,D ∘ i,G ∘ i,ha.comp hj,hd.comp hj,hg₀.comp hj,?_⟩
  intro y
  obtain ⟨hfy,hgy⟩ := hw y.property.2
  rw [← hfy, ← hgy]
  exact he (i y)

theorem compare (f g : Rep p N m n s)
    (hn : ∀ x, f.val x = (0,1) ↔ g.val x = (0,1))
    (hc : {x | f.val x = (0,1)}.Countable)
    (hl : ∀ x, f.val x = (0,1) → FramePair f g x) : Rel f g := by
  classical
  apply LensRay46.local_compare f g hn hc
  intro x hx
  obtain ⟨U,ho,hU,A,D,G,ha,hd,hg,he⟩ := hl x hx
  let T (y : U) := ((G y).symm.trans (D y)).trans (A y)
  let F : U → E n →L[ℂ] E n := fun y => (T y).toContinuousLinearEquiv.toContinuousLinearMap
  have hF : Continuous F := by
    apply continuous_clm_apply.mpr
    intro v
    exact ha.comp (continuous_id.prodMk (hd.comp (continuous_id.prodMk
      ((inverse_cont G hg).comp (continuous_id.prodMk (continuous_const (y := v)))))))
  let M : B p N m → E n →L[ℂ] E n := fun y => if h : y ∈ U then F ⟨y,h⟩ else 0
  have hM (y) (hy : y ∈ U) : M y = F ⟨y,hy⟩ := dif_pos hy
  have hmc : ContinuousOn M U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hF.congr (fun y => (hM _ y.property).symm)
  refine ⟨M, hmc.continuousAt (ho.mem_nhds hU), ?_, ?_⟩
  · rw [hM x hU]
    exact (T ⟨x,hU⟩).bijective
  have hpos : ∀ᶠ y in 𝓝 x, 0 < (g.val y).2 :=
    g.cont.snd.continuousAt.eventually (lt_mem_nhds (show 0 < (g.val x).2 by
      rw [(hn x).mp hx]
      exact one_pos))
  filter_upwards [ho.mem_nhds hU,hpos] with y hy hposy
  intro h
  constructor
  · intro hzero
    apply h
    apply (hn y).mpr
    have hu := g.unit y
    simp only [normSq,hzero,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at hu
    exact Prod.ext hzero (show (g.val y).2 = 1 by nlinarith)
  · let z : U := ⟨y,hy⟩
    obtain ⟨v,ρ,σ,hρ,hσ,hf,hg'⟩ := he z h
    obtain ⟨a,ha',h₁⟩ := radial_project (A z) (D z v) hρ
    obtain ⟨b,hb',h₂⟩ := radial_project (G z) v hσ
    refine ⟨a/b, div_pos ha' hb', ?_⟩
    have hvec : F z (G z v) = A z (D z v) := by
      change A z (D z ((G z).symm (G z v))) = _
      rw [LinearEquiv.symm_apply_apply]
    rw [hM y hy]
    change (f.val z.val).1 = (a/b) • F z (g.val z.val).1
    rw [hf, hg', h₁, h₂, ← Complex.coe_smul b, map_smul, Complex.coe_smul, hvec,
      smul_smul, div_mul_cancel₀ _ hb'.ne']

#print axioms radial_project
#print axioms FramePair.congr
#print axioms compare

end GrossCrossings.Directional.LensRay46Frame
