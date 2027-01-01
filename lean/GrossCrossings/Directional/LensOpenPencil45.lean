import GrossCrossings.Directional.LensSphere31
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Path

/-! # Uniform persistence of injectivity along a path of complex pencils -/

namespace GrossCrossings.Directional.LensOpenPencil45

open LensSphere31 Filter Topology

/-- Project the zero set along time and the unit sphere in operator space,
then pull back the open complement using continuity at the given point. -/
theorem pencil_open {X : Type} [TopologicalSpace X] {n : ℕ}
    (c : Path ((1 : ℂ), (0 : ℂ)) (0,1)) (M : X → E n →L[ℂ] E n) (x : X)
    (hM : ContinuousAt M x)
    (h : ∀ t (v : E n), v ≠ 0 → (c t).1 • M x v + (c t).2 • v ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ t (v : E n), v ≠ 0 → (c t).1 • M y v + (c t).2 • v ≠ 0 := by
  let D := (E n →L[ℂ] E n) × unitInterval × S n
  let F (z : D) := (c z.2.1).1 • z.1 z.2.2.val + (c z.2.1).2 • z.2.2.val
  have ht : Continuous (fun z : D => c z.2.1) :=
    c.continuous.comp continuous_snd.fst
  have hv : Continuous (fun z : D => z.2.2.val) :=
    continuous_subtype_val.comp continuous_snd.snd
  have hF : Continuous F :=
    (ht.fst.smul (continuous_fst.clm_apply hv)).add (ht.snd.smul hv)
  let bad := {z : D | F z = 0}
  have hb : IsClosed bad := isClosed_eq hF continuous_const
  have hp : IsClosed (Prod.fst '' bad) := isClosedMap_fst_of_compactSpace bad hb
  have hx : M x ∈ (Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨A,t,v⟩,he,ha⟩
    change A = M x at ha
    subst A
    have hn : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
    exact h t v.val (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)) he
  filter_upwards [hM.eventually (hp.isOpen_compl.eventually_mem hx)] with y hy
  intro t v hv₀ he
  let a : ℂ := (‖v‖ : ℂ)⁻¹
  have hn : ‖a • v‖ = 1 := by
    rw [norm_smul,show ‖a‖ = ‖v‖⁻¹ by simp [a],inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  refine hy ⟨(M y,t,⟨a • v,mem_sphere_zero_iff_norm.mpr hn⟩),?_,rfl⟩
  change (c t).1 • M y (a • v) + (c t).2 • (a • v) = 0
  rw [map_smul,smul_comm (c t).1 a,smul_comm (c t).2 a,← smul_add,he,smul_zero]

#print axioms pencil_open

end GrossCrossings.Directional.LensOpenPencil45
