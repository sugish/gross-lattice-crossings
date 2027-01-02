import GrossCrossings.Directional.LensRay46Frame
import GrossCrossings.Directional.LensMixed44

/-! # Comparing products and mixed scalar representatives

At a zero of a product vector, one factor per slot may vanish. This
lemma absorbs the complementary factors and any coordinate permutation
into the local frame. Only the complementary factors must be nonzero.
-/

noncomputable section
namespace GrossCrossings.Directional.LensRay46Frame

open Filter Topology LensSphere31 LensMixed44 LensRadial42 LensBased44
open LensProductDomain43 LensProject41 LensPrimarySwap43

variable {n : ℕ}

private def weighted (τ : Fin n ≃ Fin n) (c : Fin n → ℂ) (hc : ∀ i, c i ≠ 0) :
    E n ≃ₗ[ℂ] E n where
  toFun v := WithLp.toLp 2 (fun j => c (τ.symm j) * v (τ.symm j))
  invFun w := WithLp.toLp 2 (fun i => (c i)⁻¹ * w (τ i))
  left_inv v := by
    ext i
    change (c i)⁻¹ * (c (τ.symm (τ i)) * v (τ.symm (τ i))) = v i
    rw [τ.symm_apply_apply, inv_mul_cancel_left₀ (hc i)]
  right_inv w := by
    ext j
    change c (τ.symm j) * ((c (τ.symm j))⁻¹ * w (τ (τ.symm j))) = w j
    rw [τ.apply_symm_apply, mul_inv_cancel_left₀ (hc _)]
  map_add' v w := by
    ext j
    exact mul_add _ _ _
  map_smul' r v := by
    ext j
    exact mul_left_comm _ _ _

private theorem proj_unitary (T : E n ≃ₗᵢ[ℂ] E n) (v : E n) (r : ℝ) :
    (H (T v) r 1).1 = radial T.toLinearEquiv (H v r 1).1 := by
  rw [project_frame]
  generalize (H v r 1).1 = w
  by_cases h : w = 0
  · simp [h]
  change T w = (‖w‖ / ‖T w‖ : ℝ) • T w
  rw [T.norm_map, div_self (norm_ne_zero_iff.mpr h), one_smul]

variable {p N m s : ℕ} [Fintype (C p)]

/-- Local horizontal formula in a moving, possibly nonunitary frame. -/
def Horizontal (f : Rep p N m n s) (x : B p N m) (a : B p N m → Fin n → ℂ) : Prop :=
  ∃ W : Set (B p N m), IsOpen W ∧ x ∈ W ∧
    ∃ T : W → E n ≃ₗ[ℂ] E n, Continuous (fun z : W × E n => T z.1 z.2) ∧
      ∀ y : W, ∃ r : ℝ, 0 < r ∧
        (f.val y.val).1 = radial (T y) (H (WithLp.toLp 2 (a y.val)) r 1).1

theorem Horizontal.of_paste {X : Type} [TopologicalSpace X]
    {f : Rep p N m n s} {x : B p N m} {L : Set X} {j : B p N m → X}
    {ρ : X → ℝ} {U : ↥(Lᶜ : Set X) → E n ≃ₗ[ℂ] E n}
    {a : B p N m → Fin n → ℂ} {v : X → E n}
    (hf : f.val =ᶠ[𝓝 x] (LensFramePaste42.paste
      (fun y => H (v y) (ρ y) 1) (fun y => radial (U y))) ∘ j)
    (hj : Continuous j) (hL : IsClosed L) (hx : j x ∉ L)
    (hU : Continuous (fun z : ↥(Lᶜ : Set X) × E n => U z.1 z.2))
    (hr : Continuous ρ) (hrx : 0 < ρ (j x))
    (ha : ∀ᶠ y in 𝓝 x, v (j y) = WithLp.toLp 2 (a y)) : Horizontal f x a := by
  have hp : ∀ᶠ y in 𝓝 x, 0 < ρ (j y) := (hr.comp hj).continuousAt.eventually
    (lt_mem_nhds hrx)
  have hn : ∀ᶠ y in 𝓝 x, j y ∈ Lᶜ :=
    hj.continuousAt.eventually (hL.isOpen_compl.eventually_mem hx)
  obtain ⟨W,hw,hwo,hx'⟩ := mem_nhds_iff.mp (hn.and (hp.and (hf.and ha)))
  let k : W → ↥(Lᶜ : Set X) := fun y => ⟨j y.val,(hw y.property).1⟩
  have hk : Continuous k := (hj.comp continuous_subtype_val).subtype_mk _
  refine ⟨W,hwo,hx',U ∘ k,hU.comp ((hk.comp continuous_fst).prodMk continuous_snd),?_⟩
  intro y
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hw y.property
  refine ⟨_,h₂,?_⟩
  rw [h₃, Function.comp_apply, LensFramePaste42.paste_of_notMem _ _ h₁]
  dsimp only
  rw [h₄]
  rfl

theorem Horizontal.of_scalar {f : Rep p N m n s} {x : B p N m}
    {ρ : B p N m → ℝ} {U : Frame (lower p N m s) n}
    {a : B p N m → Fin n → ℂ}
    (hf : f.val =ᶠ[𝓝 x] rep s ρ U a)
    (hU : Continuous (fun z : ↥((lower p N m s)ᶜ : Set (B p N m)) × E n => U z.1 z.2))
    (hr : Continuous ρ) (hz : ∀ y, ρ y = 0 ↔ y ∈ lower p N m s)
    (hrx : 0 < ρ x) : Horizontal f x a := by
  have h₁ : ∀ᶠ y in 𝓝 x, 0 < ρ y := hr.continuousAt.eventually (lt_mem_nhds hrx)
  obtain ⟨W,hw,hwo,hx⟩ := mem_nhds_iff.mp (h₁.and hf)
  have hn (y : W) : y.val ∉ lower p N m s := mt (hz _).mpr (hw y.property).1.ne'
  let j : W → ↥((lower p N m s)ᶜ : Set (B p N m)) := fun y => ⟨y.val, hn y⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  refine ⟨W,hwo,hx,fun y => (U (j y)).toLinearEquiv,
    hU.comp ((hj.comp continuous_fst).prodMk continuous_snd),?_⟩
  intro y
  obtain ⟨hρ,he⟩ := hw y.property
  refine ⟨ρ y.val,hρ,?_⟩
  rw [he, rep, scalar_out (hn y)]
  exact proj_unitary _ _ _

theorem FramePair.of_horizontal {f g : Rep p N m n s} {x : B p N m}
    {a b c : B p N m → Fin n → ℂ}
    (hf : Horizontal f x a) (hg : Horizontal g x b)
    (τ : Fin n → Fin n) (hτ : Function.Bijective τ)
    (hc : ∀ i, Continuous (fun y => c y i)) (hcx : ∀ i, c x i ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, ∀ i, a y (τ i) = c y i * b y i) :
    FramePair f g x := by
  let e := Equiv.ofBijective τ hτ
  obtain ⟨P,hp,hpx,U,hU,hu⟩ := hf
  obtain ⟨Q,hq,hqx,V,hV,hv⟩ := hg
  have h₃ : ∀ᶠ y in 𝓝 x, ∀ i, c y i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    exact (hc i).continuousAt.eventually (eventually_ne_nhds (hcx i))
  obtain ⟨W,hw,hwo,hx⟩ :=
    mem_nhds_iff.mp ((hp.eventually_mem hpx).and ((hq.eventually_mem hqx).and (h₃.and he)))
  let j : W → P := fun y => ⟨y.val,(hw y.property).1⟩
  let k : W → Q := fun y => ⟨y.val,(hw y.property).2.1⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hk : Continuous k := continuous_subtype_val.subtype_mk _
  let T (y : W) := weighted e (c y.val) (hw y.property).2.2.1
  have hT : Continuous (fun z : W × E n => T z.1 z.2) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp (continuous_pi fun i => ?_)
    exact ((hc (e.symm i)).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply (e.symm i)).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℂ)).comp continuous_snd))
  refine ⟨W,hwo,hx,U ∘ j,T,V ∘ k,hU.comp ((hj.comp continuous_fst).prodMk continuous_snd),
    hT,hV.comp ((hk.comp continuous_fst).prodMk continuous_snd),?_⟩
  intro y _
  obtain ⟨ρ,hρ,h₄⟩ := hu (j y)
  obtain ⟨σ,hσ,h₅⟩ := hv (k y)
  have heq : T y (WithLp.toLp 2 (b y.val)) = WithLp.toLp 2 (a y.val) := by
    ext i
    change c y.val (e.symm i) * b y.val (e.symm i) = a y.val i
    have h : a y.val (e (e.symm i)) = _ := (hw y.property).2.2.2 (e.symm i)
    rw [e.apply_symm_apply] at h
    exact h.symm
  refine ⟨WithLp.toLp 2 (b y.val),ρ,σ,hρ,hσ,?_,h₅⟩
  rw [heq]
  exact h₄

theorem FramePair.of_scalar {f g : Rep p N m n s} {x : B p N m}
    {ρ σ : B p N m → ℝ} {U V : Frame (lower p N m s) n}
    {a b c : B p N m → Fin n → ℂ}
    (hf : f.val =ᶠ[𝓝 x] rep s ρ U a) (hg : g.val =ᶠ[𝓝 x] rep s σ V b)
    (hU : Continuous (fun z : ↥((lower p N m s)ᶜ : Set (B p N m)) × E n => U z.1 z.2))
    (hV : Continuous (fun z : ↥((lower p N m s)ᶜ : Set (B p N m)) × E n => V z.1 z.2))
    (hr : Continuous ρ) (hs : Continuous σ)
    (hz : ∀ y, ρ y = 0 ↔ y ∈ lower p N m s)
    (hzs : ∀ y, σ y = 0 ↔ y ∈ lower p N m s)
    (hrx : 0 < ρ x) (hsx : 0 < σ x)
    (τ : Fin n → Fin n) (hτ : Function.Bijective τ)
    (hc : ∀ i, Continuous (fun y => c y i)) (hcx : ∀ i, c x i ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, ∀ i, a y (τ i) = c y i * b y i) :
    FramePair f g x := by
  exact FramePair.of_horizontal (Horizontal.of_scalar hf hU hr hz hrx)
    (Horizontal.of_scalar hg hV hs hzs hsx) τ hτ hc hcx he

#print axioms Horizontal.of_paste
#print axioms Horizontal.of_scalar
#print axioms FramePair.of_horizontal
#print axioms FramePair.of_scalar

end GrossCrossings.Directional.LensRay46Frame
