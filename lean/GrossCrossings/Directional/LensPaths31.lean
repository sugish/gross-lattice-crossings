import GrossCrossings.Directional.LensSphere31
import GrossCrossings.Directional.LensSegment30
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homotopy.Basic

/-!
# Joining invariant sphere maps to a prescribed constant

The two variable paths are normalized nonantipodal chords. A final
path of constant maps moves the endpoint to an arbitrary target.
-/

namespace GrossCrossings.Directional.LensPaths31

open GrossCrossings.Directional.LensSphere31

variable {p n k : ℕ} [NeZero p]

private def invariant (p : ℕ) [NeZero p] (f : ContinuousMap (S n) (S k)) : Prop :=
  ∀ (a : C p) x, f (a • x) = f x

private theorem segment (f g : ContinuousMap (S n) (S k))
    (hf : invariant p f) (hg : invariant p g)
    (hfg : ∀ x, (f x : E k) ≠ -(g x : E k)) :
    Nonempty (ContinuousMap.HomotopyWith f g (invariant p)) := by
  obtain ⟨F, hc, h₀, h₁, _⟩ := LensSegment.exists_segment (E k)
  let J : unitInterval × S n → (S k × S k) × unitInterval :=
    fun z => ((f z.2, g z.2), z.1)
  have hj : Continuous J := by
    unfold J
    fun_prop
  refine ⟨⟨⟨⟨F ∘ J, hc.comp_continuous hj (fun z => hfg z.2)⟩,
    fun x => h₀ (f x) (g x), fun x => h₁ (f x) (g x)⟩, ?_⟩⟩
  intro t a x
  change F ((f (a • x), g (a • x)), t) = F ((f x, g x), t)
  rw [hf a x, hg a x]

private theorem sphere_path (y v : S k) : Nonempty (Path y v) := by
  have hdim : 0 < Module.finrank ℂ (E k) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨y.val, ne_zero_of_mem_unit_sphere y⟩
  have hrank : 1 < Module.rank ℝ (E k) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    rw [finrank_real_of_complex]
    omega
  let : PathConnectedSpace (S k) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere hrank (0 : E k) zero_le_one)
  exact PathConnectedSpace.joined y v

/-- Invariant contraction through g and y, with the final value freely prescribed. -/
theorem exists_homotopy (f g : S n → S k) (hf : Continuous f) (hg : Continuous g)
    (hfInv : ∀ (a : C p) x, f (a • x) = f x)
    (hgInv : ∀ (a : C p) x, g (a • x) = g x)
    (hfg : ∀ x, (f x : E k) ≠ -(g x : E k))
    (y : S k) (hgy : ∀ x, (g x : E k) ≠ -(y : E k)) (v : S k) :
    ∃ H : S n × unitInterval → S k, Continuous H ∧
      (∀ x, H (x, 0) = f x) ∧ (∀ x, H (x, 1) = v) ∧
      ∀ (a : C p) x t, H (a • x, t) = H (x, t) := by
  obtain ⟨F⟩ := segment (p := p) ⟨f, hf⟩ ⟨g, hg⟩ hfInv hgInv hfg
  obtain ⟨G⟩ := segment (p := p) ⟨g, hg⟩ (ContinuousMap.const _ y)
    hgInv (fun _ _ => rfl) hgy
  obtain ⟨γ⟩ := sphere_path y v
  let K : ContinuousMap.HomotopyWith (ContinuousMap.const (S n) y)
      (ContinuousMap.const (S n) v) (invariant p) :=
    ⟨⟨⟨fun z => γ z.1, γ.continuous.comp continuous_fst⟩,
      fun _ => γ.source, fun _ => γ.target⟩, fun _ _ _ => rfl⟩
  let H := (F.trans G).trans K
  exact ⟨fun z => H (z.2, z.1), H.continuous.comp continuous_swap,
    fun x => H.apply_zero x, fun x => H.apply_one x, fun a x t => H.prop t a x⟩

#print axioms exists_homotopy

end GrossCrossings.Directional.LensPaths31
