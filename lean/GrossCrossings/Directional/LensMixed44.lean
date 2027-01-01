import GrossCrossings.Directional.LensProductDomain43
import GrossCrossings.Directional.LensPrimaryNull43

/-!
# Mixed primary representatives on the product skeleton

Both label actions cancel in the frame of the initial representative.
After lifting in the first coordinate, a slot fixed by the second action
can be replaced by the constant unit. The resulting relative contraction
remains invariant under the second action.
-/

noncomputable section

namespace GrossCrossings.Directional.LensMixed44

open LensSphere31 LensNormalize39 LensProductDomain43 LensJoinDim41
open LensPrimarySwap43 LensPrimaryNull43

def lower (p N k s : ℕ) [Fintype (C p)] : Set (B p N k) :=
  {x | dim x.val.1.val + dim x.val.2.val ≤ s}

variable {p N k s n : ℕ} [Fintype (C p)]

def rep (s : ℕ) (ρ : B p N k → ℝ) (U : Frame (lower p N k s) n)
    (a : B p N k → Fin n → ℂ) (x : B p N k) : E n × ℝ :=
  scalar (lower p N k s) ρ U x (a x)

/-- Evaluation in the fixed frame removes the coordinate characters. -/
def Cancels (U : Frame (lower p N k s) n) (T : B p N k → B p N k)
    (χ : Fin n → ℂ) : Prop :=
  ∀ (x : B p N k) (hx : x ∉ lower p N k s) (hy : T x ∉ lower p N k s) (u : Fin n → ℂ),
    U ⟨T x,hy⟩ (WithLp.toLp 2 (fun j => χ j * u j)) = U ⟨x,hx⟩ (WithLp.toLp 2 u)

variable {i : Fin n} {a : B p N k → Fin n → ℂ} {ρ : B p N k → ℝ}
  {U : Frame (lower p N k s) n}

theorem rep_invariant (hz : ∀ x, ρ x = 0 ↔ x ∈ lower p N k s)
    {T : B p N k → B p N k} {χ : Fin n → ℂ} (hr : ∀ x, ρ (T x) = ρ x)
    (ha : ∀ x j, a (T x) j = χ j * a x j) (hU : Cancels U T χ) (x : B p N k) :
    rep s ρ U a (T x) = rep s ρ U a x := by
  have he : T x ∈ lower p N k s ↔ x ∈ lower p N k s := by
    rw [← hz (T x), ← hz x, hr]
  unfold rep
  by_cases hx : x ∈ lower p N k s
  · rw [scalar_mem (he.mpr hx), scalar_mem hx]
  have hy := mt he.mp hx
  rw [scalar_out hy, scalar_out hx, hr, funext (ha x), hU x hx hy]

/-- Data for transfer in the first coordinate. The initial map avoids
north off the top-dimensional cells. The contraction fixes the lower
skeleton and is invariant throughout under the second action. -/
theorem mixed (hsk : s < k) (ha : Continuous a)
    (hne : ∀ x, dim x.val.1.val + dim x.val.2.val < k → a x ≠ 0)
    (hfin : {x | x ∈ lower p N k s ∧ ∀ j, j ≠ i → a x j = 0}.Finite)
    (hr : Continuous ρ) (hp : ∀ x, 0 ≤ ρ x) (hz : ∀ x, ρ x = 0 ↔ x ∈ lower p N k s)
    (hU : Continuous (fun z : ↥((lower p N k s)ᶜ : Set (B p N k)) × E n => U z.1 z.2))
    (χL χR : C p → Fin n → ℂ) (hslot : ∀ g, χR g i = 1)
    (hrL : ∀ (g : C p) x, ρ (g • x) = ρ x) (hrR : ∀ g x, ρ (right g x) = ρ x)
    (haL : ∀ (g : C p) x j, a (g • x) j = χL g j * a x j)
    (haR : ∀ g x j, a (right g x) j = χR g j * a x j)
    (hUL : ∀ g, Cancels U (fun x => g • x) (χL g))
    (hUR : ∀ g, Cancels U (right g) (χR g)) :
    let f := rep s ρ U a
    Continuous f ∧ (∀ x, normSq (f x) = 1) ∧
    (∀ (g : C p) x, f (g • x) = f x) ∧ (∀ g x, f (right g x) = f x) ∧
    (∀ x, dim x.val.1.val + dim x.val.2.val < k → f x ≠ (0,1)) ∧
    ∃ H : B p N k × unitInterval → E n × ℝ, Continuous H ∧
      (∀ z, normSq (H z) = 1) ∧ (∀ g z, H (rightCyl g z) = H z) ∧
      (∀ x, H (x,0) = f x) ∧ (∀ x, H (x,1) = (0,-1)) ∧
      ∀ x, dim x.val.1.val + dim x.val.2.val ≤ s → ∀ t, H (x,t) = (0,-1) := by
  have h₀ : ∀ x ∈ lower p N k s, a x ≠ 0 := fun x hx => hne x (lt_of_le_of_lt hx hsk)
  obtain ⟨H,hH,hs,he,hu,hA,hrel⟩ := unit_slot_null ha h₀ hfin hr hp hz hU
  refine ⟨continuous_scalar hr hp hz hU continuous_id ha h₀, fun x => scalar_unit hp hz x (a x),
    fun g => rep_invariant hz (hrL g) (haL g) (hUL g),
    fun g => rep_invariant hz (hrR g) (haR g) (hUR g),
    fun x hx => scalar_ne_north (hne x hx) (hp x), H, hH, hu, ?_, hs, he, hA⟩
  intro g z
  exact hrel z.1 (right g z.1) (χR g) (hrR g z.1) (hslot g) (haR g z.1) (hUR g z.1) z.2

#print axioms rep_invariant
#print axioms mixed

end GrossCrossings.Directional.LensMixed44
