import GrossCrossings.Directional.LensSphere31
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.UnitInterval

/-!
# Affine shifts at a single tag

The coefficients are vectors in the output representation. Both move
together under the difference character supplied by the scalar tag.
-/

namespace GrossCrossings.Directional.LensTilt37
open LensSphere31
noncomputable section
abbrev Base (q : ℕ) := S q × S q
abbrev Space (q : ℕ) := E q × E q
abbrev PathBase (q : ℕ) := Base q × unitInterval

variable {q k p : ℕ} [NeZero p]

def atTime (g : Space q × ℝ → E k) (z : PathBase q) : E k :=
  g (((z.1.1 : E q), (z.1.2 : E q)), (z.2 : ℝ))

def correct (p : ℕ) [NeZero p] (g : Space q × ℝ → E k) : Prop :=
  ∀ (a b : C p) (x y : S q) (t : unitInterval),
    atTime g ((a • x,b • y),t) = ((a⁻¹*b).val : ℂ) • atTime g ((x,y),t)

def tilt (T : Space q → ℂ) (g : Space q × ℝ → E k) (ab : E k × E k)
    (z : Space q × ℝ) : E k :=
  g z + T z.1 • (ab.1 + z.2 • ab.2)

variable {T : Space q → ℂ} {g : Space q × ℝ → E k}

theorem smooth (ht : ContDiff ℝ 1 T) (hg : ContDiff ℝ 1 g) (ab : E k × E k) :
    ContDiff ℝ 1 (tilt T g ab) :=
  hg.add ((ht.comp contDiff_fst).smul
    (contDiff_const.add (contDiff_snd.smul contDiff_const)))

theorem equivariant
    (ht : ∀ (a b : C p) (x y : S q),
      T (↑(a • x), ↑(b • y)) = ((a⁻¹*b).val:ℂ) * T (x,y))
    (hg : correct p g) (ab : E k × E k) : correct p (tilt T g ab) := by
  intro a b x y t
  simp only [atTime, tilt, ht, mul_smul, smul_add]
  have h := hg a b x y t
  unfold atTime at h
  rw [h]

theorem evaluation (hg : Continuous g) : Continuous (atTime g) := by
  unfold atTime
  fun_prop

theorem joint (ht : Continuous T) (hg : Continuous g) :
    Continuous (Function.uncurry (fun ab => atTime (tilt T g ab))) := by
  unfold Function.uncurry atTime tilt
  fun_prop

@[simp] theorem tilt_zero (T : Space q → ℂ) (g : Space q × ℝ → E k) :
    tilt T g 0 = g := by
  funext z
  simp [tilt]

end
end GrossCrossings.Directional.LensTilt37
