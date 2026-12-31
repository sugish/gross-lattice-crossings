import GrossCrossings.Directional.LensSmooth37
import GrossCrossings.Directional.LensTilt37
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Uniform accuracy during equivariant perturbation

Start with `approx` in the coordinates of `LensTilt37`. At each subsequent
perturbation use `isOpen_close` with the original field as the reference.
This preserves one fixed error tolerance independently of the number of tags.
-/

namespace GrossCrossings.Directional.LensFine39

open LensSphere31 LensTilt37

variable {p q n : ℕ} [NeZero p]

/-- A C¹ ambient approximation at any positive uniform tolerance. -/
theorem approx (V : PathBase q → E n) (hV : Continuous V)
    (he : ∀ (a b : C p) x y t,
      V ((a • x, b • y), t) = ((a⁻¹ * b).val : ℂ) • V ((x, y), t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Space q × ℝ → E n, ContDiff ℝ 1 g ∧
      (∀ z, dist (atTime g z) (V z) < ε) ∧ correct p g :=
  LensSmooth37.approx_lt V hV he hε

/-- Strict uniform closeness is open in a jointly continuous family.
Compactness is required only of the cylinder, not of the parameter space. -/
theorem isOpen_close (V : PathBase q → E n) (hV : Continuous V)
    {U : Type*} [TopologicalSpace U] {W : U → PathBase q → E n}
    (hW : Continuous (Function.uncurry W)) (ε : ℝ) :
    IsOpen {u : U | ∀ z, dist (W u z) (V z) < ε} := by
  let bad := {x : U × PathBase q | ε ≤ dist (W x.1 x.2) (V x.2)}
  have hbad : IsClosed bad :=
    isClosed_le continuous_const (hW.dist (hV.comp continuous_snd))
  have he : {u : U | ∀ z, dist (W u z) (V z) < ε} = (Prod.fst '' bad)ᶜ := by
    ext u
    constructor
    · rintro hu ⟨⟨v, z⟩, hz, rfl⟩
      exact (hu z).not_ge hz
    · intro hu z
      exact lt_of_not_ge fun hz => hu ⟨(u, z), hz, rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace bad hbad).isOpen_compl

/-- The parameter neighborhood for a single affine tilt. -/
theorem isOpen_tilt (V : PathBase q → E n) (hV : Continuous V)
    {T : Space q → ℂ} {g : Space q × ℝ → E n} (hT : Continuous T) (hg : Continuous g)
    (ε : ℝ) :
    IsOpen {ab : E n × E n | ∀ z, dist (atTime (tilt T g ab) z) (V z) < ε} :=
  isOpen_close V hV (LensTilt37.joint hT hg) ε

#print axioms approx
#print axioms isOpen_close
#print axioms isOpen_tilt

end GrossCrossings.Directional.LensFine39
