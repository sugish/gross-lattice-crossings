import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Covering.Quotient

/-!
# The scalar lens space of order three

The cube roots of unity act on the unit sphere of complex n-space.
Every point has trivial stabilizer, so the orbit projection is a covering.
-/

noncomputable section

namespace GrossCrossings.Directional.LensSphere30

abbrev C := rootsOfUnity 3 ℂ
abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev S (n : ℕ) := ↥(Metric.sphere (0 : E n) 1)

variable {n : ℕ}

theorem norm_scalar (c : C) : ‖(c.val : ℂ)‖ = 1 :=
  Complex.norm_eq_one_of_mem_rootsOfUnity c.property

/-- The ambient real-linear isometry inducing the action. -/
def scalarIso (c : C) : E n ≃ₗᵢ[ℝ] E n where
  toLinearEquiv := (c.val • LinearEquiv.refl ℂ (E n)).restrictScalars ℝ
  norm_map' x := by
    change ‖(c.val : ℂ) • x‖ = ‖x‖
    rw [norm_smul, norm_scalar, one_mul]

@[simp] theorem scalarIso_apply (c : C) (x : E n) :
    scalarIso c x = (c.val : ℂ) • x := rfl

instance : MulAction C (S n) where
  smul c x := ⟨scalarIso c (x : E n), mem_sphere_zero_iff_norm.mpr (by
    rw [LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.property)⟩
  one_smul x := by
    apply Subtype.ext
    exact one_smul ℂ (x : E n)
  mul_smul c d x := by
    apply Subtype.ext
    exact mul_smul (c.val : ℂ) (d.val : ℂ) (x : E n)

@[simp] theorem smul_val (c : C) (x : S n) :
    (↑(c • x) : E n) = (c.val : ℂ) • (x : E n) := rfl

instance : ContinuousConstSMul C (S n) where
  continuous_const_smul c :=
    ((scalarIso (n := n) c).continuous.comp continuous_subtype_val).subtype_mk _

instance : IsCancelSMul C (S n) := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro c x h
  have hx : (x : E n) ≠ 0 := by
    have hn : ‖(x : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    exact norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  apply Subtype.ext
  apply Units.ext
  apply smul_left_injective ℂ hx
  change (c.val : ℂ) • (x : E n) = (1 : ℂ) • (x : E n)
  rw [← smul_val, h, one_smul]

/-- For n positive this is the scalar lens space of real dimension 2n−1. -/
abbrev L (n : ℕ) := Quotient (MulAction.orbitRel C (S n))

theorem covering (n : ℕ) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel C (S n))) C :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

#print axioms scalarIso
#print axioms smul_val
#print axioms covering

end GrossCrossings.Directional.LensSphere30
