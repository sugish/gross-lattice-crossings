import GrossCrossings.IntegralNorm
import GrossCrossings.Maximality
import GrossCrossings.RankFour

/-! Maximality of the four Clifford orders as subrings of the common rational algebra. -/

namespace GrossCrossings.AmbientMaximal

open Ambient Maximality

/-- A unital subring that is a full, finitely generated integral lattice. -/
def IsOrder {p : ℤ} (S : Subring (AlgebraAt p)) : Prop :=
  Module.Finite ℤ S ∧ Submodule.span ℚ (S : Set (AlgebraAt p)) = ⊤

/-- Maximality for inclusion among all orders in the given rational algebra. -/
def IsMaximalOrder {p : ℤ} (S : Subring (AlgebraAt p)) : Prop :=
  IsOrder S ∧ ∀ T : Subring (AlgebraAt p), S ≤ T → IsOrder T → T = S

theorem familyOrder_isOrder {p : ℤ} (f : Family) (k : ℤ) (hfk : f.p k = p) :
    IsOrder (familyOrder f k hfk) :=
  ⟨familyOrder_finite f k hfk, familyOrder_span f k hfk⟩

/-- The reduced norm in arbitrary rational Clifford coordinates. -/
theorem norm_coordinates {p c u v : ℤ} (hd : Orders.redDisc c u v = p)
    (a : Coordinates) :
    ((coordinates p u v a) * star (coordinates p u v a)).re = rationalNorm c u v a := by
  subst p
  rw [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  simp [coordinates, rationalNorm, normForm, Orders.redDisc]
  ring

/-- Maximality holds even against additive overgroups once the reduced norm is integral. -/
theorem familyOrder_maximal_additive {p : ℕ} (hp : p.Prime) (hs : 59 ≤ p)
    (hr : p % 15 = 11 ∨ p % 15 = 14) (f : Family) (k : ℤ) (hfk : f.p k = (p : ℤ))
    (A : AddSubgroup (AlgebraAt (p : ℤ))) (hA : (familyOrder f k hfk).toAddSubgroup ≤ A)
    (hN : ∀ x ∈ A, IntegralCoord ((x * star x).re)) :
    A = (familyOrder f k hfk).toAddSubgroup := by
  let e := coordinateEquiv (p : ℤ) f.u f.v
  let B := A.comap e.toAddMonoidHom
  have hi : integralLattice ≤ B := by
    intro a ha
    apply hA
    apply (coordinates_mem_familyOrder_iff f k hfk a).2
    exact fun i => (ha i).imp fun _ h => h.symm
  have hd := (Orders.family_redDisc f k).trans hfk
  have he : B = integralLattice := maximal_in_families hp hs hr _ _ _ hd B hi
    (fun a ha => (norm_coordinates hd a) ▸ hN (e a) ha)
  apply le_antisymm _ hA
  intro x hx
  obtain ⟨a, rfl⟩ := e.surjective x
  have hb : a ∈ B := hx
  rw [he] at hb
  exact (coordinates_mem_familyOrder_iff f k hfk a).2 fun i => (hb i).imp fun _ h => h.symm

/-- No order properly contains a family order in the common rational quaternion algebra. -/
theorem familyOrder_maximal {p : ℕ} (hp : p.Prime) (hs : 59 ≤ p)
    (hr : p % 15 = 11 ∨ p % 15 = 14) (f : Family) (k : ℤ) (hfk : f.p k = (p : ℤ)) :
    IsMaximalOrder (familyOrder f k hfk) := by
  refine ⟨familyOrder_isOrder f k hfk, ?_⟩
  intro T hT horder
  let : Module.Finite ℤ T := horder.1
  have he := familyOrder_maximal_additive hp hs hr f k hfk T.toAddSubgroup hT
    (fun x hx => OrderNorm.reducedNorm_integral T x hx)
  exact SetLike.ext fun x => SetLike.ext_iff.mp he x

end GrossCrossings.AmbientMaximal
