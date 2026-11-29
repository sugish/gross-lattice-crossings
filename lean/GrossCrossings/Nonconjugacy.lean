import GrossCrossings.OrderIsomorphism
import GrossCrossings.OrderShells
import Mathlib.Algebra.Ring.Subring.Basic

/-! Ordinary Gross shells distinguish the two order types in each progression. -/

namespace GrossCrossings.Orders

private theorem maps_shell {f g : Family} {k n : ℤ}
    (e : RingModel (f.c k) f.u f.v ≃+* RingModel (g.c k) g.u g.v) :
    Set.MapsTo e (OrderShells.shell f k n) (OrderShells.shell g k n) := by
  rintro q ⟨⟨a, ha⟩, hn⟩
  exact ⟨⟨e a, (iso_project e a).symm.trans (congrArg e ha)⟩, (iso_trace_norm e q).2.symm.trans hn⟩

/-- Any order isomorphism induces a bijection on the full Gross shell. -/
theorem iso_shell_ncard {f g : Family} {k : ℤ}
    (e : RingModel (f.c k) f.u f.v ≃+* RingModel (g.c k) g.u g.v) (n : ℤ) :
    (OrderShells.shell f k n).ncard = (OrderShells.shell g k n).ncard := by
  apply Set.BijOn.ncard_eq (f := e)
  refine ⟨maps_shell e, e.injective.injOn, ?_⟩
  intro q hq
  exact ⟨e.symm q, maps_shell e.symm hq, e.apply_symm_apply q⟩

private theorem no_iso_of_difference {f g : Family} {k n : ℤ}
    (h : Family.difference f g k false n ≠ 0) :
    ¬ Nonempty (RingModel (f.c k) f.u f.v ≃+* RingModel (g.c k) g.u g.v) := by
  rintro ⟨e⟩
  have heq := iso_shell_ncard e n
  rw [OrderShells.shell_ncard, OrderShells.shell_ncard] at heq
  exact h (by simp [Family.difference, heq])

theorem no_isomorphism_mod14 (k : ℤ) (hp : 59 ≤ 15*k-1) :
    ¬ Nonempty (RingModel (Family.a14.c k) Family.a14.u Family.a14.v ≃+*
      RingModel (Family.b14.c k) Family.b14.u Family.b14.v) := by
  apply no_iso_of_difference (f := .a14) (g := .b14) (n := 4*k)
  rw [(Family.first_crossings_mod14 k hp false).1]
  decide

theorem no_isomorphism_mod11 (k : ℤ) (hp : 59 ≤ 15*k-4) :
    ¬ Nonempty (RingModel (Family.a11.c k) Family.a11.u Family.a11.v ≃+*
      RingModel (Family.b11.c k) Family.b11.u Family.b11.v) := by
  apply no_iso_of_difference (f := .a11) (g := .b11) (n := 4*k-1)
  rw [(Family.first_crossings_mod11 k hp false).1]
  decide

/-- Ring automorphism given by conjugation by an invertible element in the
ambient algebra. -/
def innerConjugation {B : Type*} [Ring B] (g : Bˣ) : B ≃+* B where
  toFun x := ↑g * x * ↑g⁻¹
  invFun x := ↑g⁻¹ * x * ↑g
  left_inv x := by simp [_root_.mul_assoc]
  right_inv x := by simp [_root_.mul_assoc]
  map_mul' x y := by simp [_root_.mul_assoc]
  map_add' x y := by simp [_root_.mul_add, _root_.add_mul]

/-- Conjugate subrings of any ambient ring are isomorphic. -/
theorem not_conjugate_of_not_isomorphic {B : Type*} [Ring B] {O O' : Subring B}
    (h : ¬ Nonempty (O ≃+* O')) :
    ¬ ∃ g : Bˣ, O.map (innerConjugation g).toRingHom = O' := by
  rintro ⟨g, hg⟩
  apply h
  exact ⟨((innerConjugation g).subringMap (s := O)).trans (RingEquiv.subringCongr hg)⟩

end GrossCrossings.Orders
