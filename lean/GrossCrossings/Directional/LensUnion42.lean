import GrossCrossings.Directional.LensSphere31
import Mathlib.Topology.UnitInterval

/-! # Pasting the initial section to a homotopy on a closed subset -/

noncomputable section

namespace GrossCrossings.Directional.LensUnion42

open LensSphere31

variable {X : Type} {k : ℕ}

def base (A : Set X) : Set (X × unitInterval) :=
  {z | z.1 ∈ A ∨ z.2 = 0}

def paste (f : X → E k × ℝ) (H : X × unitInterval → E k × ℝ)
    (z : X × unitInterval) : E k × ℝ :=
  if z.2 = 0 then f z.1 else H z

@[simp] theorem paste_zero (f : X → E k × ℝ) (H : X × unitInterval → E k × ℝ) (x : X) :
    paste f H (x, 0) = f x := by simp [paste]

variable {A : Set X} {f : X → E k × ℝ} {H : X × unitInterval → E k × ℝ}

theorem paste_mem (h0 : ∀ x ∈ A, H (x, 0) = f x) {x : X} (hx : x ∈ A)
    (t : unitInterval) : paste f H (x, t) = H (x, t) := by
  by_cases ht : t = 0
  · subst t
    exact (paste_zero f H x).trans (h0 x hx).symm
  · exact if_neg ht

variable [TopologicalSpace X]

theorem closed_base (ha : IsClosed A) : IsClosed (base A) := by
  have hA : IsClosed {z : X × unitInterval | z.1 ∈ A} := ha.preimage continuous_fst
  have hZ : IsClosed {z : X × unitInterval | z.2 = 0} :=
    isClosed_eq continuous_snd continuous_const
  exact hA.union hZ

theorem continuous_paste (ha : IsClosed A) (hf : Continuous f)
    (hh : ContinuousOn H {z | z.1 ∈ A}) (h0 : ∀ x ∈ A, H (x, 0) = f x) :
    ContinuousOn (paste f H) (base A) := by
  have hA : ContinuousOn (paste f H) {z | z.1 ∈ A} :=
    hh.congr fun z hz => paste_mem h0 hz z.2
  have hZ : ContinuousOn (paste f H) {z | z.2 = 0} := by
    apply (hf.comp continuous_fst).continuousOn.congr
    intro z hz
    exact if_pos hz
  exact hA.union_of_isClosed hZ (ha.preimage continuous_fst)
    (isClosed_eq continuous_snd continuous_const)

#print axioms closed_base
#print axioms continuous_paste
#print axioms paste_zero
#print axioms paste_mem

end GrossCrossings.Directional.LensUnion42
