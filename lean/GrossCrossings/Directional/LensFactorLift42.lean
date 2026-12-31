import GrossCrossings.Directional.LensHomotopy42
import GrossCrossings.Directional.LensJoinAction41
import GrossCrossings.Directional.LensJoinDim41

/-! # Invariant homotopies on a single finite join skeleton -/

noncomputable section

namespace GrossCrossings.Directional.LensFactorLift42

open LensSphere31 LensJoinAction41 LensJoinDim41 LensNormalize39

/-- The skeleton of the join on which the initial representative is given. -/
abbrev X (p N m : ℕ) [Fintype (C p)] := {x : J p N // dim x.val ≤ m}

variable {p N m k : ℕ} [Fintype (C p)]

/-- The part of the skeleton with prescribed homotopy. -/
def A (r : ℕ) : Set (X p N m) := {x | dim x.val.val ≤ r}

theorem closed_A (r : ℕ) : IsClosed (A (p := p) (N := N) (m := m) r) :=
  isClosed_dim_le (W := fun x : X p N m => x.val.val)
    (continuous_subtype_val.comp continuous_subtype_val) r

theorem dim_act (a : C p) (x : J p N) : dim (act a x).val = dim x.val :=
  dim_equiv (Equiv.mulLeft a) (act_apply a x)

/-- Translation of all labels preserves the skeleton. -/
def translate (a : C p) (x : X p N m) : X p N m :=
  ⟨act a x.val, (dim_act a x.val).trans_le x.property⟩

theorem continuous_translate (a : C p) :
    Continuous (translate (N := N) (m := m) a) :=
  ((continuous_act a).comp continuous_subtype_val).subtype_mk _

theorem translate_mem (a : C p) {x : X p N m} {r : ℕ} (hx : x ∈ A r) :
    translate a x ∈ A r :=
  (dim_act a x.val).trans_le hx

local instance : MulAction (C p) (X p N m) where
  smul := translate
  one_smul x := Subtype.ext (act_one x.val)
  mul_smul a b x := Subtype.ext (act_mul a b x.val)

local instance : ContinuousConstSMul (C p) (X p N m) where
  continuous_const_smul := continuous_translate

/-- Extend an invariant homotopy from the lower skeleton, fixing its trace
there and the initial representative on the entire skeleton. -/
theorem extend (r : ℕ)
    {f : X p N m → E k × ℝ} {H : X p N m × unitInterval → E k × ℝ}
    (hf : Continuous f) (hu : ∀ x, normSq (f x) = 1)
    (he : ∀ (a : C p) x, f (translate a x) = f x)
    (hh : ContinuousOn H {z | z.1 ∈ A r})
    (hv : ∀ x ∈ A r, ∀ t, normSq (H (x,t)) = 1)
    (hg : ∀ (a : C p) x, x ∈ A r → ∀ t, H (translate a x,t) = H (x,t))
    (h0 : ∀ x ∈ A r, H (x,0) = f x) :
    ∃ K : X p N m × unitInterval → E k × ℝ, Continuous K ∧ (∀ z, normSq (K z) = 1) ∧
      (∀ (a : C p) x t, K (translate a x,t) = K (x,t)) ∧ (∀ x, K (x,0) = f x) ∧
      ∀ x ∈ A r, ∀ t, K (x,t) = H (x,t) :=
  LensHomotopy42.extend (G := C p) (closed_A r) (fun a _ hx => translate_mem a hx)
    hf hu he hh hv hg h0

#print axioms extend

end GrossCrossings.Directional.LensFactorLift42
