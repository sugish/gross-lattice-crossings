import GrossCrossings.Directional.LensSphere31

/-!
# Coordinate faces of scalar spheres

Deleting the initial zero coordinates identifies each face with a smaller
sphere. The formula also covers the empty face when `q ≤ i`.
-/

noncomputable section

namespace GrossCrossings.Directional.LensFace38

open LensSphere31

variable {q p i : ℕ}

def face {q : ℕ} (i : ℕ) : Set (S q) :=
  {x | ∀ a : Fin q, a.val < i → x.val a = 0}

theorem closed (q i : ℕ) : IsClosed (face (q := q) i) := by
  rw [face, Set.ofPred_forall]
  apply isClosed_iInter
  intro j
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro _
  exact isClosed_eq
    ((PiLp.continuous_apply 2 (fun _ : Fin q => ℂ) j).comp continuous_subtype_val)
    continuous_const

theorem stable [NeZero p] (i : ℕ) (a : C p) {x : S q} (hx : x ∈ face i) :
    a • x ∈ face i := by
  intro j hj
  rw [smul_val, PiLp.smul_apply, hx j hj, smul_zero]

instance [NeZero p] : MulAction (C p) ↥(face (q := q) i) where
  smul a x := ⟨a • x.val, stable i a x.property⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul a b x := Subtype.ext (mul_smul a b x.val)

@[simp] theorem face_smul_val [NeZero p] (a : C p) (x : ↥(face (q := q) i)) :
    (a • x).val = a • x.val := rfl

instance [NeZero p] : ContinuousConstSMul (C p) ↥(face (q := q) i) where
  continuous_const_smul a :=
    ((continuous_const_smul a).comp continuous_subtype_val).subtype_mk _

/-- The position of a remaining coordinate in the original sphere. -/
def slot (q i : ℕ) (j : Fin (q - i)) : Fin q := ⟨i + j.val, by omega⟩

private theorem slot_inj (q i : ℕ) : Function.Injective (slot q i) := by
  intro j k h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : i + j.val = i + k.val))

private def pad (q i : ℕ) (v : E (q - i)) : E q :=
  WithLp.toLp 2 (fun j => if h : i ≤ j.val then v ⟨j.val - i, by omega⟩ else 0)

private theorem pad_zero (v : E (q - i)) (j : Fin q) (hj : j.val < i) :
    pad q i v j = 0 := by
  simp only [pad, PiLp.toLp_apply, dif_neg (not_le.mpr hj)]

private theorem pad_slot (q i : ℕ) (v : E (q - i)) (j : Fin (q - i)) :
    pad q i v (slot q i j) = v j := by
  simp [pad, slot]

private theorem pad_norm (q i : ℕ) (v : E (q - i)) : ‖pad q i v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  symm
  refine Fintype.sum_of_injective (slot q i) (slot_inj q i) _ _ ?_ ?_
  · intro j hj
    have h : j.val < i := by
      by_contra! h
      exact hj ⟨⟨j.val - i, by omega⟩, Fin.ext (Nat.add_sub_of_le h)⟩
    rw [pad_zero v j h, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  · intro j
    rw [pad_slot]

private theorem pad_continuous (q i : ℕ) : Continuous (pad q i) := by
  unfold pad
  refine (PiLp.continuous_toLp 2 (fun _ : Fin q => ℂ)).comp (continuous_pi fun j => ?_)
  by_cases h : i ≤ j.val
  · simp only [dif_pos h]
    exact PiLp.continuous_apply 2 _ _
  · simp only [dif_neg h]
    exact continuous_const

private def tail (i : ℕ) (v : E q) : E (q - i) :=
  WithLp.toLp 2 (fun j => v (slot q i j))

private theorem pad_tail (x : ↥(face (q := q) i)) :
    pad q i (tail i x.val.val) = x.val.val := by
  apply PiLp.ext
  intro j
  rcases lt_or_ge j.val i with h | h
  · exact (pad_zero _ j h).trans (x.property j h).symm
  · let k : Fin (q - i) := ⟨j.val - i, by omega⟩
    have he : slot q i k = j := Fin.ext (Nat.add_sub_of_le h)
    rw [← he, pad_slot]
    rfl

private theorem tail_continuous (q i : ℕ) : Continuous (tail (q := q) i) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin (q - i) => ℂ)).comp
    (continuous_pi fun j => PiLp.continuous_apply 2 _ (slot q i j))

/-- Insert `i` initial zero coordinates, with coordinate deletion as inverse. -/
def homeomorph (q i : ℕ) : S (q - i) ≃ₜ ↥(face (q := q) i) where
  toFun x := ⟨⟨pad q i x.val, mem_sphere_zero_iff_norm.mpr
    ((pad_norm q i _).trans (mem_sphere_zero_iff_norm.mp x.property))⟩, pad_zero x.val⟩
  invFun x := ⟨tail i x.val.val, mem_sphere_zero_iff_norm.mpr (by
    rw [← pad_norm q i, pad_tail]
    exact mem_sphere_zero_iff_norm.mp x.val.property)⟩
  left_inv x := Subtype.ext (PiLp.ext (pad_slot q i x.val))
  right_inv x := Subtype.ext (Subtype.ext (pad_tail x))
  continuous_toFun := (((pad_continuous q i).comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((tail_continuous q i).comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

@[simp] theorem homeomorph_slot (q i : ℕ) (x : S (q - i)) (j : Fin (q - i)) :
    (homeomorph q i x).val.val (slot q i j) = x.val j := pad_slot q i x.val j

@[simp] theorem homeomorph_symm_apply (x : ↥(face (q := q) i)) (j : Fin (q - i)) :
    ((homeomorph q i).symm x).val j = x.val.val (slot q i j) := rfl

@[simp] theorem homeomorph_symm_smul [NeZero p] (a : C p) (x : ↥(face (q := q) i)) :
    (homeomorph q i).symm (a • x) = a • (homeomorph q i).symm x :=
  Subtype.ext (PiLp.ext fun _ => rfl)

@[simp] theorem homeomorph_smul [NeZero p] (q i : ℕ) (a : C p) (x : S (q - i)) :
    homeomorph q i (a • x) = a • homeomorph q i x := by
  apply (homeomorph q i).symm.injective
  rw [homeomorph_symm_smul, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

#print axioms closed
#print axioms stable
#print axioms homeomorph
#print axioms homeomorph_smul

end GrossCrossings.Directional.LensFace38
