import GrossCrossings.Directional.LensRep33

/-! # Splitting a sum of cyclic characters into a trivial family

Each character uses one block of coordinates. The conjugate powers of
the sphere coordinates define the inclusion, and the powers divided by
their total squared norm give a left inverse on the block.
-/

noncomputable section
namespace GrossCrossings.Directional.LensSplit33

open LensSphere31 LensRep33
open scoped ComplexConjugate

variable {p : ℕ} {I : Type}

private def coord (x : S p) (m : ℕ) (j : Fin p) : ℂ := (x : E p) j ^ m

private theorem continuous_coord (m : ℕ) (j : Fin p) :
    Continuous (fun x : S p => coord x m j) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin p => ℂ) j).comp continuous_subtype_val).pow m

private def denom (x : S p) (m : ℕ) : ℝ := ∑ j, ‖coord x m j‖ ^ 2

private theorem denom_ne (x : S p) (m : ℕ) : (denom x m : ℂ) ≠ 0 := by
  have hx : ∃ j, (x : E p) j ≠ 0 := by
    by_contra! h
    exact ne_zero_of_mem_unit_sphere x (PiLp.ext h)
  obtain ⟨j, hj⟩ := hx
  have hn : coord x m j ≠ 0 := pow_ne_zero _ hj
  have hpos : 0 < denom x m :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hn) _⟩
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

private theorem continuous_denom (m : ℕ) :
    Continuous (fun x : S p => (denom x m : ℂ)) := by
  apply Complex.continuous_ofReal.comp
  unfold denom
  apply continuous_finsetSum
  exact fun j _ => (continuous_coord m j).norm.pow 2

private def embed (a : I → ℕ) (x : S p) : (I → ℂ) →ₗ[ℂ] (I × Fin p → ℂ) where
  toFun v ij := conj (coord x (a ij.1) ij.2) * v ij.1
  map_add' v w := by
    funext ij
    simp [mul_add]
  map_smul' c v := by
    funext ij
    simp [mul_left_comm]

private def retract (a : I → ℕ) (x : S p) : (I × Fin p → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun t i := (∑ j, coord x (a i) j * t (i, j)) / (denom x (a i) : ℂ)
  map_add' t s := by
    funext i
    simp [mul_add, Finset.sum_add_distrib, add_div]
  map_smul' c t := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_left_comm]

private theorem left_inv (a : I → ℕ) (x : S p) (v : I → ℂ) :
    retract a x (embed a x v) = v := by
  funext i
  change (∑ j, coord x (a i) j * (conj (coord x (a i) j) * v i)) /
    (denom x (a i) : ℂ) = v i
  rw [div_eq_iff (denom_ne x (a i)), mul_comm (v i)]
  simp only [denom, Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_mul,
    ← mul_assoc, Complex.mul_conj']

private theorem coord_smul [NeZero p] (w : C p) (x : S p) (m : ℕ) (j : Fin p) :
    coord (w • x) m j = (w.val : ℂ) ^ m * coord x m j := by
  simp only [coord, smul_val, PiLp.smul_apply, smul_eq_mul, mul_pow]

private theorem denom_smul [NeZero p] (w : C p) (x : S p) (m : ℕ) :
    denom (w • x) m = denom x m := by
  simp only [denom, coord_smul, norm_mul, norm_pow, norm_scalar, one_pow, one_mul]

/-- A continuous blockwise splitting compatible with the scalar action. -/
theorem split {p : ℕ} [NeZero p] {I : Type} [Fintype I] (a : I → ℕ) :
    ∃ (E : S p → ((I → ℂ) →ₗ[ℂ] (I × Fin p → ℂ)))
      (R : S p → ((I × Fin p → ℂ) →ₗ[ℂ] (I → ℂ))),
      Continuous (fun z : S p × (I → ℂ) => E z.1 z.2) ∧
      Continuous (fun z : S p × (I × Fin p → ℂ) => R z.1 z.2) ∧
      (∀ x v, R x (E x v) = v) ∧
      (∀ (w : C p) x v, E (w • x) (act a (w.val : ℂ) v) = E x v) ∧
      ∀ (w : C p) x v, R (w • x) v = act a (w.val : ℂ) (R x v) := by
  refine ⟨embed a, retract a, ?_, ?_, left_inv a, ?_, ?_⟩
  · apply continuous_pi
    intro ij
    exact ((continuous_coord (a ij.1) ij.2).comp continuous_fst).star.mul
      ((continuous_apply ij.1).comp continuous_snd)
  · apply continuous_pi
    intro i
    change Continuous (fun z : S p × (I × Fin p → ℂ) =>
      (∑ j, coord z.1 (a i) j * z.2 (i, j)) / (denom z.1 (a i) : ℂ))
    refine Continuous.div ?_ ((continuous_denom (a i)).comp continuous_fst)
      (fun z => denom_ne z.1 (a i))
    apply continuous_finsetSum
    intro j _
    exact ((continuous_coord (a i) j).comp continuous_fst).mul
      ((continuous_apply (i, j)).comp continuous_snd)
  · intro w x v
    funext ij
    change conj (coord (w • x) (a ij.1) ij.2) * ((w.val : ℂ) ^ a ij.1 * v ij.1) =
      conj (coord x (a ij.1) ij.2) * v ij.1
    rw [coord_smul, map_mul, mul_mul_mul_comm, Complex.conj_mul', norm_pow, norm_scalar,
      one_pow, Complex.ofReal_one, one_pow, one_mul]
  · intro w x t
    funext i
    change (∑ j, coord (w • x) (a i) j * t (i, j)) / (denom (w • x) (a i) : ℂ) =
      (w.val : ℂ) ^ a i * ((∑ j, coord x (a i) j * t (i, j)) / (denom x (a i) : ℂ))
    simp only [coord_smul, denom_smul, ← mul_div_assoc, Finset.mul_sum, mul_assoc]

#print axioms split
end GrossCrossings.Directional.LensSplit33
