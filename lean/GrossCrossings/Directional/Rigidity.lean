import GrossCrossings.Directional.GeometryShape
import GrossCrossings.Directional.RigiditySign
import GrossCrossings.Directional.RigidityTransport

/-!
# One-sided rigidity for three short basis norms

Choose separate representatives in the second lattice. Their column
matrix is not assumed to be invertible. The binary restriction
identities first recover the entries of its Gram matrix up to sign.
-/

open Matrix

namespace GrossCrossings.Directional
open WitnessBridge

namespace Rigidity

variable {p : ℕ} {M N : Mat}

private def col (R : Mat) (j : Fin 3) : Point := (R 0 j,R 1 j,R 2 j)

private theorem gram (N R : Mat) (i j : Fin 3) :
    (Rᵀ * N.adjugate * R) i j = pairing N (col R i) (col R j) := by
  simp only [col, pairing, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply]
  ring

private theorem diag (N R : Mat) (i : Fin 3) :
    (Rᵀ * N.adjugate * R) i i = norm N (col R i) :=
  gram N R i i

private theorem symmetric (h : Admissible p N) : N.adjugateᵀ = N.adjugate := by
  have e : Nᵀ = N := by
    obtain ⟨k,a,b,c,x,y,rfl⟩ := h.2.1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.adjugate_transpose, e]

private theorem area (h : Admissible p N) (v w : Point) :
    restriction N v w (pairing N v w) ∧
    4*(p:ℤ) ∣ norm N v * norm N w - pairing N v w ^ 2 := by
  obtain ⟨k,a,b,c,x,y,rfl⟩ := h.2.1
  constructor
  · intro i j
    simp only [WitnessBridge.norm, Glue.value, pairing, polar, Matrix.adjugate_fin_three,
      Matrix.cons_val, Matrix.of_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  · have he := adjugate_area k a b c x y v w
    dsimp only at he
    rw [he,h.1,show 2*(2*(p:ℤ)) = 4*(p:ℤ) by ring]
    exact dvd_mul_right _ _

private theorem entry (hp : 0 < p) (h : Admissible p N) (R : Mat)
    (hs : ∀ i, (Rᵀ * N.adjugate * R) i i < (p:ℤ)) (i j : Fin 3) :
    let A := Rᵀ * N.adjugate * R
    |A i j| < (p:ℤ) ∧ 4*(p:ℤ) ∣ A i i * A j j - A i j^2 := by
  dsimp only
  simp only [diag] at hs
  rw [diag, diag, gram]
  obtain ⟨hr,hd⟩ := area h (col R i) (col R j)
  exact ⟨abs_lt.mpr ((right_of_admissible hp h).small_pair hr (hs i) (hs j)), hd⟩

private theorem determinant (h : Admissible p N) :
    4*(p:ℤ) ∣ N.adjugate.det := by
  rw [Matrix.det_adjugate, h.1, Fintype.card_fin]
  exact ⟨p, by norm_num; ring⟩

theorem representatives (hp : p.Prime) (hm : Admissible p M) (hn : Admissible p N)
    (h : ∀ i : Fin 3, M.adjugate i i < (p:ℤ) ∧ represents N (M.adjugate i i)) :
    ∃ R : Mat, let A := M.adjugate
               let B := Rᵀ * N.adjugate * R
               Aᵀ = A ∧ Bᵀ = B ∧ (∀ i, A i i = B i i) ∧
               (∀ i j, A i j = B i j ∨ A i j = -B i j) ∧
               (∀ i j, |B i j| < (p:ℤ)) ∧ 4*(p:ℤ) ∣ A.det ∧ 4*(p:ℤ) ∣ B.det := by
  choose v hv using (fun i => show ∃ v : Point, norm N v = M.adjugate i i from (h i).2)
  let R : Mat := Matrix.of fun i j => ![(v j).1, (v j).2.1, (v j).2.2] i
  have hd : ∀ i, M.adjugate i i = (Rᵀ * N.adjugate * R) i i := by
    intro i
    rw [diag]
    exact (hv i).symm
  have small : ∀ i, ((1:Mat)ᵀ * M.adjugate * (1:Mat)) i i < (p:ℤ) := by
    simpa using fun i => (h i).1
  have hB := entry hp.pos hn R (fun i => (hd i).symm.trans_lt (h i).1)
  refine ⟨R,symmetric hm,?_,hd,?_,fun i j => (hB i j).1,determinant hm,?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, symmetric hn, Matrix.mul_assoc]
  · intro i j
    have hA : |M.adjugate i j| < (p:ℤ) ∧
        4*(p:ℤ) ∣ M.adjugate i i * M.adjugate j j - M.adjugate i j ^ 2 := by
      simpa using entry hp.pos hm (1:Mat) small i j
    apply short_sign (Nat.prime_iff_prime_int.mp hp) (by exact_mod_cast hp.pos)
      (abs_lt.mp hA.1) (abs_lt.mp (hB i j).1)
    have ha := hA.2
    rw [hd i,hd j] at ha
    have ht := dvd_sub (hB i j).2 ha
    rwa [sub_sub_sub_cancel_left] at ht
  · rw [det_mul,det_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (determinant hn) _) _

end Rigidity

/-- The three short basis norms may have been represented separately.
The sign lemma and the equal determinants force an integral isometry. -/
theorem short_basis_rigidity {p : ℕ} (hp : p.Prime) : ShortBasisRigidity p := by
  intro M N hm hn h
  obtain ⟨R,ha,hb,hd,hs,hsmall,da,db⟩ := Rigidity.representatives hp hm hn h
  obtain ⟨D,hD⟩ := rigidity_sign hp ha hb hd hs hsmall da db
  exact signed_gram_transport hp.pos hm.1 hn.1 hD

end GrossCrossings.Directional
