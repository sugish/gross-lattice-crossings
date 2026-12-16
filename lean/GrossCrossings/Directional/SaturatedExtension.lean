import GrossCrossings.Directional.GeometryShape
import GrossCrossings.Directional.SaturatedBasis

/-!
# Transport of a saturated pair into a marked polar matrix

For a determinant-one basis with columns v,w,z, the inverse basis
matrix is its integral adjugate. Congruence by this inverse in the
polar model induces the forward basis change on the Gross Gram matrix.
-/

open Matrix

namespace GrossCrossings.Directional

open WitnessBridge

namespace SaturatedExtension

private theorem polar_symm (k b e c x y : ℤ) :
    (polar k b e c x y)ᵀ = polar k b e c x y := by
  ext i j
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> rfl

/-- The change of polar coordinates preserves integrality and even diagonals. -/
private theorem even_congruence (S : Mat) (k b e c x y : ℤ) :
    ∃ i A B C X Y : ℤ, S * polar k b e c x y * Sᵀ = polar i A B C X Y := by
  let N := polar k b e c x y
  let M := S * N * Sᵀ
  have hs : Mᵀ = M := by
    dsimp only [M, N]
    rw [transpose_mul, transpose_transpose, transpose_mul, polar_symm, Matrix.mul_assoc]
  have hswap (i j : Fin 3) : M j i = M i j :=
    congrArg (fun P : Mat => P i j) hs
  let f (i : Fin 3) := b*(S i 0)^2 + c*(S i 1)^2 + k*(S i 2)^2 +
    e*S i 0*S i 1 + x*S i 0*S i 2 + y*S i 1*S i 2
  have he (i : Fin 3) : M i i = 2 * f i := by
    simp only [M, N, f, polar, Matrix.mul_apply, Fin.sum_univ_three,
      transpose_apply, Matrix.cons_val, Matrix.of_apply]
    ring
  refine ⟨f 2, f 0, M 0 1, f 1, M 0 2, M 1 2, ?_⟩
  change M = _
  ext i j
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
    first | rfl | exact he _ | exact hswap _ _

/-- In three dimensions the second adjugate is the original matrix
times its determinant. This identity avoids division in the transport. -/
private theorem transport {R : Mat} (hR : R.det = 1) (N : Mat) :
    (R.adjugate * N * R.adjugateᵀ).det = N.det ∧
    (R.adjugate * N * R.adjugateᵀ).adjugate = Rᵀ * N.adjugate * R := by
  constructor
  · rw [det_mul, det_mul, det_transpose, det_adjugate, hR, one_pow, one_mul, mul_one]
  · rw [adjugate_mul_distrib, adjugate_mul_distrib, ← adjugate_transpose,
      adjugate_adjugate', hR, one_pow, one_smul, Matrix.mul_assoc]

private def columns (v w z : Point) : Mat :=
  !![v.1,w.1,z.1; v.2.1,w.2.1,z.2.1; v.2.2,w.2.2,z.2.2]

private theorem marked {N : Mat} {v w : Point} {a : ℤ} (z : Point)
    (hs : Nᵀ = N) (hr : restriction N v w a) :
    let R := columns v w z
    let G := Rᵀ * N.adjugate * R
    (G 1 1,G 0 0,G 0 1) = (norm N w,norm N v,a) := by
  have hsymm : N.adjugateᵀ = N.adjugate := by rw [adjugate_transpose, hs]
  have swap (i j : Fin 3) : N.adjugate j i = N.adjugate i j :=
    congrArg (fun P : Mat => P i j) hsymm
  have h := hr 1 1
  simp only [one_smul, WitnessBridge.norm, Glue.value, Prod.fst_add, Prod.snd_add,
    swap 0 1, swap 0 2, swap 1 2] at h
  simp only [columns, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply,
    Matrix.cons_val, Matrix.of_apply, WitnessBridge.norm, Glue.value,
    swap 0 1, swap 0 2, swap 1 2, Prod.mk.injEq]
  exact ⟨by ring, by ring, by linarith only [h]⟩

/-- Once the first two columns are fixed, any determinant-one completion
gives a polar model with the required ordered Gram data. -/
theorem of_columns {p : ℕ} {N : Mat} {v w z : Point} {a : ℤ}
    (hn : Admissible p N) (hr : restriction N v w a)
    (hR : (!![v.1,w.1,z.1; v.2.1,w.2.1,z.2.1; v.2.2,w.2.2,z.2.2] : Mat).det = 1) :
    ∃ (i A B C x y : ℤ) (R : Mat),
      (polar i A B C x y).det = 2*(p:ℤ) ∧
      markedGram (polar i A B C x y) = (norm N w,norm N v,a) ∧
      (polar i A B C x y).adjugate = Rᵀ * N.adjugate * R := by
  obtain ⟨hd, ⟨k,b,e,c,x,y,rfl⟩, _⟩ := hn
  let R := columns v w z
  change R.det = 1 at hR
  obtain ⟨i,A,B,C,X,Y,he⟩ := even_congruence R.adjugate k b e c x y
  obtain ⟨hdet,hadj⟩ := transport hR (polar k b e c x y)
  rw [he] at hdet hadj
  refine ⟨i,A,B,C,X,Y,R,hdet.trans hd,?_,hadj⟩
  rw [markedGram,hadj]
  exact marked z (polar_symm k b e c x y) hr

end SaturatedExtension

/-- The first vector is primitive and the pair is saturated modulo that
vector. No further positivity or primality assumption is needed here. -/
theorem saturatedExtension (p : ℕ) : SaturatedExtension p := by
  intro N hn v w a hv _ hr _ hfree
  obtain ⟨z,hz⟩ := saturated_basis hv hfree
  exact SaturatedExtension.of_columns (z := z) hn hr hz

end GrossCrossings.Directional
