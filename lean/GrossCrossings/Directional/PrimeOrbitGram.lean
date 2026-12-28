import GrossCrossings.Directional.CubicBoxFamily
import GrossCrossings.Directional.CubicBoxOrbit

/-! # A short Gross triple supplies an even matrix of determinant 2p

The integral change of columns starts out with arbitrary nonzero
determinant. The length bound forces its absolute determinant to be one.
Using its adjugate to change the Clifford matrix preserves evenness.
-/

namespace GrossCrossings.Directional.PrimeOrbit

open CubicBox GrossModel OrderGram OrderPresentation Lemma52

noncomputable section

variable {p : ℕ} {h : ℝ} {M X G : ZMat}

def radiusSq (h : ℝ) (p : ℕ) := (2*(p : ℝ))^(2/3 : ℝ) * Real.exp (2*h/3)

/-- Conditions on a candidate matrix M. Its cofactor matrix is the Gram
matrix. No basis or multiplicity hypothesis is part of the definition. -/
structure Window (h : ℝ) (p : ℕ) (M : ZMat) : Prop where
  sym : M.IsSymm
  even : ∀ i, Even (M i i)
  det : M.det = 2*(p : ℤ)
  pos : ∀ i, 0 < M.adjugate i i
  minor : ∀ i j, i ≠ j → M.adjugate i j ^ 2 ≤ M.adjugate i i * M.adjugate j j
  upper : ∀ i, (M.adjugate i i : ℝ) ≤ radiusSq h p

private theorem exp_upper (h0 : 0 ≤ h) (h1 : 4*h ≤ 1) :
    Real.exp (2*h/3) ≤ 1+h := by
  refine (Real.exp_bound_div_one_sub_of_interval (by linarith) (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1 - 2*h/3)]
  linarith only [h0, mul_le_mul_of_nonneg_left h1 h0]

private theorem scale (hp : 0 < p) (h0 : 0 ≤ h) (h1 : 4*h ≤ 1) :
    ∃ t : ℝ, 0 < t ∧ t^3 = 2*(p : ℝ) ∧ radiusSq h p ≤ t^2*(1+h) := by
  refine ⟨(2*(p : ℝ))^(1/3 : ℝ), by positivity, ?_, ?_⟩
  · rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 2*(p : ℝ))]
    norm_num
  · rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 2*(p : ℝ))]
    norm_num
    unfold radiusSq
    exact mul_le_mul_of_nonneg_left (exp_upper h0 h1) (by positivity)

theorem radiusSq_lt (hp : 64 ≤ p) (h0 : 0 ≤ h) (h1 : 4*h ≤ 1) :
    radiusSq h p < p := by
  obtain ⟨t,ht,htp,hu⟩ := scale (p := p) (by omega) h0 h1
  have hp' : (64 : ℝ) ≤ p := by exact_mod_cast hp
  have ht4 : 4 ≤ t := by
    by_contra! hc
    linarith only [htp,hp',pow_le_pow_left₀ ht.le hc.le 3]
  exact hu.trans_lt (by linarith only [htp,sq_pos_of_pos ht,
    mul_le_mul_of_nonneg_left h1 (sq_nonneg t),
    mul_le_mul_of_nonneg_right ht4 (sq_nonneg t)])

private theorem index (hp : 0 < p) (h0 : 0 ≤ h) (h1 : 4*h ≤ 1)
    (hx : X.det ≠ 0) (hd : G.det = (2*(p : ℤ)*(X.det.natAbs : ℤ))^2)
    (hs : ∀ i j, G i j = G j i) (hb : ∀ i, 0 < G i i)
    (hm : ∀ i j, i ≠ j → (G i j)^2 ≤ G i i * G j j)
    (hu : ∀ i, (G i i : ℝ) ≤ radiusSq h p) : X.det ^ 2 = 1 := by
  obtain ⟨t,ht,htp,hr⟩ := scale hp h0 h1
  have hn := normalized_det ht htp hd
  have hk : X.det.natAbs = 1 := by
    refine short_index_one (Int.natAbs_pos.mpr hx) hn ?_ ?_ ?_ ?_ h1
    · intro i j
      rw [normalized_apply,normalized_apply,hs i j]
    · intro i
      rw [normalized_apply]
      exact mul_pos (by positivity) (by exact_mod_cast hb i)
    · intro i j hij
      simp only [normalized_apply, mul_pow]
      rw [mul_mul_mul_comm ((t^2)⁻¹) (G i i : ℝ), ← sq]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm i j hij) (sq_nonneg _)
    · intro i
      rw [normalized_apply, inv_mul_le_iff₀ (pow_pos ht 2)]
      exact (hu i).trans hr
  rw [← Int.natAbs_sq,hk,Nat.cast_one,one_pow]

/-- The adjugate of an integral change of basis acts on the Clifford
matrix, and the original change of basis acts on its adjugate. -/
theorem changed (hM : M.IsSymm) (he : ∀ i, Even (M i i))
    (hx : X.det ^ 2 = 1) :
    ∃ A : ZMat, A.IsSymm ∧ (∀ i, Even (A i i)) ∧ A.det = M.det ∧
      A.adjugate = X.transpose * M.adjugate * X := by
  let Y := X.adjugate.transpose
  refine ⟨Y.transpose * M * Y, ?_, ?_, ?_, ?_⟩
  · show (Y.transpose * M * Y).transpose = _
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      hM.eq,Matrix.mul_assoc]
  · intro i
    rw [triple_entry]
    exact Plane.even_self M hM he _
  · simp [Y, Matrix.det_mul, Matrix.det_adjugate, hx]
  · have hy : X.adjugate.adjugate = X.det • X := by
      simpa only [Fintype.card_fin, Nat.reduceSub, pow_one] using X.adjugate_adjugate'
    simp only [Y, Matrix.transpose_transpose, Matrix.adjugate_mul_distrib,
      ← Matrix.adjugate_transpose, hy, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hx, one_smul, Matrix.mul_assoc]

theorem of_columns (O : IntegralOrderBasis p) (hp : 0 < p)
    (h0 : 0 ≤ h) (h1 : 4*h ≤ 1) (hx : X.det ≠ 0)
    (hu : ∀ i, Quaternion.normSq ((O.presentation hp).point (X.col i)).val ≤ radiusSq h p) :
    ∃ M, Window h p M := by
  obtain ⟨A,ha,he,hd,hc⟩ := O.clifford_gram hp
  let G := X.transpose * integralGram O.T * X
  have hs (i j) : G i j = G j i := by
    unfold G
    rw [triple_entry,triple_entry]
    exact (O.presentation hp).symmetric _ _
  have hb (i) : 0 < G i i := by
    unfold G
    rw [triple_entry]
    exact (O.presentation hp).positive _ ((Matrix.linearIndependent_cols_of_det_ne_zero hx).ne_zero i)
  have hm (i j) (_ : i ≠ j) : (G i j)^2 ≤ G i i * G j j := by
    simp only [G,triple_entry]
    exact Lines.gram_cauchy _ (O.presentation hp).symmetric (O.presentation hp).positive _ _
  have hu' (i) : (G i i : ℝ) ≤ radiusSq h p := by
    unfold G
    rw [triple_entry]
    have hi := hu i
    rw [← (O.presentation hp).norm_cast] at hi
    exact hi
  have hdet : (integralGram O.T).det = (2*(p : ℤ))^2 := by
    rw [← hc, Matrix.det_adjugate, Fintype.card_fin, hd]
  have hi := index hp h0 h1 hx (triple_det X hdet) hs hb hm hu'
  obtain ⟨M,hM,hE,hD,hA⟩ := changed ha he hi
  rw [hc] at hA
  exact ⟨M,hM,hE,hD.trans hd,by rw [hA]; exact hb,by rw [hA]; exact hm,by rw [hA]; exact hu'⟩

/-- The input consists of three actual Gross points. -/
theorem of_shortGross (hp : 0 < p) (h0 : 0 ≤ h) (h1 : 4*h ≤ 1) (hg : ShortGross h p) :
    ∃ M, Window h p M := by
  obtain ⟨O,z,hli,hu⟩ := hg
  let E := (O.presentation hp).point
  let X : ZMat := Matrix.of fun j i => E.symm (z i) j
  have hz (i : Fin 3) : (E (X.col i)).val = (z i).val :=
    congrArg Subtype.val (E.apply_symm_apply (z i))
  have hx : X.det ≠ 0 := by
    apply det_ne_zero_of_gross_independent (O.presentation hp)
    change LinearIndependent ℝ (fun i => (E (X.col i)).val)
    simp_rw [hz]
    exact hli
  apply of_columns O hp h0 h1 hx
  intro i
  change Quaternion.normSq (E (X.col i)).val ≤ _
  rw [hz]
  exact hu i

end
end GrossCrossings.Directional.PrimeOrbit
