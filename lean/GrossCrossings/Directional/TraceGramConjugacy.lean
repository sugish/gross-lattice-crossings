import GrossCrossings.Directional.TraceGram

/-! # Rational orthogonal conjugacy of a marked pair

The two marked columns determine the rational matrix Q = W V⁻¹.
Its orthogonality comes from the ordinary Gram matrix. The trace
identity recovers the original matrices from their adjugates.
-/

namespace GrossCrossings.Directional.TraceGram
open Matrix

def overQ (V : M) : MQ := (Int.castRingHom ℚ).mapMatrix V

theorem weighted_eq (C V : M) :
    weighted C V = tr C • ordinary V - Vᵀ * C * V := by
  ext i j
  simp only [weighted, ordinary, tr, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val]
  ring

variable {C D V W : M}

theorem ordinary_congruence (hv : V.det ≠ 0) (he : ordinary V = ordinary W)
    (hg : weighted C V = weighted D W) : Vᵀ * C * V = Wᵀ * D * W := by
  have ht := trace_eq hv he hg
  rw [weighted_eq, weighted_eq, ht, he] at hg
  exact sub_right_inj.mp hg

theorem overQ_mul (C V : M) : overQ (C * V) = overQ C * overQ V :=
  map_mul _ _ _

theorem overQ_transpose (V : M) : overQ Vᵀ = (overQ V)ᵀ := rfl

theorem rational_conjugacy (hv : V.det ≠ 0) (he : ordinary V = ordinary W)
    (hg : weighted C V = weighted D W) :
    ∃ Q : MQ, Q * overQ V = overQ W ∧ Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      Qᵀ * overQ D * Q = overQ C ∧ Q * overQ C * Qᵀ = overQ D := by
  have hdet : (overQ V).det ≠ 0 := by
    rw [overQ, ← RingHom.map_det]
    change (V.det : ℚ) ≠ 0
    exact_mod_cast hv
  have hinv := Matrix.mul_nonsing_inv (overQ V) (isUnit_iff_ne_zero.mpr hdet)
  have hinv' := Matrix.nonsing_inv_mul (overQ V) (isUnit_iff_ne_zero.mpr hdet)
  have hinvt : ((overQ V)⁻¹)ᵀ * (overQ V)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hinv, transpose_one]
  have hE := congrArg overQ he
  simp only [ordinary, overQ_mul, overQ_transpose] at hE
  have hG := congrArg overQ (ordinary_congruence hv he hg)
  simp only [overQ_mul, overQ_transpose] at hG
  let Q := overQ W * (overQ V)⁻¹
  have hq : Q * overQ V = overQ W := by
    unfold Q
    rw [Matrix.mul_assoc, hinv', Matrix.mul_one]
  have hort : Qᵀ * Q = 1 := by
    unfold Q
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (overQ W)ᵀ,
      ← hE, Matrix.mul_assoc (overQ V)ᵀ, hinv, Matrix.mul_one, hinvt]
  have hort' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hort
  have hc : Qᵀ * overQ D * Q = overQ C := by
    unfold Q
    rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (overQ W)ᵀ, ← Matrix.mul_assoc ((overQ W)ᵀ * overQ D),
      ← hG, Matrix.mul_assoc (overQ V)ᵀ (overQ C),
      Matrix.mul_assoc (overQ V)ᵀ, Matrix.mul_assoc (overQ C), hinv, Matrix.mul_one,
      ← Matrix.mul_assoc, hinvt, Matrix.one_mul]
  refine ⟨Q, hq, hort, hort', hc, ?_⟩
  rw [← hc, ← Matrix.mul_assoc Q (Qᵀ * overQ D) Q,
    ← Matrix.mul_assoc Q Qᵀ (overQ D), hort', Matrix.one_mul,
    Matrix.mul_assoc, hort', Matrix.mul_one]

theorem rational_conjugacy_of_first_row (hv : V.det ≠ 0) (hc : C.det ≠ 0)
    (hd : C.det = D.det) (hg : weighted C V = weighted D W)
    (hf : ordinary V 0 0 = ordinary W 0 0) (hx : ordinary V 0 1 = ordinary W 0 1) :
    ∃ Q : MQ, Q * overQ V = overQ W ∧ Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      Qᵀ * overQ D * Q = overQ C ∧ Q * overQ C * Qᵀ = overQ D :=
  rational_conjugacy hv (ordinary_eq_of_first_row hv hc hd hg hf hx) hg

end GrossCrossings.Directional.TraceGram
