import GrossCrossings.Directional.TraceGramConjugacy
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # A small denominator forces a small off-diagonal entry

If neither coordinate in the first column of a rational orthogonal
change of frame vanishes, their integer numerators have absolute value
at least one. This turns an identity for the diagonal differences into
a bound linear in the denominator.
-/

namespace GrossCrossings.Directional.TraceGram
open Matrix

theorem twice_product {x y d : ℝ} (hx : 1 ≤ |x|) (hy : 1 ≤ |y|)
    (he : x^2+y^2=d^2) : d ≤ 2*|x*y| := by
  have hu : |x| ≤ |x*y| := by
    rw [abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) hy
  have hv : |y| ≤ |x*y| := by
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) hx
  have hd : d ≤ |x| + |y| := by
    by_contra! hbad
    have hsq := pow_lt_pow_left₀ hbad (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (by decide : (2:ℕ) ≠ 0)
    linarith only [hsq,he,sq_abs x,sq_abs y,mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  linarith only [hd,hu,hv]

theorem small_off_diagonal {x y d u H L A B : ℝ}
    (hd : 0 < d) (hx : 1 ≤ |x|) (hy : 1 ≤ |y|) (he : x^2+y^2=d^2)
    (ha : |A| ≤ H) (hb : |B| ≤ H) (hl : d ≤ L)
    (hid : 4*u*x*y = d^2*B - A*(x^2-y^2)) : |u| ≤ H*L := by
  have hn := (abs_nonneg A).trans ha
  have hdelta : |x^2-y^2| ≤ d^2 :=
    abs_le.mpr ⟨by linarith only [he,sq_nonneg x], by linarith only [he,sq_nonneg y]⟩
  have hu : 4 * |u| * |x*y| ≤ d^2*H + H*d^2 := by
    calc
      _ = |4*u*x*y| := by
        rw [mul_assoc (4*u), abs_mul (4*u), abs_mul 4, abs_of_pos (by norm_num : (0:ℝ) < 4)]
      _ ≤ _ := by
        rw [hid]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg d)]
        exact add_le_add (mul_le_mul_of_nonneg_left hb (sq_nonneg d))
          (mul_le_mul ha hdelta (abs_nonneg _) hn)
  apply le_trans _ (mul_le_mul_of_nonneg_left hl hn)
  apply (mul_le_mul_iff_left₀ hd).mp
  linarith only [hu, mul_le_mul_of_nonneg_left (twice_product hx hy he) (abs_nonneg u)]

def signedPermutation (Q : MQ) : Prop :=
  (Q 0 0 = 0 ∧ Q 1 1 = 0 ∧ (Q 0 1)^2 = 1 ∧ (Q 1 0)^2 = 1) ∨
  (Q 0 1 = 0 ∧ Q 1 0 = 0 ∧ (Q 0 0)^2 = 1 ∧ (Q 1 1)^2 = 1)

variable {Q : MQ}

theorem first_column_unit (ho : Qᵀ * Q = 1) : (Q 0 0)^2 + (Q 1 0)^2 = 1 := by
  have hh := congrArg (fun M : MQ => M 0 0) ho
  simpa only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    one_apply_eq, sq] using hh

theorem signed_of_axis (ho : Qᵀ * Q = 1) (ha : Q 0 0 = 0 ∨ Q 1 0 = 0) :
    signedPermutation Q := by
  have h1 := first_column_unit ho
  have hor : Q * Qᵀ = 1 := mul_eq_one_comm.mp ho
  have h2 := congrArg (fun M : MQ => M 0 0) hor
  have h3 := congrArg (fun M : MQ => M 1 1) hor
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    one_apply_eq, ← sq] at h2 h3
  rcases ha with h | h
  · rw [h] at h1 h2
    exact Or.inl ⟨h, sq_eq_zero_iff.mp (by linarith only [h1,h3]),
      by linarith only [h2], by linarith only [h1]⟩
  · rw [h] at h1 h3
    exact Or.inr ⟨sq_eq_zero_iff.mp (by linarith only [h1,h2]), h,
      by linarith only [h1], by linarith only [h3]⟩

variable {a b u a' b' u' x y d : ℤ} {H L : ℝ}

theorem column_contrast (ho : Qᵀ * Q = 1)
    (hc : Qᵀ * overQ (binary a b u) * Q = overQ (binary a' b' u')) :
    4*(u:ℚ)*Q 0 0*Q 1 0 = ((a':ℚ)-b') -
      ((a:ℚ)-b)*((Q 0 0)^2-(Q 1 0)^2) := by
  have hor : Q * Qᵀ = 1 := mul_eq_one_comm.mp ho
  have ht := congrArg Matrix.trace hc
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hor, Matrix.one_mul] at ht
  have hg := congrArg (fun M : MQ => M 0 0) hc
  simp [Matrix.trace, Matrix.diag, overQ, binary, Matrix.mul_apply,
    Fin.sum_univ_two, RingHom.mapMatrix_apply] at ht hg
  linear_combination 2*hg - ht - ((a:ℚ)+b)*first_column_unit ho

theorem cleared_column (ho : Qᵀ * Q = 1)
    (hc : Qᵀ * overQ (binary a b u) * Q = overQ (binary a' b' u'))
    (hd : 0 < d) (hx : Q 0 0 = (x:ℚ)/d) (hy : Q 1 0 = (y:ℚ)/d) :
    x^2+y^2=d^2 ∧ 4*u*x*y = d^2*(a'-b') - (a-b)*(x^2-y^2) := by
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have he := first_column_unit ho
  have hf := column_contrast ho hc
  rw [hx, hy] at he hf
  field_simp at he hf
  constructor
  · exact_mod_cast he
  · have hq : 4*(u:ℚ)*x*y = (d:ℚ)^2*((a':ℚ)-b') - ((a:ℚ)-b)*((x:ℚ)^2-(y:ℚ)^2) := by
      linarith only [hf]
    exact_mod_cast hq

theorem signed_or_small (ho : Qᵀ * Q = 1)
    (hc : Qᵀ * overQ (binary a b u) * Q = overQ (binary a' b' u'))
    (hd : 0 < d) (hx : Q 0 0 = (x:ℚ)/d) (hy : Q 1 0 = (y:ℚ)/d)
    (ha : |(a:ℝ)-b| ≤ H) (hb : |(a':ℝ)-b'| ≤ H) (hl : (d:ℝ) ≤ L) :
    signedPermutation Q ∨ |(u:ℝ)| ≤ H*L := by
  by_cases h : x = 0 ∨ y = 0
  · left
    apply signed_of_axis ho
    rcases h with h | h
    · left; simp [hx,h]
    · right; simp [hy,h]
  · have hx' : 1 ≤ |x| := by
      by_cases h0 : 0 ≤ x
      · rw [abs_of_nonneg h0]; omega
      · rw [abs_of_neg (by omega : x < 0)]; omega
    have hy' : 1 ≤ |y| := by
      by_cases h0 : 0 ≤ y
      · rw [abs_of_nonneg h0]; omega
      · rw [abs_of_neg (by omega : y < 0)]; omega
    obtain ⟨he,hf⟩ := cleared_column ho hc hd hx hy
    right
    exact small_off_diagonal (x := (x:ℝ)) (y := (y:ℝ)) (by exact_mod_cast hd)
      (by exact_mod_cast hx') (by exact_mod_cast hy') (by exact_mod_cast he)
      ha hb hl (by exact_mod_cast hf)

end GrossCrossings.Directional.TraceGram
