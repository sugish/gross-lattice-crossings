import GrossCrossings.Directional.MarkedPlane
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Real pure quaternions from an integral polar matrix

For M with rows (A,B,X), (B,C,Y), (X,Y,K) write G = adj M.
Put s = √G₀₀ and r = √(det M / K). The imaginary coordinate columns
are (s,0,0), (G₀₁/s,Kr/s,0), (G₂₀/s,-Yr/s,r). Their ordered cross
products give exactly the rows of M in this basis. The two positive
corners ensure that the construction is defined.
-/

namespace GrossCrossings.Directional.GrossBridge

set_option maxHeartbeats 1600000 in
private theorem real_triple (A B C X Y K : ℝ)
    (hK : 0 < K) (hG : 0 < C*K-Y*Y)
    (hD : 0 < A*C*K-A*Y*Y-B*B*K+B*Y*X+X*B*Y-X*C*X) :
    ∃ u v w : Quaternion ℝ,
      u.re = 0 ∧ v.re = 0 ∧ w.re = 0 ∧
      Quaternion.normSq u = C*K-Y*Y ∧
      Quaternion.normSq v = A*K-X*X ∧
      Quaternion.normSq w = A*C-B*B ∧
      u*v = (↑(-(-(B*K)+X*Y)) : Quaternion ℝ) + X • u + Y • v + K • w ∧
      v*w = (↑(-(-(A*Y)+X*B)) : Quaternion ℝ) + A • u + B • v + X • w ∧
      w*u = (↑(-(B*Y-C*X)) : Quaternion ℝ) + B • u + C • v + Y • w := by
  obtain ⟨s,hs,hsq⟩ : ∃ s : ℝ, 0 < s ∧ s^2 = C*K-Y*Y :=
    ⟨_, Real.sqrt_pos.mpr hG, Real.sq_sqrt hG.le⟩
  obtain ⟨r,hr⟩ : ∃ r : ℝ, r^2*K = A*C*K-A*Y*Y-B*B*K+B*Y*X+X*B*Y-X*C*X :=
    ⟨_, (eq_div_iff hK.ne').mp (Real.sq_sqrt (div_pos hD hK).le)⟩
  have s0 (a : ℝ) (u : Quaternion ℝ) : (a • u).re = a*u.re := rfl
  have s1 (a : ℝ) (u : Quaternion ℝ) : (a • u).imI = a*u.imI := rfl
  have s2 (a : ℝ) (u : Quaternion ℝ) : (a • u).imJ = a*u.imJ := rfl
  have s3 (a : ℝ) (u : Quaternion ℝ) : (a • u).imK = a*u.imK := rfl
  refine ⟨⟨0,s,0,0⟩, ⟨0, (-(B*K)+X*Y)/s, K*r/s, 0⟩,
    ⟨0, (B*Y-C*X)/s, -Y*r/s, r⟩, rfl,rfl,rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · erw [Quaternion.normSq_def' (R := ℝ)]
    simpa using hsq
  · erw [Quaternion.normSq_def' (R := ℝ)]
    simp
    field_simp
    rw [hsq]
    linear_combination K * hr
  · erw [Quaternion.normSq_def' (R := ℝ)]
    simp
    field_simp
    rw [hsq]
    linear_combination C * hr
  all_goals apply Quaternion.ext
  all_goals simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]
  all_goals
    first
    | erw [Quaternion.re_mul, s0, s0, s0]
    | erw [Quaternion.imI_mul, s1, s1, s1]
    | erw [Quaternion.imJ_mul, s2, s2, s2]
    | erw [Quaternion.imK_mul, s3, s3, s3]
  all_goals simp
  all_goals try field_simp
  all_goals try rw [hsq]
  all_goals try ring1
  · linear_combination Y * hr
  · linear_combination hr

/-- A positively oriented triple with Gram matrix adjugate to the polar
matrix. The scalar parts give the off-diagonal inner products. -/
theorem quaternion_triple {k a b c x y : ℤ}
    (h22 : 0 < (polar k a b c x y) 2 2)
    (h00 : 0 < (polar k a b c x y).adjugate 0 0)
    (hp : 0 < (polar k a b c x y).det) :
    let M := polar k a b c x y
    let G := M.adjugate
    ∃ u v w : Quaternion ℝ,
      u.re = 0 ∧ v.re = 0 ∧ w.re = 0 ∧
      Quaternion.normSq u = (G 0 0 : ℝ) ∧
      Quaternion.normSq v = (G 1 1 : ℝ) ∧
      Quaternion.normSq w = (G 2 2 : ℝ) ∧
      u*v = (↑(-(G 0 1 : ℝ)) : Quaternion ℝ) +
        (M 2 0 : ℝ) • u + (M 2 1 : ℝ) • v + (M 2 2 : ℝ) • w ∧
      v*w = (↑(-(G 1 2 : ℝ)) : Quaternion ℝ) +
        (M 0 0 : ℝ) • u + (M 0 1 : ℝ) • v + (M 0 2 : ℝ) • w ∧
      w*u = (↑(-(G 2 0 : ℝ)) : Quaternion ℝ) +
        (M 1 0 : ℝ) • u + (M 1 1 : ℝ) • v + (M 1 2 : ℝ) • w := by
  simp only [polar, Matrix.det_fin_three, Matrix.adjugate_fin_three,
    Matrix.cons_val, Matrix.of_apply] at h22 h00 hp ⊢
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg]
  apply real_triple <;> exact_mod_cast ‹_›

end GrossCrossings.Directional.GrossBridge
