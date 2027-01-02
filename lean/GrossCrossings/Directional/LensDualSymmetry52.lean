import GrossCrossings.Directional.LensDirect46Pair
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! # Integer substitutions on binary test forms

Homogenize to the ambient degree, substitute the two linear forms, then
set the second variable to one. The induced action on vectors is dual
to this operation. The adjugate identity keeps the determinant explicit.
-/

noncomputable section

namespace GrossCrossings.Directional.LensDualSymmetry52

open Polynomial Finset LensDirect46 LensDual46

variable {d j m n : ℕ}

structure Change where
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ

namespace Change

variable (g : Change)

def det : ℤ := g.a*g.e - g.b*g.c

def adj : Change := ⟨g.e, -g.b, -g.c, g.a⟩

def A : ℤ[X] := C g.a * X + C g.b

def B : ℤ[X] := C g.c * X + C g.e

theorem A_le : g.A.natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · simp

theorem B_le : g.B.natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · simp

def pull (n : ℕ) (P : ℤ[X]) : ℤ[X] :=
  MvPolynomial.eval₂Hom C ![g.A,g.B] (P.homogenize n)

theorem pull_X_pow (h : j ≤ n) :
    g.pull n (X^j) = g.A^j * g.B^(n-j) := by
  rw [pull, homogenize_X_pow h, map_mul, map_pow, map_pow,
    MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
  rfl

theorem pull_mul {P Q : ℤ[X]} (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ n) :
    g.pull (m+n) (P*Q) = g.pull m P * g.pull n Q := by
  rw [pull, homogenize_mul P Q hP hQ, map_mul]
  rfl

theorem degree_pow {P : ℤ[X]} (hP : P.natDegree ≤ m) (j : ℕ) :
    (P^j).natDegree ≤ m*j := by
  rw [Nat.mul_comm]
  exact natDegree_pow_le.trans (Nat.mul_le_mul_left j hP)

theorem pull_pow {P : ℤ[X]} (hP : P.natDegree ≤ m) (j : ℕ) :
    g.pull (m*j) (P^j) = (g.pull m P)^j := by
  induction j with
  | zero => simp [pull]
  | succ j ih =>
      rw [Nat.mul_succ, pow_succ, pull_mul g (degree_pow hP j) hP, ih, pow_succ]

theorem pull_linear (a b : ℤ) :
    g.pull 1 (C a * X + C b) = C a * g.A + C b * g.B := by
  rw [pull, homogenize_add, homogenize_C_mul, homogenize_X one_ne_zero,
    homogenize_C, Nat.sub_self, pow_zero, mul_one, pow_one, map_add, map_mul, map_mul,
    MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_C]
  rfl

theorem pull_adj_A : g.pull 1 g.adj.A = C g.det * X := by
  rw [A, pull_linear]
  simp only [adj, A, B, det, map_sub, map_mul, map_neg]
  ring

theorem pull_adj_B : g.pull 1 g.adj.B = C g.det := by
  rw [B, pull_linear]
  simp only [adj, A, B, det, map_sub, map_mul, map_neg]
  ring

def act (f : Vec d) : Vec d :=
  fun i => pairing f (g.A^(d-i.val) * g.B^i.val)

theorem pairing_act (f : Vec d) (P : ℤ[X]) (hP : P.natDegree ≤ d) :
    pairing (g.act f) P = pairing f (g.pull d P) := by
  rw [P.as_sum_range_C_mul_X_pow, map_sum, pull, homogenize_finsetSum, map_sum, map_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := (mem_range_succ_iff.mp hi).trans hP
  rw [homogenize_C_mul, map_mul (MvPolynomial.eval₂Hom C ![g.A,g.B]),
    MvPolynomial.eval₂Hom_C, C_mul', C_mul',
    map_smul, map_smul, pairing_X _ hi']
  change P.coeff i • g.act f ⟨d-i, by omega⟩ = P.coeff i • pairing f (g.pull d (X^i))
  rw [pull_X_pow g hi']
  simp only [act,show d-(d-i)=i by omega]

theorem adj_act (f : Vec d) :
    g.adj.act (g.act f) = g.det^d • f := by
  funext i
  change pairing (g.act f) (g.adj.A^(d-i.val) * g.adj.B^i.val) = _
  have ha : (g.adj.A^(d-i.val)).natDegree ≤ d-i.val := by
    simpa only [one_mul] using degree_pow g.adj.A_le (d-i.val)
  have hb : (g.adj.B^i.val).natDegree ≤ i.val := by
    simpa only [one_mul] using degree_pow g.adj.B_le i.val
  have hd : d-i.val+i.val = d := by omega
  have hp := g.pull_mul ha hb
  rw [hd] at hp
  have h₁ := g.pull_pow g.adj.A_le (d-i.val)
  have h₂ := g.pull_pow g.adj.B_le i.val
  rw [one_mul, pull_adj_A] at h₁
  rw [one_mul, pull_adj_B] at h₂
  rw [pairing_act g f _ (natDegree_mul_le.trans ((Nat.add_le_add ha hb).trans hd.le)),
    hp, h₁, h₂, mul_pow, mul_right_comm, ← pow_add, hd, ← map_pow, C_mul', map_smul,
    pairing_X _ (Nat.sub_le _ _), Pi.smul_apply]
  simp only [show d-(d-i.val)=i.val by omega]

#print axioms pairing_act
#print axioms adj_act

end Change

end GrossCrossings.Directional.LensDualSymmetry52
