import GrossCrossings.Directional.OrderNorm
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A simple zero of a quaternary integral norm modulo every good prime

Write T = U + Uᵀ over the integers before reducing modulo the prime.
Chevalley–Warning applied to Xᵀ U X gives a nonzero zero. Nonsingularity
of T ensures a nonzero polar coordinate at that point, including at 2.
-/

open Matrix MvPolynomial
namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderSubring

private theorem triangular_part {T : Matrix Four Four ℤ}
    (hs : T.IsSymm) (he : ∀ i, Even (T i i)) :
    ∃ U : Matrix Four Four ℤ, T = U + Uᵀ := by
  choose d hd using he
  let U : Matrix Four Four ℤ :=
    fun i j => if i = j then d i else if i < j then T i j else 0
  refine ⟨U, ?_⟩
  ext i j
  change T i j = U i j + U j i
  rcases lt_trichotomy i j with h|rfl|h
  · simp [U,h,h.ne,h.ne',not_lt.mpr h.le]
  · simpa [U] using hd i
  · simp [U,h,h.ne,h.ne',not_lt.mpr h.le,hs.apply i j]

private noncomputable def normPolynomial {l : ℕ} [Fact l.Prime]
    (U : Matrix Four Four ℤ) : MvPolynomial Four (ZMod l) :=
  ∑ i, ∑ j, X i * (C (U i j : ZMod l) * X j)

private theorem normPolynomial_degree {l : ℕ} [Fact l.Prime] (U : Matrix Four Four ℤ) :
    (normPolynomial (l:=l) U).totalDegree ≤ 2 := by
  unfold normPolynomial
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have h := totalDegree_mul (C (U i j : ZMod l) : MvPolynomial Four (ZMod l)) (X j)
  rw [totalDegree_C,totalDegree_X] at h
  rw [totalDegree_X]
  omega

private theorem normPolynomial_eval {l : ℕ} [Fact l.Prime]
    (U : Matrix Four Four ℤ) (x : Four → ℤ) :
    eval (fun i => (x i : ZMod l)) (normPolynomial U) =
      ((x ⬝ᵥ (U *ᵥ x) : ℤ) : ZMod l) := by
  simp [normPolynomial, Matrix.mulVec, dotProduct, Finset.mul_sum]

private theorem nontrivial_zero {l : ℕ} [hl : Fact l.Prime] (U : Matrix Four Four ℤ) :
    ∃ v : Four → ZMod l, v ≠ 0 ∧ eval v (normPolynomial U) = 0 := by
  let F := normPolynomial (l:=l) U
  have hd : F.totalDegree < Fintype.card Four :=
    (normPolynomial_degree U).trans_lt (by simp [Four])
  have hc := char_dvd_card_solutions l hd
  by_contra! h
  have hzero : eval (0 : Four → ZMod l) F = 0 := by simp [F,normPolynomial]
  have hone : Fintype.card {x : Four → ZMod l // eval x F = 0} = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨0,hzero⟩,?_⟩
    rintro ⟨x,hx⟩
    exact Subtype.ext (show x = 0 from Classical.byContradiction fun hx' => h x hx' hx)
  rw [hone] at hc
  exact hl.out.ne_one (Nat.dvd_one.mp hc)

/-- An integral quadratic function with even symmetric Gram matrix T
has a simple zero whenever the determinant stays nonzero in the field. -/
theorem quaternary_simple_zero {l : ℕ} [Fact l.Prime] {T : Matrix Four Four ℤ}
    (hs : T.IsSymm) (he : ∀ i, Even (T i i)) (hd : (T.det : ZMod l) ≠ 0)
    (Q : (Four → ℤ) → ℤ) (hQ : ∀ x, 2*Q x = x ⬝ᵥ (T *ᵥ x)) :
    ∃ (x : Four → ℤ) (i : Four), (Q x : ZMod l) = 0 ∧ ((T *ᵥ x) i : ZMod l) ≠ 0 := by
  obtain ⟨U,hU⟩ := triangular_part hs he
  have hquad (x : Four → ℤ) : Q x = x ⬝ᵥ (U *ᵥ x) := by
    have h := hQ x
    rw [hU,add_mulVec,dotProduct_add,dotProduct_transpose_mulVec] at h
    omega
  obtain ⟨v,hv,hz⟩ := nontrivial_zero (l:=l) U
  let x : Four → ℤ := fun i => (v i).val
  let f := Int.castRingHom (ZMod l)
  have hx : f ∘ x = v := by
    ext i
    change ((↑(v i).val : ℤ) : ZMod l) = v i
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have hinv : (f.mapMatrix T).det ≠ 0 := by rwa [← RingHom.map_det]
  have hex : ∃ i, ((T *ᵥ x) i : ZMod l) ≠ 0 := by
    by_contra! h
    apply hv
    apply Matrix.mulVec_injective_of_det_ne_zero hinv
    rw [Matrix.mulVec_zero]
    funext i
    change (T.map f *ᵥ v) i = 0
    rw [← hx,← RingHom.map_mulVec]
    exact h i
  obtain ⟨i,hi⟩ := hex
  refine ⟨x,i,?_,hi⟩
  rw [hquad,← normPolynomial_eval]
  change eval (f ∘ x) (normPolynomial U) = 0
  rwa [hx]

/-- At every prime different from p, the integral order norm has
a zero modulo l with a nonzero derivative in some coordinate. -/
theorem order_simple_zero {p l : ℕ} [hprime : Fact l.Prime]
    (hp : p.Prime) (hl : l ≠ p) {S : Subring H} (O : TraceBasis p S) :
    ∃ (x : Four → ℤ) (i : Four),
      (orderNorm O.T x : ZMod l) = 0 ∧ ((O.T *ᵥ x) i : ZMod l) ≠ 0 := by
  have hn : (p : ZMod l) ≠ 0 := by
    intro h
    exact ((Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp h)).elim hprime.out.ne_one hl
  have hd : (O.T.det : ZMod l) ≠ 0 := by
    rw [O.discriminant,Int.cast_pow,Int.cast_natCast]
    exact pow_ne_zero _ hn
  exact quaternary_simple_zero (order_symmetric O) (order_diagonal_even O) hd
    (orderNorm O.T) (orderNorm_double O)

end GrossCrossings.Directional.GrossBridge
