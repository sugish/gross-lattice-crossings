import GrossCrossings.Directional.DiagonalDivisor

/-!
# A concrete injectivity condition on binary blocks

No asymptotic hypotheses. A bound on the three coefficients
and twice the box width suffices for separation modulo the minor.
-/

namespace GrossCrossings.Directional.Diagonal
open Finset ReturnArithmetic

def coordinate (a b u i j : ℤ) := linear (b*i-u*j) (a*j-u*i)

def forms (V : Finset Vec) (a b u : ℤ) (d : ℕ) :=
  (V ×ˢ V).filter (fun p =>
    (d:ℤ) ∣ form a b u p.1.1 p.1.2 - form a b u p.2.1 p.2.2)

private theorem small_zero {D z : ℤ} (h : |z| < D) (hd : D ∣ z) : z = 0 := by
  by_contra hn
  have ha : D ∣ |z| := by
    rcases le_total 0 z with h|h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      exact dvd_neg.mpr hd
  exact h.not_ge (Int.le_of_dvd (abs_pos.mpr hn) ha)

private theorem product_abs (x y : ℤ) : |x*y| = |x| * |y| := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg (mul_nonneg hx hy),abs_of_nonneg hx,abs_of_nonneg hy]
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx hy),abs_of_nonneg hx,abs_of_nonpos hy,
      mul_neg]
  · rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx hy),abs_of_nonpos hx,abs_of_nonneg hy,
      neg_mul]
  · rw [abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hx hy),abs_of_nonpos hx,abs_of_nonpos hy,
      neg_mul_neg]

private theorem row_bound {M U x y b u : ℤ} (hb : |b| ≤ M) (hu : |u| ≤ M)
    (hx : |x| ≤ U) (hy : |y| ≤ U) : |b*x-u*y| ≤ 2*M*U := by
  apply (abs_sub _ _).trans
  rw [product_abs,product_abs,show 2*M*U = M*U+M*U by ring]
  exact add_le_add (mul_le_mul hb hx (abs_nonneg _) ((abs_nonneg _).trans hb))
    (mul_le_mul hu hy (abs_nonneg _) ((abs_nonneg _).trans hu))

theorem block_separated {D U : ℕ} {a b u i j M : ℤ} {A : Vec} {W : Finset Vec}
    (hm : minor a b u = D) (hM : |a| ≤ M ∧ |b| ≤ M ∧ |u| ≤ M)
    (hwidth : 2*M*U < (D:ℤ)) (hb : InBox W A U)
    (hunit : IsCoprime (D:ℤ) (form a b u i j)) :
    Separated W (coordinate a b u i j) D := by
  intro v hv w hw he
  let x := v.1-w.1
  let y := v.2-w.2
  have hx : |x| ≤ (U:ℤ) := by
    have hvbox := (hb v hv).1
    have hwbox := (hb w hw).1
    unfold x
    rw [abs_le]
    omega
  have hy : |y| ≤ (U:ℤ) := by
    have hvbox := (hb v hv).2
    have hwbox := (hb w hw).2
    unfold y
    rw [abs_le]
    omega
  have hd : (D:ℤ) ∣ pairing a b u i j x y := by
    rw [show pairing a b u i j x y =
      coordinate a b u i j v - coordinate a b u i j w by
        simp [coordinate,linear,pairing,x,y]; ring]
    exact he
  have hz₁ : b*x-u*y = 0 := by
    apply small_zero ((row_bound hM.2.1 hM.2.2 hx hy).trans_lt hwidth)
    apply hunit.dvd_of_dvd_mul_right
    rw [show (b*x-u*y)*form a b u i j =
        pairing a b u i j x y * (b*i-u*j) - (D:ℤ)*(j*(i*y-j*x)) by
      rw [← hm]; unfold minor pairing form; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_right ..)
  have hz₂ : a*y-u*x = 0 := by
    apply small_zero ((row_bound hM.1 hM.2.2 hy hx).trans_lt hwidth)
    apply hunit.dvd_of_dvd_mul_right
    rw [show (a*y-u*x)*form a b u i j =
        pairing a b u i j x y * (a*j-u*i) + (D:ℤ)*(i*(i*y-j*x)) by
      rw [← hm]; unfold minor pairing form; ring]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_right ..)
  have hn : (D:ℤ) ≠ 0 := (lt_of_le_of_lt
    (mul_nonneg (mul_nonneg (by decide : (0:ℤ) ≤ 2) ((abs_nonneg _).trans hM.1))
      (Int.natCast_nonneg _)) hwidth).ne'
  have hzero₁ : x = 0 := by
    apply (mul_eq_zero.mp (show (D:ℤ)*x = 0 by
      rw [← hm,minor]
      linarith only [congrArg (fun z => a*z) hz₁,congrArg (fun z => u*z) hz₂])).resolve_left hn
  have hzero₂ : y = 0 := by
    apply (mul_eq_zero.mp (show (D:ℤ)*y = 0 by
      rw [← hm,minor]
      linarith only [congrArg (fun z => b*z) hz₂,congrArg (fun z => u*z) hz₁])).resolve_left hn
  exact Prod.ext (sub_eq_zero.mp hzero₁) (sub_eq_zero.mp hzero₂)

theorem form_subset {d : ℕ} {a b u : ℤ} {V : Finset Vec}
    (hd : (d:ℤ) ∣ minor a b u) (i j : ℤ) :
    forms V a b u d ⊆ collisions V (coordinate a b u i j) d := by
  intro z hz
  obtain ⟨h,h'⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨h,form_to_squares hd h'⟩

theorem full_form {D U : ℕ} {a b u i j M : ℤ} {A : Vec} {V W : Finset Vec}
    (hm : minor a b u = D) (hM : |a| ≤ M ∧ |b| ≤ M ∧ |u| ≤ M)
    (hwidth : 2*M*U < (D:ℤ)) (hb : InBox W A U) (hU : 0 < U)
    (hunit : IsCoprime (D:ℤ) (form a b u i j))
    (hW : ∀ v ∈ V, ∀ w ∈ V, v-w ∈ W ∧ v+w ∈ W) :
    (forms V a b u D).card ≤ D.divisors.card * (16 * U^2) := by
  have hD : 0 < D := by
    have hz : (0:ℤ) ≤ M := (abs_nonneg _).trans hM.1
    exact_mod_cast lt_of_le_of_lt (by positivity : (0:ℤ) ≤ 2*M*U) hwidth
  have he : linear (b*i-u*j) (a*j-u*i) (i,j) = form a b u i j := by
    simp [linear,form]; ring
  have hunit' := he.symm ▸ hunit
  apply (card_le_card (form_subset (V := V) (d := D) (by rw [hm]) i j)).trans
  exact sharp_collision hD hb hU hunit' (block_separated hm hM hwidth hb hunit) hW

theorem divisor_form {D d U : ℕ} {a b u i j : ℤ} {A : Vec} {V W : Finset Vec}
    (hm : minor a b u = D) (hd : d ∈ D.divisors) (hb : InBox W A U) (hU : 0 < U)
    (hunit : IsCoprime (D:ℤ) (form a b u i j))
    (hW : ∀ v ∈ V, ∀ w ∈ V, v-w ∈ W ∧ v+w ∈ W) :
    (forms V a b u d).card * d ≤ d.divisors.card * (U^4 + 15*U^3*d) := by
  have he : linear (b*i-u*j) (a*j-u*i) (i,j) = form a b u i j := by
    simp [linear,form]; ring
  have hunit' := he.symm ▸ hunit
  have hd' : (d:ℤ) ∣ minor a b u := by rw [hm]; exact_mod_cast (Nat.mem_divisors.mp hd).1
  apply (Nat.mul_le_mul_right d (card_le_card (form_subset (V := V) hd' i j))).trans
  exact divisor_collision hd hb hU hunit' hW

end GrossCrossings.Directional.Diagonal
