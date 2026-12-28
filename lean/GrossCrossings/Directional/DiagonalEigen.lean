import GrossCrossings.Directional.ReturnArithmetic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

/-!
# Short directions at a large denominator

For the linear residue coordinate of the binary block C = [[a,u],[u,b]],
a short vector in the congruence kernel must be a genuine eigendirection
when the modulus exceeds the size of the mixed determinant. All bounds in
this file are integer bounds, with K bounding the squared length.
-/

namespace GrossCrossings.Directional.DiagonalEigen

open ReturnArithmetic

variable {a b u i j x y r H U K : ℤ}

/-- The determinant of the vector and its image under C. -/
def cross (a b u x y : ℤ) : ℤ := u * (x^2-y^2) + (b-a)*x*y

theorem cross_eq :
    cross a b u x y = x * (u*x+b*y) - y * (a*x+u*y) := by
  unfold cross
  ring

theorem cross_adj :
    cross a b u x y = y * (b*x-u*y) - x * (a*y-u*x) := by
  unfold cross
  ring

private theorem cancel_unit {A D w : ℤ} (h : IsCoprime D A)
    (hr : r ∣ D) (hd : r ∣ A*w) : r ∣ w := by
  obtain ⟨m,n,he⟩ := h
  have h₁ := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr w) m
  have h₂ := dvd_mul_of_dvd_right hd n
  have hw : w = m * (D*w) + n * (A*w) := by
    linear_combination -w * he
  exact hw.symm ▸ dvd_add h₁ h₂

/-- The residue coordinate alone implies both componentwise congruences.
This allows every divisor, with no squarefree hypothesis. -/
theorem adj_divisibility (hunit : IsCoprime (minor a b u) (form a b u i j))
    (hr : r ∣ minor a b u) (hs : r ∣ pairing a b u i j x y) :
    r ∣ b*x-u*y ∧ r ∣ a*y-u*x := by
  constructor
  · apply cancel_unit hunit hr
    rw [show form a b u i j * (b*x-u*y) =
      (b*i-u*j) * pairing a b u i j x y + minor a b u * (j*(j*x-i*y)) by
        unfold form pairing minor; ring]
    exact dvd_add (dvd_mul_of_dvd_right hs _) (dvd_mul_of_dvd_left hr _)
  · apply cancel_unit hunit hr
    rw [show form a b u i j * (a*y-u*x) =
      (a*j-u*i) * pairing a b u i j x y + minor a b u * (i*(i*y-j*x)) by
        unfold form pairing minor; ring]
    exact dvd_add (dvd_mul_of_dvd_right hs _) (dvd_mul_of_dvd_left hr _)

theorem cross_dvd (hx : r ∣ b*x-u*y) (hy : r ∣ a*y-u*x) :
    r ∣ cross a b u x y := by
  rw [cross_adj]
  exact dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)

theorem coord_bounds (hv : x^2 + y^2 ≤ K) :
    |x^2-y^2| ≤ K ∧ |x*y| ≤ K := by
  constructor
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]

theorem cross_bound (hd : |b-a| ≤ H) (hu : |u| ≤ U) (hv : x^2 + y^2 ≤ K) :
    |cross a b u x y| ≤ (U+H)*K := by
  obtain ⟨h₁,h₂⟩ := coord_bounds hv
  rw [cross,mul_assoc (b-a),add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hu h₁ (abs_nonneg _) ((abs_nonneg _).trans hu))
    (mul_le_mul hd h₂ (abs_nonneg _) ((abs_nonneg _).trans hd))

theorem eigen_of_large (hx : r ∣ b*x-u*y) (hy : r ∣ a*y-u*x)
    (hd : |b-a| ≤ H) (hu : |u| ≤ U) (hv : x^2 + y^2 ≤ K)
    (hr : (U+H)*K < r) : cross a b u x y = 0 := by
  have hlt := (cross_bound hd hu hv).trans_lt hr
  have hp := (abs_nonneg _).trans_lt hlt
  obtain ⟨m,hm⟩ := cross_dvd hx hy
  rw [hm,abs_mul,abs_of_pos hp] at hlt
  by_cases h : m = 0
  · rw [hm,h,mul_zero]
  · exact (hlt.not_ge (le_mul_of_one_le_right hp.le (Int.one_le_abs h))).elim

theorem eigen_cases (he : cross a b u x y = 0) (hne : x ≠ 0 ∨ y ≠ 0) :
    a = b ∨ x^2 ≠ y^2 := by
  by_cases h : x^2 = y^2
  · left
    have hx : x ≠ 0 := by
      intro hx
      exact hne.elim (fun hu => hu hx) (fun hy => hy (by nlinarith))
    have hy : y ≠ 0 := by
      intro hy
      exact hx (by nlinarith)
    rw [cross,h,sub_self,mul_zero,zero_add,mul_assoc] at he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (mul_ne_zero hx hy))).symm
  exact Or.inr h

theorem unique_u {u' : ℤ} (h : x^2 ≠ y^2)
    (he : cross a b u x y = 0) (he' : cross a b u' x y = 0) : u = u' := by
  unfold cross at he he'
  exact mul_right_cancel₀ (sub_ne_zero.mpr h) (by linarith only [he,he'])

theorem small_u (hd : |b-a| ≤ H) (hv : x^2+y^2 ≤ K)
    (h : x^2 ≠ y^2) (he : cross a b u x y = 0) : |u| ≤ H*K := by
  have he' : u * (x^2-y^2) = -((b-a) * (x*y)) := by
    rw [cross,mul_assoc (b-a)] at he
    exact eq_neg_of_add_eq_zero_left he
  calc
    |u| ≤ |u| * |x^2-y^2| :=
      le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs (sub_ne_zero.mpr h))
    _ = |b-a| * |x*y| := by rw [← abs_mul,he',abs_neg,abs_mul]
    _ ≤ H*K := mul_le_mul hd (coord_bounds hv).2 (abs_nonneg _) ((abs_nonneg _).trans hd)

/-- A whole congruence kernel can have such a short nonzero vector only
on the diagonal or in a thin strip of off-diagonal entries. -/
theorem exceptional (hunit : IsCoprime (minor a b u) (form a b u i j))
    (hr : r ∣ minor a b u) (hs : r ∣ pairing a b u i j x y)
    (hd : |b-a| ≤ H) (hu : |u| ≤ U) (hv : x^2+y^2 ≤ K)
    (hne : x ≠ 0 ∨ y ≠ 0) (hl : (U+H)*K < r) :
    a = b ∨ |u| ≤ H*K := by
  obtain ⟨hx,hy⟩ := adj_divisibility hunit hr hs
  have he := eigen_of_large hx hy hd hu hv hl
  exact (eigen_cases he hne).imp_right fun h => small_u hd hv h he

open Finset in
/-- The union over *all* divisors and all short nonzero directions fits
inside the diagonal together with a single thin strip. -/
theorem exceptional_count (A B W : Finset ℤ) (S : Finset (ℤ × ℤ × ℤ))
    (hbox : ∀ p ∈ S, p.1 ∈ A ∧ p.2.1 ∈ B ∧ p.2.2 ∈ W ∧
      |p.2.1-p.1| ≤ H ∧ |p.2.2| ≤ U)
    (hshort : ∀ p ∈ S, ∃ i j r x y : ℤ,
      IsCoprime (minor p.1 p.2.1 p.2.2) (form p.1 p.2.1 p.2.2 i j) ∧
      r ∣ minor p.1 p.2.1 p.2.2 ∧ r ∣ pairing p.1 p.2.1 p.2.2 i j x y ∧
      x^2 + y^2 ≤ K ∧ (x ≠ 0 ∨ y ≠ 0) ∧ (U+H)*K < r) :
    S.card ≤ A.card * W.card + A.card * (B.card * (2*(H*K)+1).toNat) := by
  let diag := (A ×ˢ W).image (fun p => (p.1,p.1,p.2))
  let strip := A ×ˢ (B ×ˢ Finset.Icc (-(H*K)) (H*K))
  have hsub : S ⊆ diag ∪ strip := by
    rintro ⟨a,b,u⟩ h
    obtain ⟨ha,hb,hw,hd,hu⟩ := hbox _ h
    obtain ⟨i,j,r,x,y,hunit,hr,hs,hv,hne,hl⟩ := hshort _ h
    rcases exceptional hunit hr hs hd hu hv hne hl with he | he
    · apply mem_union.mpr
      left
      refine mem_image.mpr ⟨(a,u),mem_product.mpr ⟨ha,hw⟩,?_⟩
      change (a,a,u) = (a,b,u)
      exact congrArg (fun t => (a,t,u)) he
    · exact mem_union.mpr (.inr (mem_product.mpr
        ⟨ha,mem_product.mpr ⟨hb,Finset.mem_Icc.mpr (abs_le.mp he)⟩⟩))
  have hd : diag.card ≤ A.card * W.card := by
    simpa only [card_product] using
      (card_image_le (s := A ×ˢ W) (f := fun p => (p.1,p.1,p.2)))
  have hs : strip.card = A.card * (B.card * (2*(H*K)+1).toNat) := by
    rw [show strip = A ×ˢ (B ×ˢ Finset.Icc (-(H*K)) (H*K)) from rfl,
      card_product,card_product,Int.card_Icc,show H*K+1- -(H*K) = 2*(H*K)+1 by ring]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hd hs.le))

end GrossCrossings.Directional.DiagonalEigen
