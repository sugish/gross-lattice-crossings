import GrossCrossings.Directional.SlopeConnection
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# An elementary obstruction for an axis of an even polar matrix

Writing the determinant as 2p gives p = dc − Q(u,v), with Q a positive
binary form of discriminant −d. A represented odd integer congruent to
−p modulo d supplies the obstruction by quadratic reciprocity.
-/

namespace GrossCrossings.Directional

namespace AxisJacobi

variable {p q d : ℕ}

private theorem reflect_mod {a : ℕ} (h : a ∣ p+q) :
    jacobiSym q a = jacobiSym (-(p:ℤ)) a := by
  symm
  apply jacobiSym.mod_left'
  change -(p:ℤ) ≡ q [ZMOD (a:ℤ)]
  rw [Int.modEq_iff_dvd,sub_neg_eq_add,add_comm]
  exact_mod_cast h

private theorem negative_swap (hd : d%4 = 3) (hq : Odd q) :
    jacobiSym (-(d:ℤ)) q = jacobiSym q d := by
  have hq2 := Nat.odd_iff.mp hq
  rw [jacobiSym.neg _ hq]
  rcases Nat.odd_mod_four_iff.mp hq2 with h|h
  · rw [ZMod.χ₄_nat_one_mod_four h, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) h]
  · rw [ZMod.χ₄_nat_three_mod_four h, neg_one_mul,
      jacobiSym.quadratic_reciprocity_three_mod_four hd h, neg_neg]

private theorem positive_reflect (hp : Odd p) (hq : Odd q) :
    ∀ r : ℕ, 4*r ∣ p+q → jacobiSym r q = jacobiSym r p := by
  have hp2 := Nat.odd_iff.mp hp
  have hq2 := Nat.odd_iff.mp hq
  apply induction_on_primes
  · intro hz
    simp at hz
    omega
  · intro
    rw [Nat.cast_one, jacobiSym.one_left, jacobiSym.one_left]
  intro l r hl ih h
  have hl4 : 4*l ∣ p+q := dvd_trans (mul_dvd_mul_left 4 (dvd_mul_right _ _)) h
  have hr4 : 4*r ∣ p+q := dvd_trans (mul_dvd_mul_left 4 (dvd_mul_left _ _)) h
  rw [Nat.cast_mul, jacobiSym.mul_left, jacobiSym.mul_left, ih hr4]
  congr 1
  rcases hl.eq_two_or_odd' with rfl|hodd
  · have h8 := Nat.mod_eq_zero_of_dvd hl4
    rw [Nat.cast_ofNat, jacobiSym.at_two hq, jacobiSym.at_two hp,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have ho := Nat.odd_iff.mp hodd
  have h4 := Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_right 4 l) hl4)
  have hv := reflect_mod (dvd_trans (dvd_mul_left l 4) hl4)
  rw [← jacobiSym.quadratic_reciprocity_if ho hq2, ← jacobiSym.quadratic_reciprocity_if ho hp2,
    hv, jacobiSym.neg _ (Nat.odd_iff.mpr ho)]
  rcases Nat.odd_mod_four_iff.mp ho with h1|h3
  · simp [h1,ZMod.χ₄_nat_one_mod_four h1]
  · rw [ZMod.χ₄_nat_three_mod_four h3, neg_one_mul]
    split_ifs <;> omega

private theorem negative_reflect (hp : Odd p) (hq : Odd q) (hd : d%4 = 0 ∨ d%4 = 3)
    (h : d ∣ p+q) :
    jacobiSym (-(d:ℤ)) q = -jacobiSym (-(d:ℤ)) p := by
  rcases hd with h0|h3
  · obtain ⟨r,rfl⟩ := Nat.dvd_of_mod_eq_zero h0
    have h4 := Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_right 4 r) h)
    have hp2 := Nat.odd_iff.mp hp
    have hq2 := Nat.odd_iff.mp hq
    have hs : ZMod.χ₄ q = -ZMod.χ₄ p := by
      rcases Nat.odd_mod_four_iff.mp hp2 with h1|h3
      · rw [ZMod.χ₄_nat_one_mod_four h1, ZMod.χ₄_nat_three_mod_four (show q%4=3 by omega)]
      · rw [ZMod.χ₄_nat_three_mod_four h3, ZMod.χ₄_nat_one_mod_four (show q%4=1 by omega),
          neg_neg]
    rw [jacobiSym.neg _ hq, jacobiSym.neg _ hp, Nat.cast_mul, Nat.cast_ofNat,
      jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_four hq, jacobiSym.at_four hp,
      positive_reflect hp hq r h, hs, neg_mul]
  · rw [negative_swap h3 hq, negative_swap h3 hp, reflect_mod h,
      jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_three_mod_four h3, neg_one_mul]

private def form (k W b u v : ℤ) := k*u^2-W*u*v+b*v^2

variable {k W b u v : ℤ}

/-- A prime with symbol −1 dividing a represented value divides both
coordinates. Removing its square gives strict descent without primitivity. -/
private theorem descent (hd : (d:ℤ) = 4*k*b-W^2)
    (hn : (q:ℤ) = form k W b u v) : jacobiSym (-(d:ℤ)) q ≠ -1 := by
  induction q using Nat.strong_induction_on generalizing u v with
  | h q ih =>
    intro bad
    have hq : q ≠ 0 := by
      intro h
      rw [h,jacobiSym.zero_right] at bad
      omega
    obtain ⟨l,hl,hdiv,hs⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one bad
    let : Fact l.Prime := ⟨hl⟩
    have hdiv' : (l:ℤ) ∣ form k W b u v := by rw [← hn]; exact_mod_cast hdiv
    have hv : (l:ℤ) ∣ v := by
      refine (jacobiSym.prime_dvd_of_eq_neg_one hs (x:=2*k*u-W*v) ?_).2
      rw [show (2*k*u-W*v)^2 - -(d:ℤ)*v^2 = 4*k*form k W b u v by rw [hd,form]; ring]
      exact dvd_mul_of_dvd_right hdiv' _
    have hu : (l:ℤ) ∣ u := by
      refine (jacobiSym.prime_dvd_of_eq_neg_one hs (x:=2*b*v-W*u) ?_).2
      rw [show (2*b*v-W*u)^2 - -(d:ℤ)*u^2 = 4*b*form k W b u v by rw [hd,form]; ring]
      exact dvd_mul_of_dvd_right hdiv' _
    obtain ⟨x,rfl⟩ := hu
    obtain ⟨y,rfl⟩ := hv
    have he : (q:ℤ) = (l:ℤ)^2 * form k W b x y := by rw [hn]; unfold form; ring
    have ht : 0 < form k W b x y :=
      pos_of_mul_pos_right (by rw [← he]; omega) (sq_nonneg (l:ℤ))
    let t := (form k W b x y).toNat
    have hte : (t:ℤ) = form k W b x y := Int.toNat_of_nonneg ht.le
    have he' : q = l^2*t := by rw [← hte] at he; exact_mod_cast he
    have ht' : 0 < t := by omega
    have hlt : t < q := by
      rw [he']
      exact lt_mul_of_one_lt_left ht' (by nlinarith [hl.two_le])
    rw [he', jacobiSym.mul_right' _ (pow_ne_zero 2 hl.ne_zero) ht'.ne',
      jacobiSym.pow_right, hs] at bad
    exact ih t hlt hte (by simpa using bad)

private theorem disc_mod (hd : (d:ℤ) = 4*k*b-W^2) : d%4 = 0 ∨ d%4 = 3 := by
  obtain ⟨w,hw⟩ : ∃ w : ℤ, W = 2*w ∨ W = 2*w+1 := ⟨W/2,by omega⟩
  rcases hw with hw|hw
  · have : (d:ℤ) = 4*(k*b-w^2) := by rw [hd,hw]; ring
    omega
  · have : (d:ℤ) = 4*(k*b-w^2-w)-1 := by rw [hd,hw]; ring
    omega

/-- Among four translates, some value is odd. Otherwise d and W would
both be odd, contradicting the mixed difference of the four values. -/
private theorem odd_translate {c : ℤ} (hp : Odd p) (hd : (d:ℤ) = 4*k*b-W^2)
    (hc : (p:ℤ) + form k W b u v = d*c) :
    ∃ x y : ℤ, Odd (form k W b x y) ∧ (d:ℤ) ∣ (p:ℤ)+form k W b x y := by
  suffices ∃ i j : ℤ, Odd (form k W b (u+d*i) (v+d*j)) by
    obtain ⟨i,j,h⟩ := this
    refine ⟨_,_,h,c+k*(2*u*i+d*i^2)-W*(u*j+v*i+d*i*j)+b*(2*v*j+d*j^2),?_⟩
    unfold form at hc ⊢
    linarith only [hc]
  by_contra! he
  have e₀ := he 0 0
  have e₁ := he 1 0
  have e₂ := he 0 1
  have e₃ := he 1 1
  simp only [mul_zero,mul_one,add_zero,Int.odd_iff] at e₀ e₁ e₂ e₃
  have hp2 := Nat.odd_iff.mp hp
  have hod : Odd ((d:ℤ)*c) := by rw [← hc,Int.odd_iff]; omega
  have ho := (Int.odd_mul.mp hod).1
  have hwo : Odd W := by
    have := Int.odd_iff.mp ho
    rw [Int.odd_iff]
    by_contra h
    have heq : W = 2*(W/2) := by omega
    have h' : (d:ℤ) = 4*(k*b-(W/2)^2) := by
      rw [hd]
      nth_rw 1 [heq]
      ring
    omega
  have hmix := Int.odd_iff.mp ((hwo.mul ho).mul ho)
  rw [show W*(d:ℤ)*d = form k W b (u+d) v + form k W b u (v+d)
      - form k W b (u+d) (v+d) - form k W b u v by unfold form; ring] at hmix
  omega

private theorem from_form {c : ℤ} (hp : Odd p) (hk : 0 < k)
    (hd : (d:ℤ) = 4*k*b-W^2) (hc : (p:ℤ) + form k W b u v = d*c) :
    jacobiSym (-(d:ℤ)) p ≠ 1 := by
  obtain ⟨x,y,ho,hdiv⟩ := odd_translate hp hd hc
  have hnn : 0 ≤ form k W b x y := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*k by omega)
    rw [show 4*k*form k W b x y = (2*k*x-W*y)^2+d*y^2 by rw [hd,form]; ring]
    positivity
  let n := (form k W b x y).toNat
  have hn : (n:ℤ) = form k W b x y := Int.toNat_of_nonneg hnn
  have hnd : d ∣ p+n := by rw [← hn] at hdiv; exact_mod_cast hdiv
  have hno : Odd n := by rw [Int.odd_iff] at ho; rw [Nat.odd_iff]; omega
  intro h
  apply descent hd hn
  rw [negative_reflect hp hno (disc_mod hd) hnd,h]

end AxisJacobi

variable {p d : ℕ} [Fact p.Prime] {k W b c u v : ℤ}

/-- The determinant and the positive first coefficient suffice. The
minor d need not be minimal, and it need not be smaller than p. -/
theorem polar_axis_obstruction (hp : 2 < p) (hk : 0 < k)
    (hd : (d:ℤ) = 4*k*b-W^2) (hdet : (polar c k W b v u).det = 2*(p:ℤ)) :
    legendreSym p (-(d:ℤ)) ≠ 1 := by
  rw [jacobiSym.legendreSym.to_jacobiSym]
  have ho : Odd p := (Fact.out : p.Prime).eq_two_or_odd'.resolve_left (by omega)
  apply AxisJacobi.from_form (c:=c) (u:=u) (v:=v) ho hk hd
  simp only [polar,Matrix.det_fin_three, Matrix.cons_val,Matrix.of_apply] at hdet
  rw [hd,AxisJacobi.form]
  linarith only [hdet]

/-- Either Sylvester test in Admissible gives the required positive
coefficient. For 0 < d < p the symbol cannot vanish either. -/
theorem admissible_axis_sign (hm : Admissible p (polar c k W b v u))
    (hd : (d:ℤ) = 4*k*b-W^2) (hdpos : 0 < d) (hdp : d < p) :
    legendreSym p (-(d:ℤ)) = -1 := by
  have hk : 0 < k := by
    rcases hm.2.2 with ⟨h,_⟩|⟨hc,hb⟩
    · change 0 < 2*k at h
      omega
    change 0 < 2*c at hc
    simp only [polar,Matrix.adjugate_fin_three,Matrix.cons_val,Matrix.of_apply] at hb
    have hb' : 0 < b := by
      by_contra! h
      linarith only [hb,sq_nonneg u,mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ c by omega)]
    by_contra! h
    linarith only [hd,show (0:ℤ) < d by omega,sq_nonneg W,mul_nonpos_of_nonpos_of_nonneg h hb'.le]
  have hp : 2 < p := by have := AxisJacobi.disc_mod hd; omega
  have hz : (↑(-(d:ℤ)) : ZMod p) ≠ 0 := by
    rw [Int.cast_neg,Int.cast_natCast,neg_ne_zero,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hdpos hdp
  exact (legendreSym.eq_one_or_neg_one p hz).resolve_left
    (polar_axis_obstruction hp hk hd hm.1)

/-- Recover the local condition in RefinedExtremal from the determinant
of the completion of its binary block. -/
theorem refined_of_entrance_matrix {H : ℕ} {g l t z : ℤ}
    (hd : 0 < d) (a : EntranceData p H d k b W g l t z)
    (hdet : (polar c k W b v u).det = 2*(p:ℤ)) : RefinedExtremal p H := by
  refine ⟨d,hd,?_,k,b,W,g,l,t,z,a⟩
  intro hdp
  have hp : 2 < p := by have := AxisJacobi.disc_mod a.det; omega
  exact polar_axis_obstruction hp a.pos a.det hdet

end GrossCrossings.Directional
