import GrossCrossings.Directional.LensCartan47

/-! # Uniformity in the two lowest digits

The two cubic exponents may be replaced independently by n and r with
n+1 and r+1 divisible by p². The offset ℓ may also change by multiples of p².
The other input exponents are b = r−ℓ and k = n+b+1.
-/

namespace GrossCrossings.Directional.LensCartan47

open Finset LensLucas47

variable {p n i : ℕ}

/-- All binomial coefficients up to the p-th are insensitive to higher digits. -/
theorem choose_eq_of_modEq {x y j : ℕ} (hp : p.Prime) (he : x ≡ y [MOD p^2]) (hj : j ≤ p) :
    (x.choose j : ZMod p) = (y.choose j : ZMod p) := by
  rw [pow_two] at he
  have hmod : x%p = y%p := he.of_dvd (dvd_mul_right p p)
  rcases lt_or_eq_of_le hj with hlt | heq
  · let _ : Fact p.Prime := ⟨hp⟩
    rw [ZMod.natCast_eq_natCast_iff]
    refine Nat.ModEq.trans Choose.choose_modEq_choose_mod_mul_choose_div_nat ?_
    refine Nat.ModEq.trans ?_ Choose.choose_modEq_choose_mod_mul_choose_div_nat.symm
    rw [Nat.div_eq_of_lt hlt, hmod, Nat.choose_zero_right, Nat.choose_zero_right]
  · subst j
    rw [second_digit hp, second_digit hp, ZMod.natCast_eq_natCast_iff]
    apply Nat.ModEq.mul_left_cancel' hp.ne_zero
    apply Nat.ModEq.add_left_cancel' (x%p)
    rw [Nat.mod_add_div, hmod, Nat.mod_add_div]
    exact he

private theorem cubic_bounds (h3 : 3 ≤ p) :
    L p ≤ m p ∧ m p + (m p-L p) + 1 = K p := by
  have hs : p ≤ p^2 := Nat.le_self_pow (by decide) _
  have ht : 2*p^2 ≤ p^3 := by
    calc
      _ ≤ p*p^2 := Nat.mul_le_mul_right _ (by omega)
      _ = p^3 := by ring
  unfold L m K w
  rw [Nat.sub_mul, one_mul, mul_add, ← pow_two, mul_comm p 2]
  omega

private theorem cubic_residue {x : ℕ} (hp : p.Prime) (hx : p^2 ∣ x+1) :
    x ≡ m p [MOD p^2] := by
  apply Nat.ModEq.add_right_cancel' 1
  refine hx.modEq_zero_nat.trans (Dvd.dvd.zero_modEq_nat ?_)
  unfold m
  rw [Nat.sub_add_cancel (Nat.pow_pos hp.pos)]
  exact pow_dvd_pow _ (by decide)

theorem sum_zero_of_dvd {r ℓ : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (a : ℕ → ZMod p)
    (hn : p^2 ∣ n+1) (hr : p^2 ∣ r+1) (hℓ : ℓ ≡ L p [MOD p^2])
    (hn' : w p*p ≤ n) (hr' : ℓ ≤ r)
    (h : PpRaw p n (r-ℓ) (n+(r-ℓ)+1) a) :
    ∑ j ∈ range (p-1), a (p*(j+1)) = 0 := by
  obtain ⟨hm, hk⟩ := cubic_bounds h3
  have he := cubic_residue hp hn
  have hm' : w p*p ≤ m p := (Nat.mul_le_mul_left _ (by omega : p ≤ p+2)).trans hm
  have hsub (j : ℕ) (hj : j ≤ w p*p) : n-j ≡ m p-j [MOD p^2] := by
    apply Nat.ModEq.add_right_cancel' j
    rw [Nat.sub_add_cancel (hj.trans hn'), Nat.sub_add_cancel (hj.trans hm')]
    exact he
  have hb : r-ℓ ≡ m p-L p [MOD p^2] := by
    apply Nat.ModEq.add_right_cancel hℓ
    rw [Nat.sub_add_cancel hr', Nat.sub_add_cancel hm]
    exact cubic_residue hp hr
  apply sum_zero_of_digits hp h3 a _ _ _ h
  · intro j hj hj'
    have hsmall : w p*j ≤ w p*p := Nat.mul_le_mul_left _ hj'
    exact (choose_eq_of_modEq hp (hsub _ hsmall) hj').trans (shift_zero hp hj hj')
  · exact (choose_eq_of_modEq hp hb le_rfl).trans (mL_neg hp h3)
  · have he' := (he.add hb).add_right 1
    rw [hk] at he'
    exact (choose_eq_of_modEq hp he' le_rfl).trans (K_neg hp h3)

/-- For the first power the units digit alone suffices. -/
theorem relation_of_dvd {r ℓ : ℕ} (hp : p.Prime) (a : ℕ → ZMod p)
    (hn : p ∣ n+1) (hr : p ∣ r+1) (hℓ : ℓ ≡ L p [MOD p])
    (hr' : ℓ ≤ r) (hi : i+w p ≤ n)
    (h : P1Raw p n (r-ℓ) (n+(r-ℓ)+1) a i) :
    (i : ZMod p) * (a i - a (i+(p-1))) = ∑ j ∈ range (p-1), a (i+j+1) := by
  have he (x : ℕ) (hx : p ∣ x+1) : (x : ZMod p) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact hx
  have hb : ((r-ℓ : ℕ) : ZMod p) = 1 := by
    have hcast : (ℓ : ZMod p) = (L p : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact hℓ
    rw [Nat.cast_sub hr', he r hr, hcast]
    unfold L w
    rw [Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_add, ZMod.natCast_self,
      Nat.cast_one, Nat.cast_ofNat]
    ring
  have hk : ((n+(r-ℓ)+1 : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_add, Nat.cast_add, he n hn, hb, Nat.cast_one]
    ring
  exact relation_of_casts hp a (he n hn) hb hk hi h

#print axioms sum_zero_of_dvd
#print axioms relation_of_dvd

end GrossCrossings.Directional.LensCartan47
