import GrossCrossings.Directional.LensDenom31

/-!
# Valuations of a reciprocal binomial series

For `N = p^e` the coefficients of the inverse of
`((1 + T)^N - 1)/T` satisfy a triangular convolution. At a positive
degree divisible by `p-1`, precisely one summand attains the valuation
bound. The proof uses only rational arithmetic and the recurrence.
-/

namespace GrossCrossings.Directional.LensSeries31

open Finset GrossCrossings.Directional.LensDenom31

/-- One summand after dividing the convolution by its constant coefficient. -/
def term (p e : ℕ) (c : ℕ → ℚ) (n i : ℕ) : ℚ :=
  ((p ^ e).choose (i + 1) : ℚ) * c (n - i) / (p : ℚ) ^ e

/-- Coefficient recurrence for the reciprocal. -/
def Reciprocal (p e : ℕ) (c : ℕ → ℚ) : Prop :=
  c 0 = 1 / (p : ℚ) ^ e ∧
  ∀ n : ℕ, 0 < n → c n = -(∑ i ∈ Icc 1 (min n (p ^ e - 1)), term p e c n i)

variable {p e n i : ℕ} [hp : Fact p.Prime] {c : ℕ → ℚ}

/-- The convention `padicValRat p 0 = 0` is compatible with nonpositive bounds. -/
private theorem sum_lower {a : ℤ} (ha : a ≤ 0) {S : Finset ℕ} {f : ℕ → ℚ}
    (hf : ∀ j ∈ S, a ≤ padicValRat p (f j)) : a ≤ padicValRat p (∑ j ∈ S, f j) := by
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty, padicValRat.zero] using ha
  | @insert j S hj ih =>
    rw [sum_insert hj]
    by_cases hz : f j + ∑ r ∈ S, f r = 0
    · rw [hz, padicValRat.zero]
      exact ha
    apply le_trans _ (padicValRat.min_le_padicValRat_add hz)
    exact le_min (hf j (mem_insert_self _ _))
      (ih (fun k hk => hf k (mem_insert_of_mem hk)))

/-- One strictly lowest negative valuation survives in a finite sum. -/
private theorem sum_exact {a : ℤ} (ha : a < 0) {S : Finset ℕ} {f : ℕ → ℚ}
    {d : ℕ} (hd : d ∈ S) (heq : padicValRat p (f d) = a)
    (hf : ∀ j ∈ S, j ≠ d → a < padicValRat p (f j)) :
    padicValRat p (∑ j ∈ S, f j) = a := by
  have hrest : a + 1 ≤ padicValRat p (∑ j ∈ S.erase d, f j) := by
    apply sum_lower (by omega)
    intro j hj
    obtain ⟨hjd, hjs⟩ := mem_erase.mp hj
    exact Int.add_one_le_iff.mpr (hf j hjs hjd)
  rw [← add_sum_erase S f hd]
  by_cases hz : ∑ j ∈ S.erase d, f j = 0
  · rwa [hz, add_zero]
  have hne : f d ≠ 0 := by
    intro h
    rw [h, padicValRat.zero] at heq
    omega
  have hs : f d + ∑ j ∈ S.erase d, f j ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h, padicValRat.neg] at heq
    omega
  exact (padicValRat.add_eq_of_lt hs hne hz (by omega)).trans heq

/-- The weight bound becomes strict away from the distinguished term
when the total degree is a multiple of `p-1`. -/
private theorem budget (hi : 0 < i) (hin : i ≤ n) :
    (n - i) / (p - 1) + padicValNat p (i + 1) ≤ n / (p - 1) ∧
    ((p - 1) ∣ n → i ≠ p - 1 →
      (n - i) / (p - 1) + padicValNat p (i + 1) < n / (p - 1)) := by
  have hh : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hweight := weighted_val_le p i
  have hdiv := Nat.div_mul_le_self (n - i) (p - 1)
  have hle : (n - i) / (p - 1) + padicValNat p (i + 1) ≤ n / (p - 1) := by
    apply (Nat.le_div_iff_mul_le hh).mpr
    rw [add_mul, mul_comm (padicValNat p (i + 1))]
    omega
  refine ⟨hle, fun hd hne => lt_of_le_of_ne hle ?_⟩
  intro h
  have he := Nat.div_mul_cancel hd
  rw [← h, add_mul, mul_comm (padicValNat p (i + 1))] at he
  have hcase := (weighted_val_eq_iff p i).mp (by omega)
  omega

/-- A single nonzero summand consumes exactly the valuation of `i+1`. -/
theorem term_valuation (hi : i < p ^ e) (hx : c (n - i) ≠ 0) :
    padicValRat p (term p e c n i) =
      padicValRat p (c (n - i)) - (padicValNat p (i + 1) : ℤ) := by
  have hchoose : ((p ^ e).choose (i + 1) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hi
  have hpow : (p : ℚ) ^ e ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  rw [term, padicValRat.div (mul_ne_zero hchoose hx) hpow, padicValRat.mul hchoose hx,
    padicValRat.of_nat, padicValRat.pow, padicValRat.self hp.out.one_lt, mul_one]
  have hval := choose_val_add hi
  omega

private theorem bound_neg (he : 0 < e) (k : ℕ) : -(e : ℤ) - (k : ℤ) < 0 := by
  omega

/-- The valuation lower bound holds in every degree, and is attained
whenever the degree is divisible by `p-1`. -/
theorem reciprocal_valuation (he : 0 < e) (hc : Reciprocal p e c) (n : ℕ) :
    -(e : ℤ) - ((n / (p - 1) : ℕ) : ℤ) ≤ padicValRat p (c n) ∧
    ((p - 1) ∣ n → padicValRat p (c n) = -(e : ℤ) - ((n / (p - 1) : ℕ) : ℤ)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [hc.1, one_div, padicValRat.self_pow_inv]
      simp
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hh : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
    have hpow : p ≤ p ^ e := by
      simpa only [pow_one] using Nat.pow_le_pow_right hp.out.pos (show 1 ≤ e from he)
    let S := Icc 1 (min n (p ^ e - 1))
    let b : ℤ := -(e : ℤ) - ((n / (p - 1) : ℕ) : ℤ)
    have hb : b < 0 := bound_neg he _
    have hterm (i : ℕ) (his : i ∈ S) :
        b ≤ padicValRat p (term p e c n i) ∧
        ((p - 1) ∣ n → i ≠ p - 1 → b < padicValRat p (term p e c n i)) := by
      obtain ⟨hi, hib⟩ := mem_Icc.mp his
      obtain ⟨hin, hip⟩ := le_min_iff.mp hib
      have hiN : i < p ^ e := by omega
      by_cases hz : c (n - i) = 0
      · rw [term, hz, mul_zero, zero_div, padicValRat.zero]
        exact ⟨hb.le, fun _ _ => hb⟩
      rw [term_valuation hiN hz]
      have hlast := (ih (n - i) (by omega)).1
      obtain ⟨hcost, hstrict⟩ := budget (p := p) hi hin
      unfold b
      refine ⟨by omega, ?_⟩
      intro hd hne
      have hlt := hstrict hd hne
      omega
    rw [hc.2 n hnpos, padicValRat.neg]
    refine ⟨sum_lower hb.le (S := S) (f := term p e c n) (fun i hi => (hterm i hi).1), ?_⟩
    intro hd
    have hpn := Nat.le_of_dvd hnpos hd
    have hmem : p - 1 ∈ S := mem_Icc.mpr ⟨hh, le_min hpn (by omega)⟩
    have hdiv : p - 1 ∣ n - (p - 1) := Nat.dvd_sub hd (dvd_refl _)
    have hrec := (ih (n - (p - 1)) (by omega)).2 hdiv
    have hx : c (n - (p - 1)) ≠ 0 := by
      intro hz
      rw [hz, padicValRat.zero] at hrec
      exact (bound_neg he _).ne' hrec
    have hfloor : (n - (p - 1)) / (p - 1) + 1 = n / (p - 1) := by
      apply Nat.eq_of_mul_eq_mul_right hh
      rw [add_mul, one_mul, Nat.div_mul_cancel hdiv, Nat.div_mul_cancel hd, Nat.sub_add_cancel hpn]
    have heq : padicValRat p (term p e c n (p - 1)) = b := by
      rw [term_valuation (by omega : p - 1 < p ^ e) hx, hrec,
        Nat.sub_add_cancel hp.out.one_lt.le, padicValNat_self]
      unfold b
      omega
    exact sum_exact hb hmem heq (fun j hj hne => (hterm j hj).2 hd hne)

/-- Nonvanishing at the degrees where the bound is attained. -/
theorem reciprocal_ne_zero (he : 0 < e) (hc : Reciprocal p e c) (hd : p - 1 ∣ n) :
    c n ≠ 0 := by
  intro hz
  have hv := (reciprocal_valuation he hc n).2 hd
  rw [hz, padicValRat.zero] at hv
  exact (bound_neg he _).ne' hv

end GrossCrossings.Directional.LensSeries31
