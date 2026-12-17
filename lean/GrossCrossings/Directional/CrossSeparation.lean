import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation of two different ordered pairs of prime rows

A point of a row can lie anywhere within r^6 of the quartic centre 3q².
The proof compares eighth powers directly and never extracts a root.
-/

namespace GrossCrossings.Directional.CrossSeparation

noncomputable section

def modulus (r : ℕ) : ℝ := (13 * (r : ℝ)^4 + 2 * (r : ℝ)^2 - 3) / 12

/-- A row window large enough for either the input or its smooth comparison. -/
structure InRow (R : ℝ) (r : ℕ) (n : ℝ) : Prop where
  prime : r.Prime
  lo : 4 * R / 5 ≤ (r : ℝ)
  hi : (r : ℝ) ≤ R
  close : |n - 3 * (modulus r)^2| ≤ (r : ℝ)^6

variable {R n m n' m' : ℝ} {r s r' s' : ℕ}

theorem window_bounds (hR : 10 ≤ R) (hr : InRow R r n) :
    169 * (r : ℝ)^8 ≤ 48 * n ∧ 48 * n ≤ 169 * ((r : ℝ)^8 + (r : ℝ)^6) := by
  have h5 : 5 ≤ (r : ℝ) := by linarith [hr.lo]
  have h25 : 25 ≤ (r : ℝ)^2 := by nlinarith
  have h4 : 0 ≤ (r : ℝ)^4 := by positivity
  have h6 : 0 ≤ (r : ℝ)^6 := by positivity
  have hq : 48 * (3 * modulus r ^ 2) =
      169 * (r : ℝ)^8 + 52 * (r : ℝ)^6 - 74 * (r : ℝ)^4 - 12 * (r : ℝ)^2 + 9 := by
    unfold modulus
    ring
  obtain ⟨hl, hu⟩ := abs_le.mp hr.close
  have hmul := mul_nonneg (sub_nonneg.mpr h25) h4
  have hsmall : (r : ℝ)^2 ≤ (r : ℝ)^4 := by nlinarith
  constructor
  · linarith only [hl, hq, hmul, hsmall, h4]
  · linarith only [hu, hq, h6, h4, h25]

private theorem step_eight {x y : ℝ} (hx : 0 ≤ x) (hy : x + 1 ≤ y) :
    x^8 + 8*x^7 ≤ y^8 := by
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hy 8)
  linarith only [hx, pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4,
    pow_nonneg hx 5, pow_nonneg hx 6]

private theorem upper_product {a b : ℝ} (ha : 4*R/5 ≤ a) (ha' : a ≤ R)
    (hb : 4*R/5 ≤ b) (hb' : b ≤ R) (hR : 10 ≤ R) :
    (a^8+a^6) * (b^8+b^6) ≤ (a*b)^8 + 5*(a*b)^7 := by
  have ha1 : 1 ≤ a := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hab : a ≤ 2*b := by linarith
  have hba : b ≤ 2*a := by linarith
  have hsmall : a^2 + b^2 + 1 ≤ 5*(a*b) := by
    nlinarith [mul_le_mul_of_nonneg_left hab (by linarith : 0 ≤ a),
      mul_le_mul_of_nonneg_left hba (by linarith : 0 ≤ b)]
  linarith only [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ (a*b)^6 by positivity)]

private theorem ordered_separation (hR : 10 ≤ R)
    (hr : InRow R r n) (hs : InRow R s m) (hr' : InRow R r' n') (hs' : InRow R s' m')
    (hlt : r' * s < r * s') :
    3 * (169 : ℝ)^2 * (4 * R / 5)^14 ≤ 48^2 * (n*m' - n'*m) := by
  obtain ⟨hrl, _⟩ := window_bounds hR hr
  obtain ⟨hsl, hsu⟩ := window_bounds hR hs
  obtain ⟨hrl', hru'⟩ := window_bounds hR hr'
  obtain ⟨hsl', _⟩ := window_bounds hR hs'
  have hl := mul_le_mul hrl hsl' (by positivity)
    (le_trans (by positivity) hrl)
  have hu := mul_le_mul hru' hsu (le_trans (by positivity) hsl) (by positivity)
  have hstep : (r' : ℝ) * s + 1 ≤ (r : ℝ) * s' := by
    exact_mod_cast (Nat.succ_le_of_lt hlt)
  have h8 := step_eight (by positivity) hstep
  have hu' := upper_product hr'.lo hr'.hi hs.lo hs.hi hR
  have hR0 : 0 ≤ R := by linarith
  have hb : (4*R/5)^14 ≤ ((r' : ℝ) * s)^7 := by
    calc
      _ = ((4*R/5)*(4*R/5))^7 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul hr'.lo hs.lo (by positivity) (by positivity)) 7
  linarith only [hl, hu, h8, hu', hb]

private theorem reduced_pair (pr : r.Prime) (ps : s.Prime) (pr' : r'.Prime)
    (hne : r ≠ s) (heq : r * s' = r' * s) : r = r' ∧ s = s' := by
  have hd : r ∣ r' * s := heq ▸ dvd_mul_right r s'
  have he : r = r' := by
    rcases pr.dvd_mul.mp hd with hd | hd
    · exact (Nat.prime_dvd_prime_iff_eq pr pr').mp hd
    · exact (hne ((Nat.prime_dvd_prime_iff_eq pr ps).mp hd)).elim
  subst r'
  exact ⟨rfl, (Nat.eq_of_mul_eq_mul_left pr.pos heq).symm⟩

/-- A quantitative gap for distinct ordered pairs when the first pair is off the diagonal. -/
theorem row_pair_separation (hR : 10 ≤ R)
    (hr : InRow R r n) (hs : InRow R s m) (hr' : InRow R r' n') (hs' : InRow R s' m')
    (hne : r ≠ s) (hdiff : ¬ (r = r' ∧ s = s')) :
    3 * (169 : ℝ)^2 * (4 * R / 5)^14 ≤ 48^2 * |n*m' - n'*m| := by
  rcases lt_trichotomy (r * s') (r' * s) with h | h | h
  · have hh := ordered_separation hR hr' hs' hr hs h
    linarith only [hh, neg_le_abs (n*m' - n'*m)]
  · exact (hdiff (reduced_pair hr.prime hs.prime hr'.prime hne h)).elim
  · exact le_trans (ordered_separation hR hr hs hr' hs' h)
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

theorem equal_cross_product (hR : 10 ≤ R)
    (hr : InRow R r n) (hs : InRow R s m) (hr' : InRow R r' n') (hs' : InRow R s' m')
    (hne : r ≠ s) (heq : n*m' = n'*m) : r = r' ∧ s = s' := by
  by_contra hdiff
  have h := row_pair_separation hR hr hs hr' hs' hne hdiff
  rw [heq, sub_self, abs_zero, mul_zero] at h
  have hR0 : 0 < R := by linarith
  exact (not_lt_of_ge h) (by positivity)

/-- Both orientations are obtained by choosing the fixed pair of factors
as u and u', and the two common neighbours as v and v'. -/
theorem shared_neighbour_unique {u u' v v' : ℝ} (hR : 10 ≤ R)
    (hr : InRow R r (u*v)) (hs : InRow R s (u'*v))
    (hr' : InRow R r' (u*v')) (hs' : InRow R s' (u'*v'))
    (hne : r ≠ s) : r = r' ∧ s = s' :=
  equal_cross_product hR hr hs hr' hs' hne (by ring)

private theorem row_size (hR : 10 ≤ R) (hr : 4 * R / 5 ≤ (r : ℝ)) :
    0 ≤ modulus r ∧ 4 * modulus r ≤ 5 * (r : ℝ)^4 ∧ (r : ℝ)^4 ≤ (r : ℝ)^6 := by
  have hr2 : 1 ≤ (r : ℝ)^2 := by
    have h1 : 1 ≤ (r : ℝ) := by linarith
    nlinarith
  have hr4 : (r : ℝ)^2 ≤ (r : ℝ)^4 := by nlinarith
  unfold modulus
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith only [mul_le_mul_of_nonneg_right hr2 (show 0 ≤ (r : ℝ)^4 by positivity)]

/-- The input box fits in the row once the small-scale inequality holds. -/
theorem input_row {H j l : ℝ} (hR : 10 ≤ R) (hp : r.Prime)
    (hr : 4 * R / 5 ≤ (r : ℝ)) (hr' : (r : ℝ) ≤ R)
    (hH : 0 ≤ H) (hsmall : 20 * H ≤ (r : ℝ)^2) (hj : 4*H ≤ j) (hj' : j ≤ 5*H)
    (hl : H ≤ l) (hl' : l ≤ 2*H) :
    InRow R r (3 * modulus r ^ 2 + 4 * modulus r * (j-l) - 4 * j^2) := by
  obtain ⟨hq, hq', h46⟩ := row_size hR hr
  have hpos : 0 ≤ j-l := by linarith
  have hdiff : j-l ≤ 4*H := by linarith
  have hmul := mul_le_mul hq' hdiff hpos (by positivity)
  have hc := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ (r : ℝ)^4 by positivity)
  have hj2 : 4 * j ^ 2 ≤ (r : ℝ)^4 := by
    have he : 2*j ≤ (r : ℝ)^2 := by linarith
    have he' : 0 ≤ 2*j := by linarith
    linarith only [pow_le_pow_left₀ he' he 2]
  refine ⟨hp, hr, hr', abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [mul_nonneg (show 0 ≤ 4 * modulus r by positivity) hpos, hj2, h46]
  · linarith only [hmul, hc, sq_nonneg j]

/-- The smooth comparison window fits under the same small-scale inequality. -/
theorem comparison_row {H z : ℝ} (hR : 10 ≤ R) (hp : r.Prime)
    (hr : 4 * R / 5 ≤ (r : ℝ)) (hr' : (r : ℝ) ≤ R)
    (hH : 0 ≤ H) (hsmall : 20 * H ≤ (r : ℝ)^2) (hz : 2 ≤ z) (hz' : z ≤ 4) :
    InRow R r (3 * modulus r ^ 2 + 4 * modulus r * H * z) := by
  obtain ⟨hq, hq', _⟩ := row_size hR hr
  have hz0 : 0 ≤ z := by linarith
  have hzH : H*z ≤ 4*H := by linarith only [mul_le_mul_of_nonneg_left hz' hH]
  have hmul := mul_le_mul hq' hzH (by positivity) (by positivity)
  have hc := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ (r : ℝ)^4 by positivity)
  refine ⟨hp, hr, hr', ?_⟩
  rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
  linarith only [hmul, hc]

end
end GrossCrossings.Directional.CrossSeparation
