import GrossCrossings.Directional.BinaryRigid

/-!
# Exact threshold for a second short direction

For a reduced binary plane with Gram determinant 24p, the second basis
norm is below p/6 exactly when the first exceeds 144 (for large p).
For an axis of norm d, the reduced projection with first coefficient a
has a centered lift below p/6 exactly when d exceeds 24a. These are
integer implications. The existence and reduction of the bases are inputs.
-/

namespace GrossCrossings.Directional

private theorem bound_square {m b : ℤ} (hr : 2*|b| ≤ m) :
    4*b^2 ≤ m^2 := by
  have hs : |b|^2 = b^2 := by
    rcases le_total 0 b with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_sq]
  have hm := mul_nonneg (show 0 ≤ m - 2*|b| by omega)
    (show 0 ≤ m + 2*|b| by linarith [abs_nonneg b])
  linarith only [hm, hs]

/-- This direction has no lower cutoff on p, and includes m = 144. -/
theorem plane_single_axis {m c b p : ℤ} (hm : m ≤ 144)
    (hc : 0 < c) (hd : m*c - b^2 = 24*p) : p ≤ 6*c := by
  linarith only [hd, sq_nonneg b, mul_le_mul_of_nonneg_right hm hc.le]

/-- For prime p at least 65536, a weakly reduced plane of determinant
24p with minimum m > 144 is strictly reduced with both basis norms short. -/
theorem plane_large_minimum {m b c p : ℤ} (hp : Prime p) (hp0 : 65536 ≤ p)
    (hr : 2*|b| ≤ m) (hmc : m ≤ c) (hd : m*c - b^2 = 24*p)
    (hm : 144 < m) : 0 < |b| ∧ 2*|b| < m ∧ m < c ∧ 6*c < p := by
  by_cases h192 : 192 ≤ m
  · exact binary_strict hp hr hmc hd h192
  have hc : 0 < c := by omega
  have hcp : 6*c < p := by
    have hm2 : m^2 ≤ 191^2 := by
      nlinarith only [show 0 ≤ m by omega, show m ≤ 191 by omega]
    linarith only [hd, hm2, bound_square hr, hp0,
      mul_le_mul_of_nonneg_right (show 145 ≤ m by omega) hc.le]
  have hdiv : ¬ m ∣ 96*p := by
    intro h
    obtain ⟨t, ht⟩ := h
    rcases hp.dvd_or_dvd (show p ∣ m*t from ⟨96, by linarith only [ht]⟩) with h | h
    · exact (not_le_of_gt (show m < p by omega)) (Int.le_of_dvd (by omega) h)
    obtain ⟨s, rfl⟩ := h
    have hs : m*s = 96 := by
      apply mul_left_cancel₀ hp.ne_zero
      linarith only [ht]
    have hmdiv : m ∣ (96:ℤ) := ⟨s, hs.symm⟩
    have := Int.le_of_dvd (by decide : (0:ℤ) < 96) hmdiv
    omega
  have hb : 0 < |b| := by
    apply abs_pos.mpr
    rintro rfl
    exact hdiv ⟨4*c, by linarith only [hd]⟩
  have hr' : 2*|b| < m := by
    apply lt_of_le_of_ne hr
    intro he
    have he' : m^2 = 4*b^2 := by
      rw [← he]
      rcases le_total 0 b with h | h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_nonpos h]; ring
    exact hdiv ⟨4*c-m, by linarith only [hd, he']⟩
  have hmc' : m < c := by
    apply lt_of_le_of_ne hmc
    intro he
    rw [← he] at hd
    have := sq_nonneg b
    nlinarith [show m ≤ 191 by omega]
  exact ⟨hb, hr', hmc', hcp⟩

theorem plane_threshold {m b c p : ℤ} (hp : Prime p) (hp0 : 65536 ≤ p)
    (hm : 0 < m) (hr : 2*|b| ≤ m) (hmc : m ≤ c)
    (hd : m*c - b^2 = 24*p) : 6*c < p ↔ 144 < m := by
  constructor
  · intro h
    by_contra! low
    exact (not_le_of_gt h) (plane_single_axis low (hm.trans_le hmc) hd)
  · exact fun h => (plane_large_minimum hp hp0 hr hmc hd h).2.2.2

/-- The cubic minimum bound in the projection argument suffices for
the linear auxiliary inequality used below. -/
theorem axis_linear_bound {d p : ℤ} (hp : 65536 ≤ p) (hd : 0 < d)
    (h : 64*d^3 ≤ 729*p^2) : 14*d < p := by
  by_contra! bad
  have hs : p^2 ≤ (14*d)^2 := by nlinarith
  have hd' : 4682 ≤ d := by omega
  linarith only [h, hs, mul_le_mul_of_nonneg_right hd' (sq_nonneg d),
    sq_pos_of_ne_zero hd.ne']

/-- The strict cutoff in the primitive support is essential. At d = 24a
the centered lift still has value at least p/6. -/
theorem axis_threshold {a d t e p : ℤ} (hp : 65536 ≤ p)
    (hd : 0 < d) (hdp : 14*d ≤ p) (ha : 3*a^2 ≤ d)
    (ht : 2*|t| ≤ d) (he : d*e = 4*p*a + t^2) :
    6*e < p ↔ 24*a < d := by
  constructor
  · intro hl
    by_contra! h
    linarith only [mul_lt_mul_of_pos_left hl hd, he, sq_nonneg t,
      mul_le_mul_of_nonneg_left h (show 0 ≤ p by omega)]
  · intro hl
    apply lt_of_mul_lt_mul_left _ hd.le
    have ht2 := bound_square ht
    by_cases hsmall : d < 216
    · by_cases hlow : d ≤ 193
      · have hd2 : d^2 ≤ 193^2 := by nlinarith only [hd, hlow]
        linarith only [he, hp, ht2, hd2,
          mul_le_mul_of_nonneg_left (show 24*a+1 ≤ d by omega) (show 0 ≤ p by omega)]
      · have ha8 : a ≤ 8 := by
          by_contra! h
          nlinarith [show 9 ≤ a by omega]
        have hd2 : d^2 ≤ 215^2 := by nlinarith only [hd, show d ≤ 215 by omega]
        linarith only [he, hp, ht2, hd2,
          mul_le_mul_of_nonneg_left (show 24*a+2 ≤ d by omega) (show 0 ≤ p by omega)]
    · have hgap : 27*a ≤ d := by
        by_cases h8 : a ≤ 8
        · omega
        · nlinarith [show 9 ≤ a by omega]
      linarith only [he, ht2, sq_pos_of_ne_zero hd.ne',
        mul_le_mul_of_nonneg_right hgap (show 0 ≤ p by omega),
        mul_le_mul_of_nonneg_left hdp hd.le]

/-- A reduced primitive block above 144 with no second short direction
has only one possible shape. The excluded diagonal case would have
all three entries equal and greater than one. -/
theorem axis_large_exception {a b w d : ℤ} (hd : 144 < d)
    (hw : 0 ≤ w) (hwa : w ≤ a) (hab : a ≤ b)
    (hprim : ¬ (w = a ∧ a = b)) (he : d = 4*a*b - w^2) (hl : d ≤ 24*a) :
    a = 7 ∧ b = 7 ∧ w = 6 ∧ d = 160 := by
  have ha : 7 ≤ a := by omega
  have hw2 : w^2 ≤ a^2 := by nlinarith
  have h8 : a ≤ 8 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left hab (show 0 ≤ a by omega), show 9 ≤ a by omega]
  rcases show a = 7 ∨ a = 8 by omega with rfl | rfl
  · have hb : b = 7 := by nlinarith
    have hw6 : w = 6 := by
      have : w < 7 := by omega
      by_contra! h
      nlinarith [show w ≤ 5 by omega]
    exact ⟨rfl,hb,hw6,by rw [he, hb, hw6]; decide⟩
  · have hb : b = 8 := by nlinarith
    have : w ≤ 7 := by omega
    nlinarith

end GrossCrossings.Directional
