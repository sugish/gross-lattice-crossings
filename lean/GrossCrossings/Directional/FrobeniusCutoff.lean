import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An algebraic first-return certificate for four denominations

This file proves the finite inequality in §4 of `frobenius-cutoff.md`.
The input is the peak-height inequality (4) and the elementary profile
bounds. The probability arguments producing these are separate.
The proof uses three affine lower bounds and endpoint discriminants.
-/

namespace GrossCrossings.Directional.FrobeniusCutoff

noncomputable section

/-- The correction a/3 + a²/(12(H-a)) divided by H for a = 2H/(3y). -/
def corr (y : ℝ) := (1 / y + 1 / (3 * y - 2)) / 6

def d (H : ℝ) := H - 1 - max 0 (H - 2) ^ 2 / 2

def gap (p H y z : ℝ) : ℝ :=
  (1 + 3 * y / 2) * p - 1 + 14 / 25 * (d H - H * corr y) +
    63 / 50 * min 1 (2 * H / 3) * z

private def good (A B D : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧ (D + 8 / 25 * B)^2 < 4 * A * B * (17 / 100)

private lemma quadratic {p H A B D : ℝ} (hp : 0 < p)
    (h : 17 / 100 + 8 / 25 * p ≤ H * p) (hg : good A B D) :
    0 < A * p + B * H + D := by
  obtain ⟨ha, hb, hd⟩ := hg
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * A * B by positivity)
  have hs := sq_nonneg (2 * A * p + D + 8 / 25 * B)
  have ht : 0 < (4 * A * p) * (A * p + B * H + D) := by
    linarith only [hm, hs, hd]
  exact pos_of_mul_pos_right ht (by positivity)

private def cert (y z : ℝ) : Prop :=
  good (1 + 3 * y / 2) (14 / 25 * (1 - corr y) + 21 / 25 * z) (-39 / 25) ∧
  good (1 + 3 * y / 2) (14 / 25 * (1 - corr y)) (63 / 50 * z - 39 / 25) ∧
  good (1 + 3 * y / 2) (14 / 25 * (5 / 8 - corr y)) (63 / 50 * z - 57 / 50)

private lemma point {p H y z : ℝ} (hp : 0 < p) (h : 17 / 100 + 8 / 25 * p ≤ H * p)
    (hH : H ≤ 11 / 4) (hc : cert y z) : 0 < gap p H y z := by
  obtain ⟨h₁, h₂, h₃⟩ := hc
  unfold gap d
  by_cases hb : H ≤ 3 / 2
  · rw [min_eq_right (by linarith : 2 * H / 3 ≤ 1), max_eq_left (by linarith : H - 2 ≤ 0)]
    linarith only [quadratic hp h h₁]
  rw [min_eq_left (by linarith : 1 ≤ 2 * H / 3)]
  by_cases hd : H ≤ 2
  · rw [max_eq_left (by linarith : H - 2 ≤ 0)]
    linarith only [quadratic hp h h₂]
  rw [max_eq_right (by linarith : 0 ≤ H - 2)]
  have hr := mul_nonneg (show 0 ≤ H - 2 by linarith) (show 0 ≤ 11 / 4 - H by linarith)
  linarith only [quadratic hp h h₃, hr]

def low (y : ℝ) : ℝ := 11 / 15 - y / 4 + (19 / 10 - y) / 12
def mid (y : ℝ) : ℝ := 11 / 15 - y / 4
def high (y : ℝ) : ℝ := 441 / 2500 * (76 / 25 - y)

private theorem endpoints :
    cert (36 / 25) (low (36 / 25)) ∧ cert (17 / 10) (low (17 / 10)) ∧
    cert (17 / 10) (mid (17 / 10)) ∧ cert (13 / 5) (mid (13 / 5)) ∧
    cert (13 / 5) (high (13 / 5)) ∧ cert (76 / 25) (high (76 / 25)) := by
  norm_num [cert, good, corr, low, mid, high]

private lemma secant {l y r : ℝ} (hl : 0 < l) (hly : l ≤ y) (hyr : y ≤ r) :
    (r - l) * (1 / y) ≤ (r - y) * (1 / l) + (y - l) * (1 / r) := by
  have hy := hl.trans_le hly
  have hr := hy.trans_le hyr
  have ht := mul_nonneg (mul_nonneg (sub_nonneg.mpr hly) (sub_nonneg.mpr hyr))
    (sub_nonneg.mpr (hly.trans hyr))
  field_simp
  linarith only [ht]

private lemma corr_secant {l y r : ℝ} (hl : 2 / 3 < l) (hly : l ≤ y) (hyr : y ≤ r) :
    (r - l) * corr y ≤ (r - y) * corr l + (y - l) * corr r := by
  have h₁ := secant (show 0 < l by linarith) hly hyr
  have h₂ := secant (show 0 < 3 * l - 2 by linarith)
    (show 3 * l - 2 ≤ 3 * y - 2 by linarith) (show 3 * y - 2 ≤ 3 * r - 2 by linarith)
  unfold corr
  linarith only [h₁, h₂]

private lemma segment {p H y l r : ℝ} (hH : 0 < H)
    (hl : 2 / 3 < l) (hlr : l < r) (hly : l ≤ y) (hyr : y ≤ r)
    (u v : ℝ) (h₁ : 0 < gap p H l (u - v * l)) (h₂ : 0 < gap p H r (u - v * r)) :
    0 < gap p H y (u - v * y) := by
  have hc := mul_le_mul_of_nonneg_left (corr_secant hl hly hyr) hH.le
  have hm : 0 < (r-y) * gap p H l (u-v*l) + (y-l) * gap p H r (u-v*r) := by
    rcases hly.eq_or_lt with h|h
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr (h ▸ hlr)) h₁) (mul_nonneg (sub_nonneg.mpr hly) h₂.le)
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hyr) h₁.le) (mul_pos (sub_pos.mpr h) h₂)
  have ht : 0 < (r-l) * gap p H y (u-v*y) := by
    unfold gap at *
    linarith only [hc, hm]
  exact pos_of_mul_pos_right ht (sub_nonneg.mpr hlr.le)

private lemma gap_mono {p H y z w : ℝ} (hH : 0 < H)
    (h : z ≤ w) (hg : 0 < gap p H y z) : 0 < gap p H y w := by
  have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ 63 / 50 * min 1 (2*H/3) by positivity)
  unfold gap at *
  linarith only [ht, hg]

private lemma large {p H y : ℝ} (hp : 0 < p) (hH : 0 < H)
    (hy : 76 / 25 ≤ y) (hg : 0 < gap p H (76 / 25) (high (76 / 25))) :
    0 < gap p H y 0 := by
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 76 / 25) hy
  have h₂ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3 * (76 / 25) - 2)
    (show 3 * (76 / 25) - 2 ≤ 3 * y - 2 by linarith)
  have hc : corr y ≤ corr (76 / 25) := by
    unfold corr
    linarith only [h₁, h₂]
  unfold high at hg
  unfold gap at *
  linarith only [hg, mul_le_mul_of_nonneg_left hc hH.le, mul_le_mul_of_nonneg_left hy hp.le]

/-- A concave interpolation of six endpoint evaluations.
The term z may be any common majorant of the relevant affine functions. -/
theorem gap_of_lines {p H y z : ℝ} (hp : 0 < p) (hH : 0 < H)
    (hh : H ≤ 11 / 4) (h : 17 / 100 + 8 / 25 * p ≤ H * p)
    (hy : 36 / 25 ≤ y) (hz : 0 ≤ z)
    (h₁ : y ≤ 17 / 10 → low y ≤ z)
    (h₂ : 17 / 10 ≤ y → y ≤ 13 / 5 → mid y ≤ z)
    (h₃ : 13 / 5 ≤ y → y ≤ 76 / 25 → high y ≤ z) :
    0 < gap p H y z := by
  obtain ⟨a, b, c, d', e, f⟩ := endpoints
  rcases le_total y (17/10) with hi|lo
  · apply gap_mono hH (h₁ hi)
    have aux : ∀ t, low t = 107/120 - (1/3)*t := by intro t; unfold low; ring
    rw [aux]
    apply segment hH (by norm_num) (by norm_num) hy hi
    · rw [← aux]
      exact point hp h hh a
    · rw [← aux]
      exact point hp h hh b
  rcases le_total y (13/5) with hi|lo'
  · apply gap_mono hH (h₂ lo hi)
    have aux : ∀ t, mid t = 11/15 - (1/4)*t := by intro t; unfold mid; ring
    rw [aux]
    apply segment hH (by norm_num) (by norm_num) lo hi
    · rw [← aux]
      exact point hp h hh c
    · rw [← aux]
      exact point hp h hh d'
  rcases le_total y (76/25) with hi|lo''
  · apply gap_mono hH (h₃ lo' hi)
    have aux : ∀ t, high t = 441/2500*(76/25) - (441/2500)*t := by intro t; unfold high; ring
    rw [aux]
    apply segment hH (by norm_num) (by norm_num) lo' hi
    · rw [← aux]
      exact point hp h hh e
    · rw [← aux]
      exact point hp h hh f
  exact gap_mono hH hz (large hp hH lo'' (point hp h hh f))

/-- Integral of z(t-z)₊ over the unit interval. -/
def J (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then t^3 / 6 else t / 2 - 1 / 3

def psi (y : ℝ) : ℝ := (J (18/5-y) + J (12/5-y))/2 - J (2-y)

private lemma J_zero {t : ℝ} (h : t ≤ 0) : J t = 0 := by
  simp [J, h]

private lemma J_cube {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : J t = t^3/6 := by
  rcases h₀.eq_or_lt with h|h
  · rw [← h]
    norm_num [J]
  simp [J, not_le.mpr h, h₁]

private lemma J_linear {t : ℝ} (h : 1 ≤ t) : J t = t/2 - 1/3 := by
  rcases h.eq_or_lt with h|h
  · rw [← h]
    norm_num [J]
  simp [J, not_le.mpr h, not_le.mpr (show 0 < t by linarith)]

private lemma J_nonneg (t : ℝ) : 0 ≤ J t := by
  rcases le_total t 0 with h|h
  · rw [J_zero h]
  rcases le_total t 1 with h'|h'
  · rw [J_cube h h']
    positivity
  rw [J_linear h']
  linarith

private lemma low_le {y : ℝ} (hl : 36 / 25 ≤ y) (hu : y ≤ 17 / 10) :
    low y ≤ psi y := by
  unfold psi low
  rw [J_linear (show 1 ≤ 18/5-y by linarith),
    J_cube (show 0 ≤ 12/5-y by linarith) (by linarith),
    J_cube (show 0 ≤ 2-y by linarith) (by linarith)]
  have h := mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg (2-y-8/25))
  linarith only [h, hl]

private lemma mid_le {y : ℝ} (hl : 17 / 10 ≤ y) (hu : y ≤ 13 / 5) :
    mid y ≤ psi y := by
  unfold psi mid
  rw [J_linear (show 1 ≤ 18/5-y by linarith)]
  rcases le_total 2 y with h|h
  · rw [J_zero (show 2-y ≤ 0 by linarith)]
    linarith only [J_nonneg (12/5-y)]
  rw [J_cube (show 0 ≤ 12/5-y by linarith) (by linarith),
    J_cube (show 0 ≤ 2-y by linarith) (by linarith)]
  have ht := mul_nonneg (show 0 ≤ 6/5 - (2-y) by linarith) (sq_nonneg (2-y))
  linarith only [ht, h]

private lemma high_le {y : ℝ} (hl : 13 / 5 ≤ y) (hu : y ≤ 76 / 25) :
    high y ≤ psi y := by
  unfold psi high
  rw [J_cube (show 0 ≤ 18/5-y by linarith) (by linarith),
    J_zero (show 12/5-y ≤ 0 by linarith), J_zero (show 2-y ≤ 0 by linarith)]
  have ht := mul_nonneg (show 0 ≤ 18/5-y + 42/25 by linarith) (sq_nonneg (18/5-y-21/25))
  linarith only [ht]

private lemma psi_nonneg {y : ℝ} (h : 36 / 25 ≤ y) : 0 ≤ psi y := by
  rcases le_total y 2 with hu|hu
  · rcases le_total y (17/10) with ht|ht
    · have hl := low_le h ht
      unfold low at hl
      linarith
    have hl := mid_le ht (by linarith)
    unfold mid at hl
    linarith
  unfold psi
  rw [J_zero (show 2-y ≤ 0 by linarith)]
  linarith only [J_nonneg (18/5-y), J_nonneg (12/5-y)]

/-- Tangent to the rational lower bound on H p at p = 1/8. -/
private lemma tangent {H p : ℝ} (hp : p ≤ 1 / 4)
    (h : 9 / 25 * (1 - p) < 2 * H * p * (1 - 2 * p)) :
    17 / 100 + 8 / 25 * p ≤ H * p := by
  have h₁ : 0 < 1 - 2 * p := by linarith
  apply le_of_mul_le_mul_right _ h₁
  linarith only [h, sq_nonneg (8*p-1)]

/-- The rational certificate for (8) in the compact range. This even
allows y above 11. The hypothesis on p is the peak bound (4). -/
theorem no_first_return {p H y : ℝ}
    (hp : 0 < p) (hpu : p ≤ 1 / 4)
    (hH : 0 < H) (hh : H ≤ 11 / 4) (hy : 36 / 25 ≤ y)
    (hpeak : 9 / 25 * (1 - p) < 2 * H * p * (1 - 2 * p)) :
    4 * (1-p-14/25 * max 0 (d H - H * corr y))/(3*y) <
      2*p + 3*(14/25) * min 1 (2*H/3) * psi y / y := by
  have hg := gap_of_lines hp hH hh (tangent hpu hpeak) hy (psi_nonneg hy)
    (low_le hy) mid_le high_le
  unfold gap at hg
  have hy' : 0 < y := by linarith
  have hm := le_max_right (0:ℝ) (d H - H * corr y)
  rw [mul_comm (2:ℝ) H] at hg
  field_simp
  linarith only [hg, hm]

/-- The piecewise definition agrees with the truncated-power formula. -/
theorem J_eq (v : ℝ) : J v =
    (max 0 v ^ 3 - max 0 (v-1) ^ 3 - 3 * max 0 (v-1) ^ 2) / 6 := by
  rcases le_total v 0 with h|h
  · rw [J_zero h, max_eq_left h, max_eq_left (show v-1 ≤ 0 by linarith)]
    ring
  rw [max_eq_right h]
  rcases le_total v 1 with hu|hu
  · rw [J_cube h hu, max_eq_left (show v-1 ≤ 0 by linarith)]
    ring
  rw [J_linear hu, max_eq_right (show 0 ≤ v-1 by linarith)]
  ring

/-- The correction in (7), including the constant part for H above 11/4. -/
def correction (H a : ℝ) : ℝ :=
  14/25 * max 0 (d (min H (11/4)) - a/3 - a^2/(12*(H-a)))

private lemma corr_eq {H a : ℝ} (hH : 27/25 < H) (ha : 0 < a) (ha' : a ≤ 1/2) :
    H * corr (2*H/(3*a)) = a/3 + a^2/(12*(H-a)) := by
  have h₀ : 0 < H := by linarith
  have hm : 0 < H-a := by linarith
  have h₁ : 0 < 3 * (2*H/(3*a)) - 2 := by
    rw [← mul_div_assoc, sub_pos, lt_div_iff₀ (by positivity)]
    linarith
  unfold corr
  field_simp
  ring

private lemma correction_large {H a : ℝ} (hh : 11/4 ≤ H) (ha : 0 < a) (ha' : a ≤ 1/2) :
    7/10 < correction H a := by
  have ha₂ : a^2/(12*(H-a)) ≤ 1/108 := by
    apply (div_le_iff₀ (by linarith : 0 < 12*(H-a))).mpr
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha')]
  unfold correction d
  rw [min_eq_right hh, max_eq_right (show (0:ℝ) ≤ 11/4-2 by norm_num)]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 14/25))
  linarith

/-- No first return, without an upper bound on H.
Here P = F(H), p is the common mass of the two intervals adjacent to H,
and L, M, T are A(b), A(H), A(3b) in the proof. The hypotheses are
exactly the probability estimates before the final algebraic comparison. -/
theorem return_expression_pos {p P H a L M T : ℝ}
    (hp : 0 < p) (hP : 3*p ≤ P) (hP' : P ≤ 1-p)
    (hH : 0 < H) (ha : 0 < a) (ha' : a ≤ 1/2)
    (hpeak : 9/25 < 2*H*p - 2*H*p^2/P)
    (hL : 14/25 * min 1 (2*H/3) * psi (2*H/(3*a)) / (2*H/(3*a)) ≤ L)
    (hM : M ≤ a/(2*H) * (1-p-correction H a))
    (hT : 0 ≤ T) : 0 < 2*p + 3*L - 4*M + T := by
  have hpu : p ≤ 1/4 := by linarith
  have hP₀ : 0 < P := by linarith
  have hu : 0 < 1-p := by linarith
  have hpeak' : 9 / 25 * (1 - p) < 2 * H * p * (1 - 2 * p) := by
    have hm := div_le_div_of_nonneg_left (show 0 ≤ 2*H*p^2 by positivity) hP₀ hP'
    have hr : 2*H*p^2/(1-p) < 2*H*p-9/25 := by linarith
    rw [div_lt_iff₀ hu] at hr
    linarith only [hr]
  have hH' : 27/25 < H := by
    have hm := mul_nonneg hH.le
      (mul_nonneg (show 0 ≤ 1-4*p by linarith) (show 0 ≤ 1-3*p by linarith))
    apply lt_of_mul_lt_mul_right _ hu.le
    linarith only [hm, hpeak']
  have hy : 36/25 ≤ 2*H/(3*a) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rcases le_total H (11/4) with hh|hh
  · have hc : correction H a = 14/25 * max 0 (d H - H * corr (2*H/(3*a))) := by
      unfold correction
      rw [min_eq_left hh, corr_eq hH' ha ha', ← sub_add_eq_sub_sub]
    have he := no_first_return hp hpu hH hh hy hpeak'
    rw [← hc] at he
    have hr : 4 * M ≤ 4 * (1-p-correction H a)/(3*(2*H/(3*a))) := by
      calc
        _ ≤ 4 * (a/(2*H) * (1-p-correction H a)) := by linarith
        _ = _ := by field_simp
    simp only [div_eq_mul_inv] at hr he hL
    linarith only [hr, he, hL, hT]
  have hc := correction_large hh ha ha'
  have hm : 4*M*H ≤ 3/10 := by
    have hm' := mul_le_mul_of_nonneg_left hM (show 0 ≤ 4*H by positivity)
    have he : 4*H*(a/(2*H)*(1-p-correction H a)) = 2*a*(1-p-correction H a) := by
      field_simp
      ring
    have ht := mul_le_mul_of_nonneg_left (show 1-p-correction H a ≤ 3/10 by linarith) ha.le
    linarith only [hm', he, ht, ha']
  have ht : 4*M < 2*p := by
    apply lt_of_mul_lt_mul_right _ hH.le
    linarith only [hm, hpeak, show 0 ≤ 2*H*p^2/P by positivity]
  have hl : 0 ≤ L := hL.trans' (by have := psi_nonneg hy; positivity)
  linarith

end

end GrossCrossings.Directional.FrobeniusCutoff
