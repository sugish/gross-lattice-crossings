import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strictly reduced binary planes

The Gram entries are a, b, c, so the middle coefficient of the form is 2b.
Only strict reduction is needed for rigidity. No determinant condition is
imposed on an integral endomorphism preserving these three entries.
-/

namespace GrossCrossings.Directional

def binaryNorm (a b c x y : ℤ) : ℤ := a*x^2 + 2*b*x*y + c*y^2

private theorem int_sq_ge_one {x : ℤ} (hx : x ≠ 0) : 1 ≤ x^2 := by
  have := sq_pos_of_ne_zero hx
  omega

private theorem int_sq_one {x : ℤ} (hx : x^2 = 1) : x = 1 ∨ x = -1 := by
  have hf : (x-1)*(x+1) = 0 := by linarith only [hx]
  rcases mul_eq_zero.mp hf with h | h <;> omega

/-- Both coordinates nonzero force the value above the second diagonal. -/
theorem binary_mixed {a b c x y : ℤ} (hr : 2*|b| < a) (hac : a < c)
    (hx : x ≠ 0) (hy : y ≠ 0) : c < binaryNorm a b c x y := by
  have h₁ := mul_le_mul_of_nonneg_left (int_sq_ge_one hx)
    (show 0 ≤ a - |b| by linarith [abs_nonneg b])
  have h₂ := mul_le_mul_of_nonneg_left (int_sq_ge_one hy)
    (show 0 ≤ c - |b| by linarith [abs_nonneg b])
  unfold binaryNorm
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb] at hr h₁ h₂
    linarith only [hr, h₁, h₂, mul_nonneg hb (sq_nonneg (x+y))]
  · rw [abs_of_nonpos hb] at hr h₁ h₂
    linarith only [hr, h₁, h₂, mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg (x-y))]

/-- In particular the only nonzero vectors of value at most a are ±e₁. -/
theorem binary_shortest {a b c x y : ℤ} (hr : 2*|b| < a) (hac : a < c)
    (hv : x ≠ 0 ∨ y ≠ 0) (hle : binaryNorm a b c x y ≤ a) :
    (x = 1 ∨ x = -1) ∧ y = 0 := by
  have ha : 0 < a := by linarith [abs_nonneg b]
  have hy : y = 0 := by
    by_contra hy
    by_cases hx : x = 0
    · subst x
      unfold binaryNorm at hle
      linarith only [hac, hle, mul_le_mul_of_nonneg_left (int_sq_ge_one hy) (ha.trans hac).le]
    · exact (not_lt_of_ge hle) (hac.trans (binary_mixed hr hac hx hy))
  subst y
  refine ⟨int_sq_one ?_, rfl⟩
  have hx : x ≠ 0 := hv.resolve_right (not_not.mpr rfl)
  unfold binaryNorm at hle
  have h : x^2 ≤ 1 := le_of_mul_le_mul_left (by linarith only [hle] : a*x^2 ≤ a*1) ha
  exact le_antisymm h (int_sq_ge_one hx)

/-- An integral matrix whose columns (x,y) and (u,v) preserve the binary
Gram entries is I or -I. No primitivity or invertibility input is required. -/
theorem binary_rigid {a b c x y u v : ℤ} (hb : 0 < |b|) (hr : 2*|b| < a)
    (hac : a < c) (h₁ : binaryNorm a b c x y = a)
    (h₂ : binaryNorm a b c u v = c)
    (h₃ : a*x*u + b*(x*v + y*u) + c*y*v = b) :
    (x = 1 ∨ x = -1) ∧ y = 0 ∧ u = 0 ∧ v = x := by
  have ha : 0 < a := by linarith
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    rw [h.1, h.2] at h₁
    unfold binaryNorm at h₁
    linarith
  obtain ⟨hx, rfl⟩ := binary_shortest hr hac hne h₁.le
  have hu : u = 0 := by
    by_contra hu
    have hv : v = 0 := by
      by_contra hv
      exact (binary_mixed hr hac hu hv).ne h₂.symm
    rw [hv] at h₃
    have hsmall := abs_lt.mp (show |b| < a by linarith)
    rcases hx with rfl | rfl
    · rcases lt_or_gt_of_ne hu with h | h
      · linarith only [h₃, hsmall.1, mul_le_mul_of_nonneg_left (show u ≤ -1 by omega) ha.le]
      · linarith only [h₃, hsmall.2, mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) ha.le]
    · rcases lt_or_gt_of_ne hu with h | h
      · linarith only [h₃, hsmall.2, mul_le_mul_of_nonneg_left (show u ≤ -1 by omega) ha.le]
      · linarith only [h₃, hsmall.1, mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) ha.le]
  refine ⟨hx,rfl,hu,?_⟩
  rw [hu] at h₃
  apply mul_left_cancel₀ (abs_pos.mp hb)
  rcases hx with rfl | rfl <;> linarith only [h₃]

/-- When the determinant is 24p, both basis norms are below p/6 as
soon as a ≥ 192. This implication has no further lower cutoff on p. -/
theorem binary_short_basis {a b c p : ℤ} (hr : 2*|b| < a) (hac : a < c)
    (hdet : a*c - b^2 = 24*p) (ha : 192 ≤ a) : 6*a < p ∧ 6*c < p := by
  have ha0 : 0 < a := by omega
  have hc0 : 0 < c := by omega
  have hsq : (2*|b|)^2 < a^2 := by
    have h := mul_pos (show 0 < a - 2*|b| by linarith)
      (show 0 < a + 2*|b| by linarith [abs_nonneg b])
    linarith only [h]
  have habs : |b|^2 = b^2 := by
    rcases le_total 0 b with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_sq]
  rw [mul_pow, habs] at hsq
  have h : 6*c < p := by
    linarith only [hsq, hdet, mul_lt_mul_of_pos_left hac ha0,
      mul_le_mul_of_nonneg_right ha hc0.le]
  omega

private theorem no_small_factors {p x y : ℤ} (hp : Prime p)
    (h : p ∣ x*y) (hx : 0 < x ∧ x < p) (hy : 0 < y ∧ y < p) : False := by
  rcases hp.dvd_or_dvd h with h | h
  · exact (not_le_of_gt hx.2) (Int.le_of_dvd hx.1 h)
  · exact (not_le_of_gt hy.2) (Int.le_of_dvd hy.1 h)

/-- For prime p the weak reduction inequalities already suffice once
the minimum reaches 192. Every boundary case factors a multiple of p
into two positive factors smaller than p. -/
theorem binary_strict {a b c p : ℤ} (hp : Prime p)
    (hr : 2*|b| ≤ a) (hac : a ≤ c) (hd : a*c - b^2 = 24*p) (ha : 192 ≤ a) :
    0 < |b| ∧ 2*|b| < a ∧ a < c ∧ 6*c < p := by
  have ha0 : 0 < a := by omega
  have hc0 : 0 < c := by omega
  have hs : |b|^2 = b^2 := by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb]
    · rw [abs_of_nonpos hb, neg_sq]
  have hsq : 4*b^2 ≤ a^2 := by
    have hm := mul_nonneg (show 0 ≤ a - 2*|b| by omega)
      (show 0 ≤ a + 2*|b| by linarith [abs_nonneg b])
    linarith only [hm, hs]
  have hcp : 6*c ≤ p := by
    linarith only [hsq, hd, mul_le_mul_of_nonneg_left hac ha0.le,
      mul_le_mul_of_nonneg_right ha hc0.le]
  have hb : 0 < |b| := by
    apply abs_pos.mpr
    rintro rfl
    have hdv : p ∣ a*c := ⟨24, by linarith only [hd]⟩
    exact no_small_factors hp hdv (by omega) (by omega)
  have hr' : 2*|b| < a := by
    apply lt_of_le_of_ne hr
    intro he
    have he' : a^2 = 4*b^2 := by rw [← he, mul_pow, hs]; ring
    have hdv : p ∣ a*(4*c-a) := ⟨96, by linarith only [hd, he']⟩
    exact no_small_factors hp hdv (by omega) (by omega)
  have hac' : a < c := by
    apply lt_of_le_of_ne hac
    intro he
    rw [← he] at hd
    have hdv : p ∣ (a-|b|)*(a+|b|) := ⟨24, by linarith only [hd, hs]⟩
    exact no_small_factors hp hdv (by omega) (by omega)
  exact ⟨hb, hr', hac', (binary_short_basis hr' hac' hd ha).2⟩

end GrossCrossings.Directional
