import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite test for all shifts at any offset

Write 0 < r < 1/2. A strict violation in a disk of denominator
q ≥ 1/(2r) gives a strict violation at some smaller positive
denominator. All boundary points are retained, including tangencies
at integral 1/(2r). See paper/directional/pairs/marked-farey.md.
-/

namespace GrossCrossings.Directional.FareyDescent

/-- Either a common factor shortens the fraction or there is a
unimodular left parent. The argument also handles negative numerators. -/
theorem parent {q : ℕ} (hq : 2 ≤ q) (s : ℤ) :
    ∃ b : ℕ, 0 < b ∧ b < q ∧ ∃ a : ℤ, s*b = a*q ∨ s*b = a*q + 1 := by
  let f : Fin q → Fin q := fun i => ⟨((s*i.val) % (q : ℤ)).toNat, by
    have hm := Int.emod_lt_of_pos (s*i.val) (show (0 : ℤ) < q by omega)
    omega⟩
  have dec (i : Fin q) : s*i.val = (s*i.val / q)*q + (f i).val := by
    dsimp [f]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    rw [Int.emod_def]
    ring
  by_cases hin : Function.Injective f
  · obtain ⟨i, hi⟩ := Finite.surjective_of_injective hin ⟨1, hq⟩
    have h := dec i
    rw [hi] at h
    change s*i.val = (s*i.val / q)*q + (↑(1 : ℕ) : ℤ) at h
    rw [Nat.cast_one] at h
    refine ⟨i.val, ?_, i.isLt, s*i.val / q, Or.inr h⟩
    by_contra! hz
    simp [show i.val = 0 by omega] at h
  · have collision (i j : Fin q) (hlt : j.val < i.val) (he : f i = f j) :
        ∃ b : ℕ, 0 < b ∧ b < q ∧ ∃ a : ℤ, s*b = a*q ∨ s*b = a*q + 1 := by
      refine ⟨i.val-j.val, by omega, by omega, s*i.val / q - s*j.val / q, Or.inl ?_⟩
      have hi := dec i
      rw [he] at hi
      rw [Nat.cast_sub hlt.le]
      linarith only [hi, dec j]
    apply Classical.byContradiction
    intro he
    apply hin
    intro i j hij
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (he (collision j i h hij.symm)).elim
    · exact h
    · exact (he (collision i j h hij)).elim

/-- The squared length gained when the horizontal shift is -t. -/
def gain (r t w : ℝ) : ℝ := r^2 - ((r-t)^2 + w^2)

private theorem scale (r q b u y : ℝ) :
    q^2 * gain r u (b*y) = 2*r*q*(q*u) - (q*u)^2 - b^2*(q*y)^2 := by
  unfold gain
  ring

/-- A rightward disk lies in a parent disk. In the second alternative
the parent disk points left, so the horizontal coordinate is reflected. -/
theorem smaller_gain {r q b s a x y : ℝ} (hr : 0 < r) (hb : 0 < b) (hbq : b < q)
    (ht : 1 ≤ 2*r*q) (hp : s*b = a*q ∨ s*b = a*q+1)
    (h : 0 < gain r (q*x-s) (q*y)) :
    0 < gain r (b*x-a) (b*y) ∨ 0 < gain r ((s-a)-(q-b)*x) ((q-b)*y) := by
  have hq := hb.trans hbq
  have hd := sub_pos.mpr hbq
  have hs : 0 < (q*x-s)*(2*r-(q*x-s)) := by
    unfold gain at h
    linarith only [h, sq_nonneg (q*y)]
  have hx : 0 < q*x-s := by
    by_contra! hneg
    exact hs.not_ge (mul_nonpos_of_nonpos_of_nonneg hneg (by linarith))
  have hgap := pos_of_mul_pos_right hs hx.le
  rcases hp with hp | hp
  · left
    have he : q*(b*x-a) = b*(q*x-s) := by linarith only [hp]
    have hid : q^2 * gain r (b*x-a) (b*y) =
        b^2 * gain r (q*x-s) (q*y) + 2*r*b*(q-b)*(q*x-s) := by
      rw [scale, he]
      unfold gain
      ring
    apply pos_of_mul_pos_right _ (sq_nonneg q)
    rw [hid]
    positivity
  rcases le_total 1 (2*r*(q-b)) with h₁ | h₂
  · left
    have he : q*(b*x-a) = b*(q*x-s)+1 := by linarith only [hp]
    have hid : q^2 * gain r (b*x-a) (b*y) =
        b^2 * gain r (q*x-s) (q*y) +
        (2*r*(q-b)-1)*(1+b*(q*x-s)) + b*(2*r-(q*x-s)) := by
      rw [scale, he]
      unfold gain
      ring
    apply pos_of_mul_pos_right _ (sq_nonneg q)
    rw [hid]
    have hterm := sub_nonneg.mpr h₁
    positivity
  · right
    have he : q*((s-a)-(q-b)*x) = 1-(q-b)*(q*x-s) := by linarith only [hp]
    have hid : q^2 * gain r ((s-a)-(q-b)*x) ((q-b)*y) =
        (q-b)^2 * gain r (q*x-s) (q*y) +
        (2*r*q-1)*(1-(q-b)*(q*x-s)) +
        (q-b)*(q*x-s)*(1-2*r*(q-b)) := by
      rw [scale, he]
      unfold gain
      ring
    apply pos_of_mul_pos_right _ (sq_nonneg q)
    rw [hid]
    have ht' := sub_nonneg.mpr ht
    have hterm := sub_nonneg.mpr h₂
    have hterm' : 0 ≤ 1-(q-b)*(q*x-s) := by
      linarith only [h₂, mul_pos hd hgap]
    positivity

/-- A shorter shift with a nonzero denominator below the cutoff. -/
def Small (r x y : ℝ) : Prop :=
  ∃ m n : ℤ, n ≠ 0 ∧ 2*r*|(n : ℝ)| < 1 ∧
    (r+(m : ℝ)+(n : ℝ)*x)^2 + ((n : ℝ)*y)^2 < r^2

theorem Small.reflect {r x y : ℝ} (h : Small r (-x) y) : Small r x y := by
  obtain ⟨m,n,hn,hcut,hw⟩ := h
  refine ⟨m,-n,neg_ne_zero.mpr hn, ?_, ?_⟩
  · simpa only [Int.cast_neg, abs_neg] using hcut
  · simpa only [Int.cast_neg, neg_mul, mul_neg, neg_sq] using hw

/-- A shorter translate in a rightward disk implies a shorter translate
of denominator strictly less than 1/(2r). -/
theorem reduce_right {r x y : ℝ} (hr : 0 < r) (hr' : 2*r < 1)
    {q : ℕ} (hq : 0 < q) (s : ℤ) (h : 0 < gain r ((q : ℝ)*x-s) (q*y)) :
    Small r x y := by
  induction q using Nat.strong_induction_on generalizing x s with
  | h q ih =>
    by_cases htest : 2*r*(q : ℝ) < 1
    · refine ⟨s,-(q : ℤ),by omega, ?_, ?_⟩
      · rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (by positivity)]
        exact htest
      · unfold gain at h
        rw [Int.cast_neg, Int.cast_natCast]
        linarith only [h]
    have hq2 : 2 ≤ q := by
      by_contra! hlt
      rw [show q = 1 by omega, Nat.cast_one, mul_one] at htest
      exact htest hr'
    obtain ⟨b,hb,hbq,a,hp⟩ := parent hq2 s
    have hp' : (s : ℝ)*b = (a : ℝ)*q ∨ (s : ℝ)*b = (a : ℝ)*q+1 := by
      exact_mod_cast hp
    rcases smaller_gain hr (show (0 : ℝ) < b by exact_mod_cast hb)
        (show (b : ℝ) < q by exact_mod_cast hbq) (le_of_not_gt htest) hp' h with hl | hrw
    · exact ih b hbq hb a hl
    · apply Small.reflect
      refine ih (q-b) (by omega) (by omega) (a-s) ?_
      rw [Nat.cast_sub hbq.le, Int.cast_sub,
        show ((q : ℝ)-b)*(-x)-((a : ℝ)-s) = (s-a)-((q : ℝ)-b)*x by ring]
      exact hrw

/-- Test exactly the nonzero denominators up to ceil(1/(2r)) - 1.
The horizontal shift m can always be chosen by nearest-integer rounding. -/
theorem all_shifts_iff {r x y : ℝ} (hr : 0 < r) (hr' : 2*r < 1) :
    (∀ m n : ℤ, r^2 ≤ (r+(m : ℝ)+(n : ℝ)*x)^2 + ((n : ℝ)*y)^2) ↔
    (∀ m n : ℤ, n ≠ 0 → 2*r*|(n : ℝ)| < 1 →
      r^2 ≤ (r+(m : ℝ)+(n : ℝ)*x)^2 + ((n : ℝ)*y)^2) := by
  constructor
  · exact fun h m n _ _ => h m n
  intro h m n
  have hnone : ¬Small r x y := by
    rintro ⟨i,j,hj,hcut,hwin⟩
    exact hwin.not_ge (h i j hj hcut)
  rcases lt_trichotomy n 0 with hn | hn | hn
  · by_contra! hwin
    apply hnone
    refine reduce_right hr hr' (q := (-n).toNat) (by omega) m ?_
    rw [show (((-n).toNat : ℕ) : ℝ) = -(n : ℝ) by
      exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ -n by omega))]
    unfold gain
    linarith only [hwin]
  · subst n
    simp only [Int.cast_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero]
    rcases le_total 0 m with hpos | hneg
    · have hm : (0 : ℝ) ≤ m := by exact_mod_cast hpos
      exact pow_le_pow_left₀ hr.le (le_add_of_nonneg_right hm) 2
    by_cases hm : m = 0
    · simp [hm]
    have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have hle : r ≤ -(r+(m : ℝ)) := by linarith
    simpa only [neg_sq] using pow_le_pow_left₀ hr.le hle 2
  · by_contra! hwin
    apply hnone
    apply Small.reflect
    refine reduce_right hr hr' (q := n.toNat) (by omega) m ?_
    rw [show ((n.toNat : ℕ) : ℝ) = n by exact_mod_cast (Int.toNat_of_nonneg hn.le)]
    unfold gain
    linarith only [hwin]

end GrossCrossings.Directional.FareyDescent
