import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting the Farey neighbours in Section 6.3 of positions-v21

Use an integer cell for N times the distance to a fixed rational j/D.
The cells have width 1/N before scaling. Both endpoints of the prescribed
window may be included.
-/

namespace GrossCrossings.Directional.Position

open Finset

private def slot (N j D a d : ℤ) := (N*(a*D-j*d))/(d*D)

private theorem slot_lt {N j D a d b e : ℤ}
    (hD : 0 < D) (hd : 0 < d) (he : 0 < e) (hde : d*e ≤ N)
    (hlt : b*d < a*e) : slot N j D b e < slot N j D a d := by
  let z := slot N j D b e
  have hz : z*(e*D) ≤ N*(b*D-j*e) := (Int.le_ediv_iff_mul_le (mul_pos he hD)).mp le_rfl
  have hn : 0 < N := lt_of_lt_of_le (mul_pos hd he) hde
  have hs : d*e ≤ N*(a*e-b*d) := by
    exact hde.trans (le_mul_of_one_le_right hn.le (by omega))
  have h : (z+1)*(d*D) ≤ N*(a*D-j*d) := by
    apply le_of_mul_le_mul_right _ he
    linarith only [mul_le_mul_of_nonneg_right hz hd.le,mul_le_mul_of_nonneg_right hs hD.le]
  exact (Int.le_ediv_iff_mul_le (mul_pos hd hD)).mpr h

private theorem eq_fraction {a d b e : ℤ}
    (hd : 0 < d) (he : 0 < e)
    (ha : IsCoprime d a) (hb : IsCoprime e b) (heq : a*e = b*d) :
    (a,d) = (b,e) := by
  have h₁ : d ∣ e := by
    apply ha.dvd_of_dvd_mul_right
    rw [mul_comm, heq]
    exact dvd_mul_left ..
  have h₂ : e ∣ d := by
    apply hb.dvd_of_dvd_mul_right
    rw [mul_comm, ← heq]
    exact dvd_mul_left ..
  have h : d = e := le_antisymm (Int.le_of_dvd he h₁) (Int.le_of_dvd hd h₂)
  subst e
  exact Prod.ext (mul_right_cancel₀ hd.ne' heq) rfl

/-- Choose N = 4 M² and X at least N times the desired radius. -/
theorem farey_count (S : Finset (ℤ × ℤ)) (j D M : ℤ) (X : ℕ) (hD : 0 < D)
    (hS : ∀ p ∈ S, 0 < p.2 ∧ p.2 ≤ 2*M ∧ IsCoprime p.2 p.1 ∧
      4*M^2*|p.1*D-j*p.2| ≤ (X:ℤ)*(p.2*D)) :
    S.card ≤ 2*X+1 := by
  let f (p : ℤ × ℤ) := slot (4*M^2) j D p.1 p.2
  have hf : ∀ p ∈ S, f p ∈ Icc (-(X:ℤ)) (X:ℤ) := by
    intro p hp
    obtain ⟨hd,_,_,h⟩ := hS p hp
    have h₀ : 0 ≤ 4*M^2 := by nlinarith [sq_nonneg M]
    have h₁ : |4*M^2*(p.1*D-j*p.2)| ≤ (X:ℤ)*(p.2*D) := by
      rw [abs_mul,abs_of_nonneg h₀]
      exact h
    obtain ⟨hlo,hhi⟩ := abs_le.mp h₁
    refine mem_Icc.mpr ⟨(Int.le_ediv_iff_mul_le (mul_pos hd hD)).mpr ?_,?_⟩
    · rw [neg_mul]
      exact hlo
    · have hs : f p * (p.2*D) ≤ 4*M^2*(p.1*D-j*p.2) :=
        (Int.le_ediv_iff_mul_le (mul_pos hd hD)).mp le_rfl
      exact le_of_mul_le_mul_right (hs.trans hhi) (mul_pos hd hD)
  have hi : Set.InjOn f (S : Set (ℤ × ℤ)) := by
    rintro ⟨a,d⟩ hp ⟨b,e⟩ hq heq
    obtain ⟨hd,hdu,ha,_⟩ := hS _ hp
    obtain ⟨he,heu,hb,_⟩ := hS _ hq
    change slot (4*M^2) j D a d = slot (4*M^2) j D b e at heq
    have hde : d*e ≤ 4*M^2 := by
      have h : d*e ≤ (2*M)*(2*M) := mul_le_mul hdu heu he.le (hd.le.trans hdu)
      linarith only [h]
    rcases lt_trichotomy (a*e) (b*d) with h | h | h
    · exact False.elim ((slot_lt hD he hd (by rw [mul_comm]; exact hde) h).ne heq)
    · exact eq_fraction hd he ha hb h
    · exact False.elim ((slot_lt hD hd he hde h).ne heq.symm)
  have hn := card_le_card_of_injOn f hf hi
  rw [Int.card_Icc] at hn
  omega

end GrossCrossings.Directional.Position
