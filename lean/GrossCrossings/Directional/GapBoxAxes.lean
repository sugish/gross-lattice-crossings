import GrossCrossings.Directional.GapBox
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Removing both axes from the compression box

The origin is the only axial point. For odd modulus we may also
restrict the first coordinate to multiples of four.
-/

namespace GrossCrossings.Directional.GapBox
open Finset

def offAxes (B X D j : ℕ) : Finset Point :=
  (solutions B X D j).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0)

def fourth (B X D j : ℕ) : Finset Point :=
  (offAxes B X D j).filter (fun p => 4 ∣ p.1)

private theorem vanish {x : ℤ} {D : ℕ} (hx : |x| < D) (hd : (D:ℤ) ∣ x) :
    x = 0 := by
  by_contra hn
  have h : D ≤ x.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hd)
  rw [abs_lt] at hx
  omega

theorem axes {B X D j : ℕ} (hB : B < D) (hX : X < D) (hj : j.Coprime D)
    {p : Point} (hp : p ∈ solutions B X D j) (hz : p.1 = 0 ∨ p.2 = 0) :
    p = (0,0) := by
  obtain ⟨hb,hx,h⟩ := mem_solutions.mp hp
  rcases hz with h₁ | h₂
  · refine Prod.ext h₁ (vanish (D := D) (by omega) ?_)
    simpa [h₁] using Int.modEq_iff_dvd.mp h
  · refine Prod.ext (vanish (D := D) (by omega) ?_) h₂
    have hc : IsCoprime (D:ℤ) (j:ℤ) := Nat.isCoprime_iff_coprime.mpr hj.symm
    apply hc.dvd_of_dvd_mul_right
    simpa [h₂] using Int.modEq_iff_dvd.mp h.symm

theorem card_offAxes {B X D j : ℕ} (hB : B < D) (hX : X < D) (hj : j.Coprime D) :
    (offAxes B X D j).card + 1 = (solutions B X D j).card := by
  have hz : ((0,0) : Point) ∈ solutions B X D j := by
    simp [mem_solutions]
  have hf : offAxes B X D j = (solutions B X D j).erase (0,0) := by
    ext p
    rw [offAxes,mem_filter,mem_erase]
    constructor
    · rintro ⟨hp,hp₁,_⟩
      exact ⟨fun he => hp₁ (congrArg Prod.fst he),hp⟩
    · rintro ⟨hne,hp⟩
      exact ⟨hp,fun h => hne (axes hB hX hj hp (Or.inl h)),
        fun h => hne (axes hB hX hj hp (Or.inr h))⟩
  rw [hf,card_erase_add_one hz]

theorem offAxes_bound {B X D j : ℕ} (hB : B < D) (hX : X < D) (hj : j.Coprime D) :
    (B+1)*(X+1) ≤ ((offAxes B X D j).card + 1)*D := by
  rw [card_offAxes hB hX hj]
  exact card_solutions B X D j (by omega)

/-- Dilation sends every surviving point injectively into the required
multiple-of-four class. -/
theorem dilation (B X D j : ℕ) :
    (offAxes (B/4) X D (4*j)).card ≤ (fourth B X D j).card := by
  apply card_le_card_of_injOn (fun p => (4*p.1,p.2))
  · intro p hp
    obtain ⟨hp,hb,hx⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂,h₃⟩ := mem_solutions.mp hp
    have he : p.1*((4*j:ℕ):ℤ) = 4*p.1*(j:ℤ) := by push_cast; ring
    rw [he] at h₃
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_solutions.mpr ⟨?_,h₂,h₃⟩,
        by dsimp; omega,hx⟩,dvd_mul_right ..⟩
    dsimp
    rw [abs_le] at h₁ ⊢
    omega
  · intro p _ q _ he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext (by omega) he.2

theorem fourth_bound {B X D j : ℕ} (hB : B < D) (hX : X < D)
    (hj : j.Coprime D) (hD : Odd D) :
    (B/4+1)*(X+1) ≤ ((fourth B X D j).card + 1)*D := by
  have h₄ : (4:ℕ).Coprime D := by
    have h₂ := hD.coprime_two_left
    exact h₂.mul_left h₂
  apply le_trans (offAxes_bound (B := B/4) (by omega) hX (h₄.mul_left hj))
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (dilation B X D j) 1)

end GrossCrossings.Directional.GapBox
