import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Rigidity of the entries below p

For a repeated diagonal a, the two integers (a+b)/2 and (a-b)/2
are positive, sum to a < p, and their product is a multiple of p.
The argument includes p = 2.
-/
namespace GrossCrossings.Directional.ReturnDiagonal

private theorem no_product {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hx : 0 < x ∧ x < (p:ℤ)) (hy : 0 < y ∧ y < (p:ℤ))
    (hd : (p:ℤ) ∣ x*y) : False := by
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h|h
  · exact hx.2.not_ge (Int.le_of_dvd hx.1 h)
  · exact hy.2.not_ge (Int.le_of_dvd hy.1 h)

theorem no_repeat {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : 0 < a ∧ a < (p:ℤ)) (hpos : 0 < a*a - b^2)
    (hd : 4*(p:ℤ) ∣ a*a - b^2) : False := by
  obtain ⟨m,hm⟩ := hd
  have heven : (2:ℤ) ∣ a + b := by
    apply (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow (n := 2)
    refine ⟨2*(p:ℤ)*m + b*(a+b), ?_⟩
    norm_num
    linarith only [hm]
  obtain ⟨k,hk⟩ := heven
  have he : a*a - b^2 = 4*(a-k)*k := by
    rw [show b = 2*k-a by omega]
    ring
  have hd' : (p:ℤ) ∣ (a-k)*k := by
    refine ⟨m, ?_⟩
    linarith only [he,hm]
  have h : 0 < (a-k)*k := by linarith only [he,hpos]
  have hkpos : 0 < k := by
    by_contra! hn
    exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (by omega) hn)
  have hxpos : 0 < a-k := pos_of_mul_pos_left h hkpos.le
  exact no_product hp (by omega) (by omega) hd'

/-- The symmetric-minor hypotheses are written entrywise so the
conclusion can be applied directly to a signed-permutation orbit. -/
theorem entries {p : ℕ} (hp : p.Prime) (G : Matrix (Fin 3) (Fin 3) ℤ)
    (hG : ∀ i, 0 < G i i ∧ G i i < (p:ℤ))
    (hm : ∀ i j, i ≠ j → 0 < G i i * G j j - G i j ^ 2 ∧
      4*(p:ℤ) ∣ G i i * G j j - G i j ^ 2) :
    Function.Injective (fun i => G i i) ∧ ∀ i j, i ≠ j → G i j ≠ 0 := by
  constructor
  · intro i j hij
    by_contra he
    obtain ⟨hpos,hd⟩ := hm i j he
    change G i i = G j j at hij
    rw [← hij] at hpos hd
    exact no_repeat hp (hG i) hpos hd
  · intro i j hij he
    have hd := (hm i j hij).2
    rw [he,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at hd
    exact no_product hp (hG i) (hG j) (dvd_trans (dvd_mul_left _ _) hd)

end GrossCrossings.Directional.ReturnDiagonal
