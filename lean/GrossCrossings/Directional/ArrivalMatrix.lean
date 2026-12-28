import GrossCrossings.Directional.ArrivalLocal
import GrossCrossings.Directional.ArrivalSieve
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Six shifted coordinates of an integral symmetric matrix

Entry zero is the first diagonal element, entries one and two are the
other diagonal elements minus the first, and the last three are the
upper-triangular entries in lexicographic order. An arbitrary integral
offset permits differences of either sign in the box.
-/

namespace GrossCrossings.Directional.Arrival
open Finset
noncomputable section

def bad (p : ℕ) : ℝ := (p:ℝ)^5 + (p:ℝ)^3 - (p:ℝ)^2
def odds (p : ℕ) : ℝ := bad p / ((p:ℝ)^6 - bad p)

private theorem bad_bounds (p : ℕ) (hp : OddPrime p) :
    (p:ℝ)^5 ≤ bad p ∧ 2 * bad p ≤ (p:ℝ)^6 := by
  have hh := hp.1.two_le
  have hn := hp.2
  have h : (3:ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have h' : (0:ℝ) ≤ p := Nat.cast_nonneg _
  unfold bad
  constructor
  · nlinarith only [mul_nonneg (sq_nonneg (p:ℝ)) (show 0 ≤ (p:ℝ)-1 by linarith)]
  · have hb : (2:ℝ) ≤ (p:ℝ)^2 := by nlinarith
    linarith only [mul_nonneg (sub_nonneg.mpr h) (pow_nonneg h' 5),
      mul_nonneg (sub_nonneg.mpr hb) (pow_nonneg h' 3),sq_nonneg (p:ℝ)]

theorem good_pos (p : ℕ) (hp : OddPrime p) : 0 < (p:ℝ)^6 - bad p := by
  have h : 0 < (p:ℝ) := by exact_mod_cast hp.1.pos
  linarith only [(bad_bounds p hp).2, pow_pos h 6]

theorem odds_bounds (p : ℕ) (hp : OddPrime p) :
    1 / (p:ℝ) ≤ odds p ∧ odds p ≤ 1 := by
  obtain ⟨h,k⟩ := bad_bounds p hp
  have h' : 0 < (p:ℝ) := by exact_mod_cast hp.1.pos
  unfold odds
  constructor
  · rw [div_le_div_iff₀ h' (good_pos p hp)]
    linarith only [mul_le_mul_of_nonneg_right h h'.le, h, pow_pos h' 5]
  · rw [div_le_one (good_pos p hp)]
    linarith only [k]

def score (a : Fin 6 → ℤ) (p : ℕ) (x : Loc p) : ℝ :=
  if detDiff (x + fun i => (a i : ZMod p)) = 0 then -1 else odds p

theorem score_mean (a : Fin 6 → ℤ) (p : ℕ) [NeZero p] (hp : OddPrime p) :
    (∑ x, score a p x) = 0 := by
  let : Fact p.Prime := ⟨hp.1⟩
  let f : Loc p → ℝ := fun x => if detDiff x = 0 then 1 else 0
  let b : Loc p := fun i => (a i : ZMod p)
  have ht : (∑ x : Loc p, f (x+b)) = bad p := by
    change ∑ x, f (Equiv.addRight b x) = _
    rw [Equiv.sum_comp (Equiv.addRight b) f]
    simpa only [ZMod.card,bad] using singular_total (ZMod p)
  have he (x : Loc p) : score a p x = odds p - (1 + odds p) * f (x+b) := by
    unfold score f b
    split <;> ring
  simp_rw [he]
  rw [sum_sub_distrib, ← mul_sum, ht, sum_const, card_univ, nsmul_eq_mul]
  have hc : Fintype.card (Loc p) = p^6 := by
    simp [Loc,ZMod.card]
  rw [hc, Nat.cast_pow, odds]
  have hd := (good_pos p hp).ne'
  field_simp
  ring

theorem score_second (a : Fin 6 → ℤ) (p : ℕ) [NeZero p] (hp : OddPrime p) :
    (∑ x, score a p x * score a p x) = (Fintype.card (Loc p) : ℝ) * odds p := by
  have he (x : Loc p) : score a p x * score a p x =
      odds p + (odds p - 1) * score a p x := by
    unfold score
    split <;> ring
  simp_rw [he]
  rw [sum_add_distrib, ← mul_sum, score_mean a p hp, sum_const, card_univ, nsmul_eq_mul,
    mul_zero, add_zero]

def matrixRule (a : Fin 6 → ℤ) : Rule where
  w := score a
  r := odds
  bound p hp x := by
    obtain ⟨ho,ho'⟩ := odds_bounds p hp
    have hn : 0 ≤ odds p := le_trans (by positivity) ho
    unfold score
    split
    · simp
    · rwa [abs_of_nonneg hn]
  rbound p hp := ⟨le_trans (by positivity) (odds_bounds p hp).1, (odds_bounds p hp).2⟩
  first := score_mean a
  second := score_second a

def value (a : Fin 6 → ℤ) (x : Fin 6 → ℕ) : ℤ :=
  detDiff (fun i => (x i : ℤ) + a i)

theorem survive_prime {Q P : ℕ} (hP : P.Prime) (hQ : Q < P)
    {a : Fin 6 → ℤ} {x : Fin 6 → ℕ} (he : value a x = 2 * (P:ℤ))
    (p : ℕ) (hp : OddPrime p) (hpQ : p ≤ Q) :
    (matrixRule a).w p (fun i => (x i : ZMod p)) = (matrixRule a).r p := by
  have hn : ¬p ∣ 2 * P := by
    intro h
    rcases hp.1.dvd_mul.mp h with h|h
    · exact hp.2 ((Nat.prime_two.dvd_iff_eq hp.1.ne_one).mp h).symm
    · have heq := (hP.dvd_iff_eq hp.1.ne_one).mp h
      omega
  have hv : ((value a x : ℤ) : ZMod p) ≠ 0 := by
    rw [he, show 2 * (P:ℤ) = ((2*P : ℕ) : ℤ) by simp, Int.cast_natCast]
    exact mt (ZMod.natCast_eq_zero_iff (2*P) p).mp hn
  change score a p _ = odds p
  apply if_neg
  unfold value detDiff symDet at hv
  push_cast at hv
  exact hv

theorem matrix_sieve_sq {Q L : ℕ} {B : Fin 6 → ℕ} (hL : 0 < L)
    (hB : ∀ i, L ≤ B i) (hQ : Q^2 ≤ L)
    {A : Finset (Fin 6 → ℕ)} (ha : A ⊆ box B) (a : Fin 6 → ℤ)
    (hx : ∀ x ∈ A, ∃ P : ℕ, P.Prime ∧ Q < P ∧ value a x = 2*(P:ℤ)) :
    (A.card : ℝ) * (matrixRule a).totalMass Q ^ 2 ≤
      (box B).card * ((matrixRule a).totalMass Q + 126 * (Q : ℝ)^4 / L) := by
  apply (matrixRule a).sieve_sq hL hB hQ ha
  intro x h
  obtain ⟨_, hp, hq, he⟩ := hx x h
  exact survive_prime hp hq he

end
end GrossCrossings.Directional.Arrival
