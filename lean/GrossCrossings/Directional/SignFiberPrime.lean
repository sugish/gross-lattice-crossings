import GrossCrossings.Directional.SignFiberCrossing
import GrossCrossings.Directional.SignFiberGrid

/-!
# The first-prime and odd-prime input grids

Offset zero replaces the prime 2 by input order 4. Offset one starts
with 3. In both cases the reduced orders are exactly the primes in
the respective list. In the notation of the crossing module, T is the
unscaled product divided by the number of labels, and D includes the
geometric factor. The logarithmic score in the paper is log D.

We compare the two normalizations only on nonempty lists. The empty
product has a different label convention and plays no role in a crossing.
-/

namespace GrossCrossings.Directional.SignFiberPrime

open Finset SignFiberCrossing SignFiberGrid SignFiberFormula
noncomputable section

variable {a r m : ℕ}

/-- Reduced order, with zero-based prime indexing. -/
def q (a i : ℕ) : ℕ := Nat.nth Nat.Prime (i + a)

/-- Actual orders before taking the quotient by the common factor with 2. -/
def orders (a m : ℕ) (i : Fin m) : ℕ :=
  if q a i.val = 2 then 4 else q a i.val

abbrev U := orders 0
abbrev O := orders 1

theorem q_prime (a i : ℕ) : (q a i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

theorem q_strictMono (a : ℕ) : StrictMono (q a) := by
  intro i j hij
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.add_lt_add_right hij a)

theorem orders_ge_three (a : ℕ) (i : Fin m) : 3 ≤ orders a m i := by
  have := (q_prime a i.val).two_le
  unfold orders
  split <;> omega

theorem reduced (a : ℕ) (i : Fin m) :
    orders a m i / Nat.gcd (orders a m i) 2 = q a i.val := by
  unfold orders
  by_cases he : q a i.val = 2
  · rw [if_pos he, he]
    decide
  · have hc := (Nat.coprime_primes (q_prime a i.val) Nat.prime_two).mpr he
    rw [if_neg he, hc.gcd_eq_one, Nat.div_one]

theorem pairwise_orders (a m : ℕ) :
    Pairwise (fun i j => (orders a m i).Coprime (orders a m j)) := by
  intro i j hij
  have hq : q a i.val ≠ q a j.val :=
    fun h => hij (Fin.ext ((q_strictMono a).injective h))
  have hc := (Nat.coprime_primes (q_prime a i.val) (q_prime a j.val)).mpr hq
  have hpow (i : Fin m) : orders a m i = q a i.val ^ (if q a i.val = 2 then 2 else 1 : ℕ) := by
    by_cases hi : q a i.val = 2 <;> simp [orders, hi]
  rw [hpow i, hpow j]
  exact (hc.pow_left _).pow_right _

theorem probability_eq (a : ℕ) (i : Fin m) :
    probability (orders a m) i = 1 / ((q a i.val : ℝ) + 1) := by
  rw [probability, reduced, SignFiberMaximum.psi_prime (q_prime a i.val)]

theorem U_eq (i : Fin m) :
    U m i = if i.val = 0 then 4 else Nat.nth Nat.Prime i.val := by
  have e : q 0 i.val = 2 ↔ i.val = 0 := by
    rw [show (2 : ℕ) = q 0 0 from Nat.nth_prime_zero_eq_two.symm,
      (q_strictMono 0).injective.eq_iff]
  rw [U, orders]
  by_cases h : i.val = 0
  · rw [if_pos (e.mpr h), if_pos h]
  · rw [if_neg (mt e.mp h), if_neg h]
    rfl

theorem O_eq (i : Fin m) : O m i = Nat.nth Nat.Prime (i.val + 1) := by
  have lt : 2 < q 1 i.val := by
    rw [← Nat.nth_prime_zero_eq_two]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.succ_pos i.val)
  exact if_neg lt.ne'

theorem O_odd (i : Fin m) : Odd (O m i) := by
  have h := orders_ge_three 1 i
  have hp : (O m i).Prime := by rw [O_eq]; exact q_prime 1 _
  exact Nat.coprime_two_left.mp ((Nat.coprime_primes Nat.prime_two hp).mpr
    (ne_of_lt (lt_of_lt_of_le (by decide : 2 < 3) h)))

/-- The actual free-sign probability in the primitive grid. -/
theorem free_probability_eq (a : ℕ) (i : Fin m) :
    SignFiberIndependence.alpha (SignFiberIndependence.freeSigns (vertical (orders a m))) i =
      1 / ((q a i.val : ℝ) + 1) := by
  rw [free_probability _ (fun j => lt_of_lt_of_le (by decide : 0 < 3) (orders_ge_three a j)),
    probability_eq]

theorem score_eq_T (a r : ℕ) (hm : 0 < m) :
    score univ (probability (orders a m)) r = T (q a) ((2 : ℝ) ^ (r - 1)) m := by
  rw [score, card_univ, Fintype.card_fin, T_eq _ _ hm, P, Finset.prod_range]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [probability_eq]
  field_simp
  ring

theorem integrated_eq_D (a : ℕ) (hr : 3 < r) (hm : 0 < m) :
    integrated univ (probability (orders a m)) r 1 =
      D (q a) ((2 : ℝ) ^ (r - 1)) r m := by
  rw [exact_factor _ _ hr, score_eq_T _ _ hm, one_pow, mul_one, D, C]

/-- Evaluating the corrected mean of actual fiber sizes gives the scaled score.
The correction treats the case when every coordinate is a free sign. -/
theorem grid_eq_D (a : ℕ) (t : AddCircle (1 : ℝ)) (ht : (2 : ℕ) • t = 0)
    (τ : Fin m → Bool) (i : Fin m) (hr : 3 < r) :
    let w := (2 : ℝ) ^ (r - 1)
    let powerMean := SignFiberIndependence.uniform (fun u =>
      (SignFiberIndependence.fiberSize t (vertical (orders a m)) τ i u : ℝ) ^ (r - 1))
    let correction := (w ^ m - w ^ (m - 1)) * ∏ j, probability (orders a m) j
    geometry r * ((powerMean + correction) / 2 ^ (m - 1)) = D (q a) w r m := by
  have h := grid_integral (orders a m)
    (fun j => lt_of_lt_of_le (by decide : 0 < 3) (orders_ge_three a j))
    (pairwise_orders a m) t ht τ i hr 1
  simpa only [one_pow, mul_one, Fintype.card_fin, score_eq_T _ _ (Nat.zero_lt_of_lt i.isLt),
    D, C] using h

theorem prime_crossings (ha : a ≤ 1) (hr : 5 ≤ r) :
    (∃! m : ℕ, IsCrossing (T (q a) ((2 : ℝ) ^ (r - 1))) m) ∧
    (∃! m : ℕ, IsCrossing (D (q a) ((2 : ℝ) ^ (r - 1)) r) m) := by
  have hq : q a 0 ≤ 3 := by
    unfold q
    rw [zero_add, ← Nat.nth_prime_one_eq_three]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone ha
  exact both (q_strictMono a) hq hr

private theorem transfer {f g : ℕ → ℝ} (e : ∀ i, 0 < i → f i = g i)
    (h : IsCrossing f m) : IsCrossing g m := by
  have hm := h.two_le
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi him
    rw [← e i hi]
    exact h.before i hi him
  · rw [← e (m - 1) (by omega)]
    exact h.previous_lt_two
  · rw [← e m (by omega)]
    exact h.lower
  · rw [← e m (by omega)]
    exact h.upper
  · intro i hi
    rw [← e i (by omega)]
    exact h.after i hi

private theorem transfer_unique {f g : ℕ → ℝ} (e : ∀ i, 0 < i → f i = g i)
    (h : ∃! i, IsCrossing f i) : ∃! i, IsCrossing g i := by
  obtain ⟨i, hi, huniq⟩ := h
  exact ⟨i, transfer e hi, fun j hj => huniq j (transfer (fun u hu => (e u hu).symm) hj)⟩

/-- Both scores on the concrete input grids have a unique first downward
crossing. This concerns the finite scores before any approximation to moments. -/
theorem crossings (ha : a ≤ 1) (hr : 5 ≤ r) :
    (∃! m : ℕ, IsCrossing (fun n => score univ (probability (orders a n)) r) m) ∧
    (∃! m : ℕ, IsCrossing (fun n => integrated univ (probability (orders a n)) r 1) m) := by
  obtain ⟨hT, hD⟩ := prime_crossings ha hr
  exact ⟨transfer_unique (fun _ hm => (score_eq_T a r hm).symm) hT,
    transfer_unique (fun _ hm => (integrated_eq_D a (show 3 < r by omega) hm).symm) hD⟩

end
end GrossCrossings.Directional.SignFiberPrime
