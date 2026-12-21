import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The largest finite free-sign product

This checks the product comparison in §3 of `poisson-fiber-inputs.md`.
The exact-order input count is separate. The arithmetic comparison uses
the reduced orders after sorting by their least prime divisors.
Prime indices in this file start at zero.
-/

namespace GrossCrossings.Directional.SignFiberMaximum

open Finset

noncomputable section

/-- The local contribution with denominator D. -/
def factor (w D : ℝ) : ℝ := 1 + (w - 1) / D

/-- The local contribution at a prime. -/
def atPrime (w : ℝ) (p : ℕ) : ℝ := ((p : ℝ) + w) / (p + 1)

theorem factor_prime (w : ℝ) (p : ℕ) :
    factor w ((p : ℝ) + 1) = atPrime w p := by
  unfold factor atPrime
  field_simp
  ring

/-- The comparison includes the equality criterion. The inequalities on
the primes also work with zero lower endpoint, so no primality is needed
in this abstract step. -/
theorem product_max {ι : Type*} {w : ℝ} (hw : 1 < w) (s : Finset ι)
    (D : ι → ℝ) (q p : ι → ℕ)
    (hq : ∀ i ∈ s, p i ≤ q i) (hD : ∀ i ∈ s, (q i : ℝ) + 1 ≤ D i) :
    (∏ i ∈ s, factor w (D i)) ≤ ∏ i ∈ s, atPrime w (p i) ∧
    ((∏ i ∈ s, factor w (D i)) = ∏ i ∈ s, atPrime w (p i) ↔
      ∀ i ∈ s, q i = p i ∧ D i = (q i : ℝ) + 1) := by
  have hbound (i : ι) (hi : i ∈ s) : (p i : ℝ) + 1 ≤ D i :=
    (add_le_add_left (Nat.cast_le.mpr (hq i hi)) 1).trans (hD i hi)
  have hpos (i : ι) (hi : i ∈ s) : 0 < factor w (D i) := by
    have : 0 < D i := lt_of_lt_of_le (by positivity) (hbound i hi)
    unfold factor
    have := sub_pos.mpr hw
    positivity
  have hle (i : ι) (hi : i ∈ s) : factor w (D i) ≤ atPrime w (p i) := by
    rw [← factor_prime]
    exact add_le_add_right (div_le_div_of_nonneg_left (sub_pos.mpr hw).le
      (by positivity) (hbound i hi)) 1
  refine ⟨prod_le_prod (fun i hi ↦ (hpos i hi).le) hle, ?_, ?_⟩
  · intro heq i hi
    have h : D i ≤ (p i : ℝ) + 1 := by
      by_contra! hlt
      apply (prod_lt_prod hpos hle ⟨i, hi, ?_⟩).ne heq
      rw [← factor_prime]
      exact add_lt_add_right (div_lt_div_of_pos_left (sub_pos.mpr hw)
        (by positivity) hlt) 1
    have hqp : q i = p i := le_antisymm (Nat.cast_le (α := ℝ) |>.mp
      (le_of_add_le_add_right ((hD i hi).trans h))) (hq i hi)
    exact ⟨hqp, by rw [hqp]; exact le_antisymm h (hbound i hi)⟩
  · intro heq
    apply prod_congr rfl
    intro i hi
    rw [(heq i hi).2, (heq i hi).1, factor_prime]

/-- Dedekind's psi, evaluated in the reals. -/
def psi (n : ℕ) : ℝ := n * ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ))

theorem psi_prime {p : ℕ} (hp : p.Prime) : psi p = (p : ℝ) + 1 := by
  rw [psi, hp.primeFactors, prod_singleton]
  have : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  field_simp

theorem psi_lower {n q : ℕ} (h : q ∈ n.primeFactors) : (n : ℝ) + 1 ≤ psi n := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors h).pos
  have hn : (q : ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_of_mem_primeFactors h)
  have hprod : 1 + 1 / (q : ℝ) ≤ ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ)) := by
    rw [← prod_singleton (f := fun p : ℕ ↦ 1 + 1 / (p : ℝ)) q]
    apply prod_le_prod_of_subset_of_one_le (singleton_subset_iff.mpr h)
    · intro i _
      positivity
    · intro i _ _
      exact le_add_of_nonneg_right (by positivity)
  calc
    (n : ℝ) + 1 ≤ n + n / (q : ℝ) :=
      add_le_add_right ((one_le_div hq).mpr hn) _
    _ = n * (1 + 1 / (q : ℝ)) := by ring
    _ ≤ psi n := mul_le_mul_of_nonneg_left hprod (by positivity)

/-- An increasing sequence of prime divisors is bounded below term by
term by the prime sequence. Offset one permits the odd version. -/
theorem prime_lower {m a : ℕ} {q : ℕ → ℕ}
    (hp : ∀ i < m, (q i).Prime)
    (h0 : 0 < m → Nat.nth Nat.Prime a ≤ q 0)
    (hs : ∀ i, i + 1 < m → q i < q (i + 1)) :
    ∀ i < m, Nat.nth Nat.Prime (i + a) ≤ q i := by
  intro i
  induction i with
  | zero => simpa using h0
  | succ i ih =>
    intro hi
    rw [Nat.succ_add]
    by_contra! h
    have hle := Nat.le_nth_of_lt_nth_succ h (hp _ hi)
    exact (hs i hi).not_ge (hle.trans (ih (by omega)))

def primeProduct (w : ℝ) (a m : ℕ) : ℝ :=
  ∏ i ∈ range m, atPrime w (Nat.nth Nat.Prime (i + a))

/-- Apply the abstract comparison to the actual reduced orders n, with
their least prime factors already sorted strictly increasingly. -/
theorem sorted_maximum {w : ℝ} (hw : 1 < w) (m a : ℕ) (n : ℕ → ℕ)
    (hn : ∀ i < m, 2 ≤ n i)
    (h0 : 0 < m → Nat.nth Nat.Prime a ≤ (n 0).minFac)
    (hs : ∀ i, i + 1 < m → (n i).minFac < (n (i+1)).minFac) :
    (∏ i ∈ range m, factor w (psi (n i))) ≤ primeProduct w a m ∧
    ((∏ i ∈ range m, factor w (psi (n i))) = primeProduct w a m ↔
      ∀ i < m, n i = Nat.nth Nat.Prime (i + a)) := by
  let q (i : ℕ) := (n i).minFac
  have hq (i : ℕ) (hi : i < m) : (q i).Prime :=
    Nat.minFac_prime (by have := hn i hi; omega)
  have hmem (i : ℕ) (hi : i < m) : q i ∈ (n i).primeFactors :=
    (hq i hi).mem_primeFactors (Nat.minFac_dvd _) (by have := hn i hi; omega)
  have hlow := prime_lower hq h0 hs
  have h := product_max hw (range m) (fun i ↦ psi (n i)) q
    (fun i ↦ Nat.nth Nat.Prime (i + a))
    (fun i hi ↦ hlow i (mem_range.mp hi))
    (fun i hi ↦ (add_le_add_left (Nat.cast_le.mpr
      (Nat.le_of_mem_primeFactors (hmem i (mem_range.mp hi)))) 1).trans
        (psi_lower (hmem i (mem_range.mp hi))))
  refine ⟨h.1, ?_, ?_⟩
  · intro heq i hi
    obtain ⟨he, hd⟩ := h.2.mp heq i (mem_range.mpr hi)
    have hle := psi_lower (hmem i hi)
    rw [hd] at hle
    exact (le_antisymm (Nat.cast_le.mp (le_of_add_le_add_right hle))
      (Nat.le_of_mem_primeFactors (hmem i hi))).trans he
  · intro heq
    apply prod_congr rfl
    intro i hi
    have hp : Nat.Prime (Nat.nth Nat.Prime (i+a)) :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    rw [heq i (mem_range.mp hi), psi_prime hp, factor_prime]

/-- The two families in the finite comparison, using zero-based prime
indices. For odd orders we omit the first prime. -/
theorem maximum {w : ℝ} (hw : 1 < w) (m a : ℕ) (n : ℕ → ℕ)
    (hn : ∀ i < m, 2 ≤ n i)
    (ha : a = 0 ∨ (a = 1 ∧ ∀ i < m, ¬ 2 ∣ n i))
    (hs : ∀ i, i + 1 < m → (n i).minFac < (n (i+1)).minFac) :
    (∏ i ∈ range m, factor w (psi (n i))) ≤ primeProduct w a m ∧
    ((∏ i ∈ range m, factor w (psi (n i))) = primeProduct w a m ↔
      ∀ i < m, n i = Nat.nth Nat.Prime (i + a)) := by
  refine sorted_maximum hw m a n hn ?_ hs
  intro hm
  have hp : 2 ≤ (n 0).minFac :=
    (Nat.minFac_prime (by have := hn 0 hm; omega)).two_le
  rcases ha with rfl | ⟨rfl, ho⟩
  · simpa using hp
  · have hne : (n 0).minFac ≠ 2 := by
      intro he
      exact ho 0 hm (he ▸ Nat.minFac_dvd (n 0))
    rw [Nat.nth_prime_one_eq_three]
    omega

/-- Moving the prime list one place changes just the two endpoints.
The ratio also holds for m = 0. -/
theorem odd_product_ratio {w : ℝ} (hw : 1 < w) (m : ℕ) :
    primeProduct w 1 m / primeProduct w 0 m =
      3 / (w + 2) * (((Nat.nth Nat.Prime m : ℕ) : ℝ) + w) /
        ((Nat.nth Nat.Prime m : ℝ) + 1) := by
  let f (i : ℕ) := atPrime w (Nat.nth Nat.Prime i)
  have hw0 : 0 < w := by linarith
  have hf (i : ℕ) : 0 < f i := by unfold f atPrime; positivity
  have heq : primeProduct w 1 m * f 0 = primeProduct w 0 m * f m := by
    simpa only [primeProduct, Nat.add_zero, f] using
      (prod_range_succ' f m).symm.trans (prod_range_succ f m)
  have hden : 0 < primeProduct w 0 m := by
    unfold primeProduct
    exact prod_pos fun i _ ↦ hf i
  have hratio : primeProduct w 1 m / primeProduct w 0 m = f m / f 0 :=
    (div_eq_div_iff hden.ne' (hf 0).ne').mpr (heq.trans (mul_comm _ _))
  rw [hratio]
  unfold f atPrime
  rw [Nat.nth_prime_zero_eq_two, Nat.cast_ofNat]
  field_simp
  ring

end

end GrossCrossings.Directional.SignFiberMaximum
