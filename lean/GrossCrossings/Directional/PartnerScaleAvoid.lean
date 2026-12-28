import GrossCrossings.Directional.PartnerScaleUnit

/-!
# Excluding at most two residues at each odd prime

The finite product after discarding the forbidden residues retains
at least half the square of the ordinary unit density. No asymptotic
estimate for the distribution of primes enters this bound.
-/

open Finset
namespace GrossCrossings.Directional.PartnerScale

/-- Exact local comparison and a nonnegative correction factor. -/
theorem avoid_factor {p r : ℝ} (hp : 3 ≤ p) (hr : r ≤ 2) :
    (1 - 1 / (p - 1) ^ 2) * ((p - 1) / p) ^ 2 ≤ 1 - r / p := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := by linarith
  calc
    _ = 1 - 2 / p := by field_simp; ring
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_right hr hp₀.le) _

/-- The worst k distinct integers ≥ 3 are 3 through k+2. -/
theorem avoid_correction (s : Finset ℕ) (hs : ∀ p ∈ s, 3 ≤ p) :
    ((s.card : ℝ) + 2) / (2 * (s.card + 1 : ℝ)) ≤
      ∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  induction s using Finset.induction_on_max with
  | empty => norm_num
  | insert a s hmax ih =>
    have hn : a ∉ s := fun h => (hmax a h).false
    have hu : ∀ p ∈ s, 3 ≤ p := fun p hp => hs p (mem_insert_of_mem hp)
    have ha := hs a (mem_insert_self ..)
    have hsub : s ⊆ Ico 3 a := fun p hp => mem_Ico.mpr ⟨hu p hp, hmax p hp⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Ico] at hcard
    have ha' : (s.card : ℝ) + 3 ≤ a := by exact_mod_cast (show s.card + 3 ≤ a by omega)
    have hz : 0 < (s.card : ℝ) + 2 := by positivity
    have hle : (s.card : ℝ) + 2 ≤ a - 1 := by linarith
    have hsq := pow_le_pow_left₀ hz.le hle 2
    have hc : (0 : ℝ) ≤ 1 - 1 / ((s.card : ℝ) + 2) ^ 2 := by
      rw [sub_nonneg, div_le_iff₀ (by positivity), one_mul]
      exact one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) s.card])
    rw [prod_insert hn, card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    calc
      _ = (1 - 1 / ((s.card : ℝ) + 2) ^ 2) *
          (((s.card : ℝ) + 2) / (2 * (s.card + 1 : ℝ))) := by field_simp; ring
      _ ≤ _ := mul_le_mul (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hsq) _)
        (ih hu) (by positivity) (hc.trans (sub_le_sub_left
          (one_div_le_one_div_of_le (by positivity) hsq) _))

theorem avoid_product (s : Finset ℕ) (r : ℕ → ℝ)
    (hs : ∀ p ∈ s, 3 ≤ p) (hr : ∀ p ∈ s, r p ≤ 2) :
    (1 / 2 : ℝ) * (∏ p ∈ s, ((p : ℝ) - 1) / p) ^ 2 ≤
      ∏ p ∈ s, (1 - r p / (p : ℝ)) := by
  have hhalf : (1 / 2 : ℝ) ≤ ((s.card : ℝ) + 2) / (2 * (s.card + 1 : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine (mul_le_mul_of_nonneg_right (hhalf.trans (avoid_correction s hs))
    (sq_nonneg _)).trans ?_
  rw [← prod_pow, ← prod_mul_distrib]
  refine prod_le_prod ?_ fun p hp =>
    avoid_factor (by exact_mod_cast hs p hp) (hr p hp)
  intro p hp
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hs p hp
  refine mul_nonneg ?_ (sq_nonneg _)
  have hu : 1 ≤ (p : ℝ) - 1 := by linarith
  have hp' : 0 < (p : ℝ) - 1 := by linarith
  rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos hp'), one_mul]
  exact one_le_pow₀ hu

theorem totient_product {D : ℕ} (hd : 0 < D) :
    (∏ p ∈ D.primeFactors, ((p : ℝ) - 1) / p) = (D.totient : ℝ) / D := by
  have hp : 0 < ∏ p ∈ D.primeFactors, (p : ℝ) :=
    prod_pos fun p h => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors h).pos
  rw [prod_div_distrib, div_eq_div_iff hp.ne' (by positivity)]
  have h : (D.totient : ℝ) * (∏ p ∈ D.primeFactors, (p : ℝ)) =
      (D : ℝ) * ∏ p ∈ D.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    have hn := congrArg (fun n : ℕ => (n : ℝ)) (Nat.totient_mul_prod_primeFactors D)
    simpa only [Nat.cast_mul, Nat.cast_prod] using hn
  rw [h, mul_comm (D : ℝ)]
  congr 1
  refine prod_congr rfl fun p h => ?_
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors h).one_le, Nat.cast_one]

/-- The input r p can be the actual number of roots of u² = ab mod p.
A zero right hand side modulo p costs only one forbidden class. -/
theorem avoid_odd {D : ℕ} (hd : 0 < D) (ho : ¬ 2 ∣ D)
    (r : ℕ → ℝ) (hr : ∀ p ∈ D.primeFactors, r p ≤ 2) :
    (1 / 2 : ℝ) * ((D.totient : ℝ) / D) ^ 2 ≤
      ∏ p ∈ D.primeFactors, (1 - r p / (p : ℝ)) := by
  rw [← totient_product hd]
  refine avoid_product _ _ ?_ hr
  intro p hp
  have hi := (Nat.prime_of_mem_primeFactors hp).two_le
  have hn : p ≠ 2 := fun he => ho (he ▸ Nat.dvd_of_mem_primeFactors hp)
  omega

end GrossCrossings.Directional.PartnerScale
