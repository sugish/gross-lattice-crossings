import GrossCrossings.Directional.ThreePrimeValues
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp

/-!
# Local sieve factors for the fourth coefficient

Section 3 of `paper/directional/pairs/prime-values-v15.md`. We discharge
the root-count hypotheses of `ThreePrimeValues.period_moment` on the
nonzero residues at every prime ℓ ≥ 5, including 13. The estimates for
the sieve remainder, primes in progressions and the comparison of Euler
products are separate analytic inputs to the paper's global argument.
-/

noncomputable section

namespace GrossCrossings.Directional.ThreePolynomialRoots

open Finset Polynomial GrossCrossings.Directional.ThreePrimeValues

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- Reduction of the quartic. -/
def G (ℓ : ℕ) : (ZMod ℓ)[X] := C 13 * X ^ 4 + C 2 * X ^ 2 - C 3

/-- The reduced numerator F of the candidate prime value F/48. -/
def F (t j : ZMod ℓ) : (ZMod ℓ)[X] :=
  G ℓ ^ 2 + C 4 * (X + C t - C 4 * C j) * G ℓ - C 12 * (X + C t) ^ 2

@[simp] theorem eval_G (v : ZMod ℓ) : (G ℓ).eval v = quartic v := by
  simp [G, quartic]

@[simp] theorem eval_F (t j v : ZMod ℓ) : (F t j).eval v = octic t j v := by
  simp [F, octic]

/-- Only an upper bound is needed, even when the leading coefficient vanishes. -/
theorem degree_G (ℓ : ℕ) : (G ℓ).natDegree ≤ 4 := by
  unfold G
  compute_degree!

theorem degree_F (t j : ZMod ℓ) : (F t j).natDegree ≤ 8 := by
  unfold F G
  compute_degree!

private theorem constants (hℓ : 5 ≤ ℓ) :
    (3 : ZMod ℓ) ≠ 0 ∧ (12 : ZMod ℓ) ≠ 0 ∧ (16 : ZMod ℓ) ≠ 0 := by
  have small (n : ℕ) (h : 0 < n) (hn : n < ℓ) : (n : ZMod ℓ) ≠ 0 :=
    fun e => Nat.not_dvd_of_pos_of_lt h hn ((ZMod.natCast_eq_zero_iff n ℓ).mp e)
  have h2 : (2 : ZMod ℓ) ≠ 0 := by simpa using small 2 (by decide) (by omega)
  have h3 : (3 : ZMod ℓ) ≠ 0 := by simpa using small 3 (by decide) (by omega)
  refine ⟨h3, ?_, ?_⟩
  · rw [show (12 : ZMod ℓ) = 2 * 2 * 3 by ring]
    exact mul_ne_zero (mul_ne_zero h2 h2) h3
  · rw [show (16 : ZMod ℓ) = 2 ^ 4 by ring]
    exact pow_ne_zero 4 h2

theorem sign_separation (hℓ : 5 ≤ ℓ) {t : ZMod ℓ} (ht : t ^ 2 = 1)
    (j : ZMod ℓ) : octic t j 1 ≠ octic t j (-1) := by
  obtain ⟨h3, _, h16⟩ := constants hℓ
  apply sub_ne_zero.mp
  rw [local_difference, show (48 : ZMod ℓ) = 16 * 3 by ring]
  refine mul_ne_zero (mul_ne_zero h16 h3) (sub_ne_zero.mpr ?_)
  intro e
  rw [← e] at ht
  exact h3 (by calc
    (3 : ZMod ℓ) = 2 ^ 2 - 1 := by ring
    _ = 0 := by rw [ht, sub_self])

theorem quartic_roots (hℓ : 5 ≤ ℓ) (S : Finset (ZMod ℓ)) :
    (S.filter fun v => quartic v = 0).card ≤ 4 := by
  have hg : G ℓ ≠ 0 := by
    intro e
    apply (constants hℓ).2.1
    rw [← at_sign (show (1 : ZMod ℓ) ^ 2 = 1 by simp), ← eval_G, e, eval_zero]
  refine le_trans (card_le_degree_of_subset_roots ?_) (degree_G ℓ)
  intro v hv
  rw [mem_roots hg, IsRoot, eval_G]
  exact (mem_filter.mp hv).2

theorem octic_roots (hℓ : 5 ≤ ℓ) {t : ZMod ℓ} (ht : t ^ 2 = 1)
    (S : Finset (ZMod ℓ)) (j : ZMod ℓ) :
    (S.filter fun v => octic t j v = 0).card ≤ 8 := by
  have hf : F t j ≠ 0 := by
    intro e
    apply sign_separation hℓ ht j
    rw [← eval_F, ← eval_F, e, eval_zero, eval_zero]
  refine le_trans (card_le_degree_of_subset_roots ?_) (degree_F t j)
  intro v hv
  rw [mem_roots hf, IsRoot, eval_F]
  exact (mem_filter.mp hv).2

/-- The test uses all nonzero residues and excludes zero. -/
def unitsAt (ℓ : ℕ) [Fact ℓ.Prime] := (univ : Finset (ZMod ℓ)).erase 0

theorem unitsAt_nonempty : (unitsAt ℓ).Nonempty := ⟨1, by simp [unitsAt]⟩

theorem unitsAt_card (ℓ : ℕ) [Fact ℓ.Prime] :
    ((unitsAt ℓ).card : ℝ) = (ℓ : ℝ) - 1 := by
  rw [unitsAt, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
    Nat.cast_sub (Fact.out : ℓ.Prime).one_le, Nat.cast_one]

/-- A single uniform bound works for the small primes as well.
With a roots among n units, a ≤ 8 and a + 1 ≤ n give 9a ≤ 8n. -/
theorem local_bounds (hℓ : 5 ≤ ℓ) {t : ZMod ℓ} (ht : t ^ 2 = 1)
    (j : ZMod ℓ) :
    0 ≤ localFactor (unitsAt ℓ) t j ∧
    localFactor (unitsAt ℓ) t j ≤ 8 / ((ℓ : ℝ) - 1) ∧
    localFactor (unitsAt ℓ) t j ≤ 8 / 9 := by
  let S := unitsAt ℓ
  let Z := S.filter fun v => octic t j v = 0
  have hlt : Z.card < S.card := by
    apply card_lt_card
    refine ⟨filter_subset _ _, fun h => sign_separation hℓ ht j ?_⟩
    have hp : (1 : ZMod ℓ) ∈ Z := h (by simp [S, unitsAt])
    have hm : (-1 : ZMod ℓ) ∈ Z := h (by simp [S, unitsAt])
    exact (mem_filter.mp hp).2.trans (mem_filter.mp hm).2.symm
  have hle : Z.card ≤ 8 := octic_roots hℓ ht S j
  have hs : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr unitsAt_nonempty)
  change 0 ≤ (Z.card : ℝ) / S.card ∧
    (Z.card : ℝ) / S.card ≤ 8 / ((ℓ : ℝ) - 1) ∧
    (Z.card : ℝ) / S.card ≤ 8 / 9
  rw [← unitsAt_card]
  refine ⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast hle) hs.le, ?_⟩
  rw [div_le_div_iff₀ hs (by norm_num : (0 : ℝ) < 9)]
  exact_mod_cast (show Z.card * 9 ≤ 8 * S.card by omega)

/-- Complete-period failure probability in the coefficient sieve. -/
def g (t : ZMod ℓ) (k : ℕ) : ℝ :=
  1 - (∑ j : ZMod ℓ, (1 - localFactor (unitsAt ℓ) t j) ^ k) / ℓ

/-- The local survival factor is at least 9^(-k), uniformly in the prime. -/
theorem survival (hℓ : 5 ≤ ℓ) {t : ZMod ℓ} (ht : t ^ 2 = 1) (k : ℕ) :
    0 ≤ g t k ∧ (1 / 9 : ℝ) ^ k ≤ 1 - g t k := by
  have hp : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  let f (j : ZMod ℓ) := (1 - localFactor (unitsAt ℓ) t j) ^ k
  have bounds (j : ZMod ℓ) : (1 / 9 : ℝ) ^ k ≤ f j ∧ f j ≤ 1 := by
    obtain ⟨hl, _, hu⟩ := local_bounds hℓ ht j
    have hc : 1 / 9 ≤ 1 - localFactor (unitsAt ℓ) t j := by linarith
    exact ⟨pow_le_pow_left₀ (by norm_num) hc k,
      pow_le_one₀ (by linarith) (sub_le_self _ hl)⟩
  unfold g
  rw [sub_sub_cancel, sub_nonneg, div_le_iff₀ hp, le_div_iff₀ hp]
  constructor
  · calc
      _ ≤ ∑ _j : ZMod ℓ, (1 : ℝ) := sum_le_sum fun j _ => (bounds j).2
      _ = _ := by simp [ZMod.card]
  · calc
      _ = ∑ _j : ZMod ℓ, (1 / 9 : ℝ) ^ k := by simp [ZMod.card, mul_comm]
      _ ≤ _ := sum_le_sum fun j _ => (bounds j).1

/-- Explicit expansion for g, without a nondegeneracy or root-count input. -/
theorem prime_period_moment (hℓ : 5 ≤ ℓ) {t : ZMod ℓ} (ht : t ^ 2 = 1) (k : ℕ) :
    0 ≤ (k : ℝ) / ℓ - g t k ∧
    (k : ℝ) / ℓ - g t k ≤ (4 * k + 8 * (k : ℝ) ^ 2) / (ℓ * ((ℓ : ℝ) - 1)) := by
  have hp : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have hm : (0 : ℝ) < (ℓ : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < ℓ by omega))
  obtain ⟨_, h12, h16⟩ := constants hℓ
  have hh := period_moment (unitsAt ℓ) unitsAt_nonempty ht h12 h16
    (quartic_roots hℓ _) (octic_roots hℓ ht _) k
  dsimp only at hh
  rw [unitsAt_card, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    mul_one] at hh
  have he : ((k : ℝ) / ℓ - g t k) * (ℓ * ((ℓ : ℝ) - 1)) =
      ((ℓ : ℝ) - 1) * (k - (ℓ - ∑ j : ZMod ℓ, (1 - localFactor (unitsAt ℓ) t j) ^ k)) := by
    unfold g
    field_simp
  have hd := mul_pos hp hm
  rw [le_div_iff₀ hd, he]
  refine ⟨le_of_mul_le_mul_right ?_ hd, hh.2⟩
  rw [zero_mul, he]
  exact hh.1

end GrossCrossings.Directional.ThreePolynomialRoots
