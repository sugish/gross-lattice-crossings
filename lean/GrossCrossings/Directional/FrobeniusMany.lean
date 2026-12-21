import GrossCrossings.Directional.FrobeniusClassification
import GrossCrossings.Directional.FrobeniusBandSupport

/-!
# Many multipliers have small gcd

The arithmetic half of the fixed-modulus comparison in dimension four
bounds the second weak moment of log gcd. Its proof does not depend on
the Frobenius moment calculation. This yields an explicit alternative
to the asymptotic divisor estimate in the strip count.
-/

open Finset
namespace GrossCrossings.Directional.FrobeniusMany

open FrobeniusBandWeak FrobeniusWitness FrobeniusTailLower FrobeniusClassification

theorem omega_bound {q : ℕ} (hq : 0 < q) :
    (q.primeFactors.card : ℝ) ≤ Real.log q / Real.log 2 := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw : 2 ^ q.primeFactors.card ≤ q := by
    calc
      _ = ∏ _p ∈ q.primeFactors, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ q.primeFactors, p :=
        prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  apply (le_div_iff₀ h₂).mpr
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hw)

noncomputable def K : ℝ :=
  (2 + factor 2) * (1 + 2 / Real.log 2)

theorem K_pos : 0 < K := by
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold K factor
  positivity

noncomputable def threshold : ℝ := 4 + 32 * K

theorem many {q L : ℕ} (hq : 1 < q) (h : threshold ≤ Real.log q)
    (hL : q ≤ L^4) : q ≤ 2 * ((range q).filter fun t => Nat.gcd t q ≤ L).card := by
  have hq' : 0 < q := by omega
  have hqR : 0 < (q : ℝ) := by positivity
  have hl : 4 ≤ Real.log q := by unfold threshold at h; linarith [K_pos]
  have hlog : 0 < Real.log q := by linarith
  have hg : gcdWeak 2 q ≤ K * Real.log q := by
    have hP := P_le_factorial_mul_card 2 q
    norm_num [Nat.factorial] at hP
    have hfac : 0 ≤ 2 + factor 2 := by unfold factor; positivity
    unfold K
    rw [mul_assoc]
    refine (le_add_of_nonneg_left zero_le_one).trans ((gcd_to_bands 2 hq').trans ?_)
    apply mul_le_mul_of_nonneg_left _ hfac
    rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc]
    linarith [omega_bound hq']
  let u := Real.log q / 4
  have hu : 1 ≤ u := by dsimp [u]; linarith
  have h₁ : u^2 * gcdTail q u ≤ K * Real.log q := (le_gcdWeak 2 hq' hu).trans hg
  have h₂ : K * Real.log q ≤ u^2 * (1/2) := by
    unfold threshold at h
    dsimp [u]
    nlinarith [mul_le_mul_of_nonneg_right h hlog.le]
  have ht := (mul_le_mul_iff_right₀ (pow_pos (show 0 < u by linarith) 2)).mp
    (h₁.trans h₂)
  let B := (range q).filter fun t => L < Nat.gcd t q
  have hs : B ⊆ (range q).filter fun t => u ≤ Real.log (Nat.gcd q t) := by
    intro t hmem
    obtain ⟨htq, hgt⟩ := mem_filter.mp hmem
    rw [Nat.gcd_comm] at hgt
    refine mem_filter.mpr ⟨htq, ?_⟩
    have hh : q ≤ (Nat.gcd q t)^4 := hL.trans (Nat.pow_le_pow_left hgt.le _)
    have hh' := Real.log_le_log hqR (show (q:ℝ) ≤ (Nat.gcd q t : ℝ)^4 by exact_mod_cast hh)
    rw [Real.log_pow] at hh'
    dsimp [u]
    norm_num at hh'
    linarith
  have hb : (B.card : ℝ) / q ≤ (1/2) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) hqR.le).trans ht
  have hb' : 2 * B.card ≤ q := by
    have := (div_le_iff₀ hqR).mp hb
    exact_mod_cast (show 2 * (B.card : ℝ) ≤ q by linarith)
  have he : ((range q).filter fun t => Nat.gcd t q ≤ L).card + B.card = q := by
    simpa only [not_le, card_range, B] using
      card_filter_add_card_filter_not (s := range q) (fun t => Nat.gcd t q ≤ L)
  omega

end GrossCrossings.Directional.FrobeniusMany
