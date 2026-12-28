import GrossCrossings.Directional.PartnerSieveRow
import GrossCrossings.Directional.PartnerDivisor

/-!
# A uniform lower bound for the actual sifted rows

The product of the first diagonal entry and the source determinant may
be as large as R^4. The length of the interval for u only has to exceed
a fixed positive multiple of R^(4/7).
-/

open Finset Filter
open scoped Topology

namespace GrossCrossings.Directional.PartnerSieve
open PartnerScale

noncomputable section

theorem error_divisors {n : ℕ} (hn : n ≠ 0) :
    (3:ℝ)^(primes n).card ≤ (n.divisors.card : ℝ)^2 := by
  have hc : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p+1) := by
    rw [← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    simp
  have h : 2^(primes n).card ≤ n.divisors.card := by
    calc
      _ ≤ 2^n.primeFactors.card :=
        Nat.pow_le_pow_right (by decide) (card_le_card (erase_subset _ _))
      _ = ∏ _ ∈ n.primeFactors, (2 : ℕ) := (prod_const ..).symm
      _ ≤ _ := by
        rw [hc]
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        have hf := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
          (Nat.dvd_of_mem_primeFactors hp)
        omega
  have hh : (2:ℝ)^(primes n).card ≤ (n.divisors.card : ℝ) := by exact_mod_cast h
  calc
    _ ≤ ((2:ℝ)^2)^(primes n).card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((2:ℝ)^(primes n).card)^2 := by rw [← pow_mul, mul_comm, pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hh 2

theorem error_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ R : ℝ in atTop, ∀ n : ℕ, n ≠ 0 → (n:ℝ) ≤ R^4 →
      Real.log R * (3:ℝ)^(primes n).card ≤ c * R^(4/7:ℝ) := by
  obtain ⟨C,hC,hτ⟩ := PartnerDivisor.divisor_subpower (by norm_num : (0:ℝ) < 1/28)
  have hlim := (Subpower.log_pow 1) (2/7) (by norm_num)
  simp only [pow_one] at hlim
  filter_upwards [eventually_ge_atTop (2:ℝ),
    hlim.eventually (gt_mem_nhds (show (0:ℝ) < c/C^2 by positivity))] with R hr hs
  have hr₀ : 0 < R := by linarith
  have hlog := Real.log_nonneg (show 1 ≤ R by linarith)
  have he : 0 < R^(2/7:ℝ) := by positivity
  have hsc : Real.log R * C^2 ≤ c * R^(2/7:ℝ) :=
    ((div_lt_div_iff₀ he (by positivity)).mp hs).le
  intro n hn hnr
  have hd : (n.divisors.card : ℝ) ≤ C * R^(1/7:ℝ) := by
    refine (hτ n).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    have h := Real.rpow_le_rpow (Nat.cast_nonneg n) hnr
      (by norm_num : (0:ℝ) ≤ 1/28)
    rwa [← Real.rpow_natCast_mul hr₀.le, show ((4:ℕ):ℝ) * (1/28) = 1/7 by norm_num] at h
  calc
    _ ≤ Real.log R * (C * R^(1/7:ℝ))^2 := mul_le_mul_of_nonneg_left
      ((error_divisors hn).trans (pow_le_pow_left₀ (by positivity) hd _)) hlog
    _ = Real.log R * C^2 * R^(2/7:ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hr₀.le, show (1/7:ℝ) * ((2:ℕ):ℝ) = 2/7 by
        norm_num, mul_assoc]
    _ ≤ (c * R^(2/7:ℝ)) * R^(2/7:ℝ) := mul_le_mul_of_nonneg_right hsc he.le
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hr₀, show (2/7:ℝ)+2/7 = 4/7 by norm_num]

theorem prime_count {R : ℝ} (hr : 2 ≤ R) {n : ℕ} (hn : n ≠ 0) (hnr : (n:ℝ) ≤ R^4) :
    (2*((primes n).card : ℝ)+1)*Real.log 2 ≤ 9 * Real.log R := by
  have h₂ := Real.log_le_log (by norm_num) hr
  have h₂p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hn' := Nat.pos_of_ne_zero hn
  have h := Real.log_le_log (by positivity) hnr
  rw [Real.log_pow] at h
  norm_num at h
  have hp : ((primes n).card : ℝ) ≤ n.primeFactors.card :=
    Nat.cast_le.mpr (card_le_card (erase_subset _ _))
  linarith only [h₂,h,PartnerScale.card_log hn',mul_le_mul_of_nonneg_right hp h₂p.le]

theorem uniform_row {c : ℝ} (hc : 0 < c) :
    ∀ᶠ R : ℝ in atTop, ∀ (a b : ℤ) (D : ℕ) (l r : ℝ),
      a ≠ 0 → D ≠ 0 → ¬ 2 ∣ D → ((a.natAbs*D:ℕ) : ℝ) ≤ R^4 →
      c * R^(4/7:ℝ) ≤ r-l →
      c * Real.log 2 / 36 * R^(4/7:ℝ) ≤ Real.log R * (#(row a b D l r) : ℝ) := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop (2:ℝ),
    error_small (show 0 < c * Real.log 2 / 36 by positivity)] with R hr hs
  intro a b D l r ha hd ho hnr hl
  have hlog := Real.log_nonneg (show 1 ≤ R by linarith)
  have hR : 0 < R := by linarith
  have hlr : l ≤ r := sub_nonneg.mp ((by positivity : 0 ≤ c * R^(4/7:ℝ)).trans hl)
  let n := a.natAbs*D
  have hn : n ≠ 0 := mul_ne_zero (Int.natAbs_ne_zero.mpr ha) hd
  have hk := prime_count hr hn hnr
  have hden : 0 < 2*((primes n).card : ℝ)+1 := by positivity
  have hb : c * Real.log 2 / 18 * R^(4/7:ℝ) ≤
      Real.log R * ((r-l)/2 / (2*((primes n).card : ℝ)+1)) := by
    rw [← mul_div_assoc, le_div_iff₀ hden]
    linarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ c * R^(4/7:ℝ) by positivity),
      mul_le_mul_of_nonneg_left hl hlog]
  have he := mul_le_mul_of_nonneg_left (row_lower b ha hd ho hlr) hlog
  dsimp [n] at hb
  linarith only [he,hb,hs _ hn hnr]

end
end GrossCrossings.Directional.PartnerSieve
