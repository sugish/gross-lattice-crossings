import GrossCrossings.Directional.SourceMassLimit
import GrossCrossings.Directional.PartnerSieveMass
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial

/-!
# Sifting the source at logarithmic height

We apply the partner sieve to a single modulus, the product of odd
primes up to (log R)/4. The free determinants then have vanishing
reciprocal-prime sum, uniformly over the whole rectangle. No density
theorem for primes is needed.
-/

open Finset Filter
open scoped Topology

namespace GrossCrossings.Directional.SourceMass

open PartnerSieve PartnerScale CriticalDensity

noncomputable section

def smoothMod (R : ℝ) : ℕ :=
  ∏ p ∈ ((range (⌊Real.log R/4⌋₊ + 1)).filter Nat.Prime).erase 2, p

theorem smoothMod_pos (R : ℝ) : 0 < smoothMod R := by
  exact prod_pos fun p hp => (mem_filter.mp (mem_erase.mp hp).2).2.pos

theorem smoothMod_odd (R : ℝ) : ¬ 2 ∣ smoothMod R := by
  rw [smoothMod, Nat.prime_two.prime.dvd_finsetProd_iff]
  rintro ⟨p,hp,hd⟩
  have h := (mem_filter.mp (mem_erase.mp hp).2).2
  exact (mem_erase.mp hp).1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp hd).symm

theorem smoothMod_le {R : ℝ} (hR : 1 ≤ R) : (smoothMod R:ℝ) ≤ R := by
  let n := ⌊Real.log R/4⌋₊
  have hh : smoothMod R ≤ 4^n := by
    have hd : smoothMod R ∣ ∏ p ∈ (range (n+1)).filter Nat.Prime, p :=
      prod_dvd_prod_of_subset _ _ _ (erase_subset _ _)
    exact (Nat.le_of_dvd (prod_pos (fun p hp => (mem_filter.mp hp).2.pos)) hd).trans
      (primorial_le_four_pow _)
  have hn : (n:ℝ) ≤ Real.log R / 4 := Nat.floor_le (div_nonneg (Real.log_nonneg hR) (by norm_num))
  refine le_trans (show (smoothMod R:ℝ) ≤ (4:ℝ)^n by exact_mod_cast hh) ?_
  apply (Real.log_le_log_iff (by positivity) (by linarith)).mp
  rw [Real.log_pow]
  linarith only [hn, mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)) (Nat.cast_nonneg n),
    Real.log_nonneg hR]

theorem prime_large {R : ℝ} (hR : 1 ≤ R) {D p : ℕ} (ho : ¬2 ∣ D)
    (h : (smoothMod R).Coprime D) (hp : p ∈ D.primeFactors) :
    Real.log R / 4 < p := by
  apply (Nat.floor_lt (div_nonneg (Real.log_nonneg hR) (by norm_num : (0:ℝ) ≤ 4))).mp
  by_contra! he
  have ht := Nat.dvd_of_mem_primeFactors hp
  have h2 : p ≠ 2 := fun h' => ho (h' ▸ ht)
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hd : p ∣ smoothMod R :=
    dvd_prod_of_mem (fun x => x) (mem_erase.mpr ⟨h2,mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le he),hprime⟩⟩)
  exact hprime.not_dvd_one (show p ∣ 1 by rw [← h.gcd_eq_one]; exact Nat.dvd_gcd hd ht)

/-- Uniformity for all such determinants, including prime powers. -/
theorem reciprocal_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ D : ℕ, (D:ℝ) ≤ 2*R^2 → ¬2 ∣ D →
      (smoothMod R).Coprime D → reciprocal D ≤ ε := by
  let Y := Real.exp (12/ε)
  have hY : 0 < Y := Real.exp_pos _
  filter_upwards [eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (4*Y)] with R hr hlog
  intro D hd ho ht
  have h1 : 1 < R := by linarith
  have hl := Real.log_pos h1
  have hD : 0 < D := Nat.pos_of_ne_zero fun h => ho (h ▸ dvd_zero _)
  have hy : Y ^ D.primeFactors.card ≤ R^3 := by
    calc
      _ = ∏ _p ∈ D.primeFactors, Y := (prod_const ..).symm
      _ ≤ ∏ p ∈ D.primeFactors, (p:ℝ) := by
        apply prod_le_prod (fun _ _ => hY.le)
        intro p hp
        linarith only [hlog, prime_large h1.le ho ht hp]
      _ ≤ (D:ℝ) := by
        rw [← Nat.cast_prod]
        exact Nat.cast_le.mpr (Nat.le_of_dvd hD (Nat.prod_primeFactors_dvd D))
      _ ≤ R^3 := by linarith only [hd,mul_le_mul_of_nonneg_right hr (sq_nonneg R)]
  have hc := Real.log_le_log (by positivity) hy
  rw [Real.log_pow,Real.log_pow,show Real.log Y = 12/ε from Real.log_exp _] at hc
  rw [← mul_div_assoc,div_le_iff₀ hε] at hc
  norm_num at hc
  calc
    _ ≤ ∑ _p ∈ D.primeFactors, 4 / Real.log R := by
      apply sum_le_sum
      intro p hp
      apply (div_le_div_iff₀ (show (0:ℝ)<p by exact_mod_cast
        (Nat.prime_of_mem_primeFactors hp).pos) hl).mpr
      linarith only [prime_large h1.le ho ht hp]
    _ ≤ ε := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hl]
      linarith only [hc]

def sifted (Ω : Rect) (R : ℝ) := (Ω.blocks R).filter fun p => (smoothMod R).Coprime (detAbs p)

theorem sifted_lower (Ω : Rect) :
    ∀ᶠ R : ℝ in atTop, Ω.massConst * T R ≤ Real.log R * ((sifted Ω R).card:ℝ) := by
  filter_upwards [Ω.mass_all,eventually_ge_atTop (1:ℝ)] with R h hr
  have hm := h _ (smoothMod_pos R) ((smoothMod_le hr).trans (by nlinarith)) (smoothMod_odd R)
  rw [Ω.mass_card] at hm
  exact hm

end
end GrossCrossings.Directional.SourceMass
