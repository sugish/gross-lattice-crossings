import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pairing a truncated Möbius sum at the least prime factor

No squarefreeness assumption on n is needed. Pairing works at any
prime factor. Minimality enters only in the classification of the
terms beyond the upper end of the central interval.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace GrossCrossings.Directional.StripLeast
noncomputable section

private theorem paired {n p : ℕ} (hp : p.Prime) (hd : p ∣ n) (T : ℝ) :
    (∑ d ∈ n.divisors, if ¬ p ∣ d ∧ (d : ℝ) ≤ T then μ d else 0) =
    (∑ u ∈ n.divisors, if p ∣ u ∧ ¬ p ∣ u / p ∧ ((u / p : ℕ) : ℝ) ≤ T then -μ u else 0) := by
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun d _ => p * d) (fun u _ => u / p) ?_ ?_ ?_ ?_ ?_
  · intro d h
    obtain ⟨h₁, h₂, h₃⟩ := mem_filter.mp h
    obtain ⟨hdn, hn⟩ := Nat.mem_divisors.mp h₁
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hn⟩, dvd_mul_right _ _, ?_⟩
    · exact (hp.coprime_iff_not_dvd.mpr h₂).mul_dvd_of_dvd_of_dvd hd hdn
    · rw [Nat.mul_div_cancel_left _ hp.pos]
      exact ⟨h₂, h₃⟩
  · intro u h
    obtain ⟨h₁, _, h₂⟩ := mem_filter.mp h
    obtain ⟨hun, hn⟩ := Nat.mem_divisors.mp h₁
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (Nat.div_dvd_of_dvd
      (mem_filter.mp h).2.1) hun, hn⟩, h₂⟩
  · exact fun _ _ => Nat.mul_div_cancel_left _ hp.pos
  · exact fun _ h => Nat.mul_div_cancel' (mem_filter.mp h).2.1
  · intro d h
    rw [isMultiplicative_moebius.map_mul_of_coprime
      (hp.coprime_iff_not_dvd.mpr (mem_filter.mp h).2.1), moebius_apply_prime hp]
    ring

private theorem vanishes {p u : ℕ} (hp : p.Prime) (h₁ : p ∣ u) (h₂ : p ∣ u / p) :
    μ u = 0 := by
  apply moebius_eq_zero_of_not_squarefree
  intro hs
  have h : p * p ∣ u := by
    obtain ⟨k, hk⟩ := h₂
    exact ⟨k, by rw [mul_assoc, ← hk, Nat.mul_div_cancel' h₁]⟩
  exact hp.not_isUnit (hs p h)

theorem truncated_sum {n p : ℕ} (hp : p.Prime) (hd : p ∣ n) (T : ℝ) :
    (∑ u ∈ n.divisors with ((u : ℕ) : ℝ) ≤ T, μ u) =
      -∑ u ∈ n.divisors with p ∣ u ∧ ((u / p : ℕ) : ℝ) ≤ T ∧ T < (u : ℝ), μ u := by
  rw [sum_filter, sum_filter]
  have h := paired hp hd T
  rw [← sub_eq_zero]
  refine Eq.trans ?_ (sub_eq_zero.mpr h)
  simp only [← sum_neg_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  have h₀ : ((u / p : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast Nat.div_le_self u p
  by_cases hu : p ∣ u
  · by_cases h₂ : p ∣ u / p
    · simp [vanishes hp hu h₂]
    by_cases ht : (u : ℝ) ≤ T
    · simp only [h₀.trans ht]
      simp [hu, h₂, ht, not_lt.mpr ht]
    · by_cases hh : ((u / p : ℕ) : ℝ) ≤ T <;> simp only [hh] <;>
        simp [hu, h₂, ht, lt_of_not_ge ht]
  · simp [hu]

private theorem prime_of_small_divisor {n d : ℕ} (h : d ∣ n) (hd : 1 < d)
    (hs : (d : ℝ) < (n.minFac : ℝ) ^ 2) : d.Prime := by
  by_contra hc
  have hf : n.minFac ≤ d.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime hd.ne').two_le (dvd_trans (Nat.minFac_dvd d) h)
  have hw : n.minFac ^ 2 ≤ d :=
    (Nat.pow_le_pow_left hf 2).trans (Nat.minFac_sq_le_self (by omega) hc)
  exact hs.not_ge (by exact_mod_cast hw)

private theorem upper_aux {n p d v : ℕ} (hn : 1 < n) (hc : ¬ n.Prime)
    (hp : p = n.minFac) (he : n = p * d * v)
    {T U V : ℝ} (hT : 0 < T) (hV : 0 < V) (htu : T < U)
    (he₁ : T * U = n) (he₂ : V * T = U) (hvt : T < V ^ 2)
    (hd : (d : ℝ) ≤ T) (hu : U < (p : ℝ) * d) :
    p.Prime ∧ d.Prime ∧ v.Prime ∧
      V < (p : ℝ) ∧ (p : ℝ) ≤ d ∧ (d : ℝ) ≤ T ∧ (p : ℝ) ≤ v ∧ (v : ℝ) < T := by
  have hp' : p.Prime := by rw [hp]; exact Nat.minFac_prime hn.ne'
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp'.pos
  have hp₂ : (p : ℝ) ^ 2 ≤ n := by rw [hp]; exact_mod_cast Nat.minFac_sq_le_self (by omega) hc
  have hu₀ : 0 < U := hT.trans htu
  have he' : (n : ℝ) = (p : ℝ) * d * v := by exact_mod_cast he
  have hpu : (p : ℝ) < U := by
    by_contra! h
    have h' := mul_lt_mul_of_pos_right htu hu₀
    nlinarith [pow_le_pow_left₀ hu₀.le h 2]
  have hd₁ : 1 < d := by
    by_contra! h
    have h' : (d : ℝ) ≤ 1 := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left h' hp₀.le]
  have hdn : d ∣ n := ⟨p * v, by rw [he]; ring⟩
  have hvn : v ∣ n := ⟨p * d, by rw [he]; ring⟩
  have hpd : (p : ℝ) ≤ d := by rw [hp]; exact_mod_cast Nat.minFac_le_of_dvd hd₁ hdn
  have hpu' : V < (p : ℝ) := by
    apply lt_of_mul_lt_mul_right _ hT.le
    rw [he₂]
    exact hu.trans_le (mul_le_mul_of_nonneg_left hd hp₀.le)
  have hv₁ : 1 < v := by
    by_contra! h
    have h' : (v : ℝ) ≤ 1 := by exact_mod_cast h
    have hd' : (p : ℝ) * d ≤ T * T := mul_le_mul (hpd.trans hd) hd (by positivity) hT.le
    nlinarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ (p : ℝ) * d by positivity),
      mul_lt_mul_of_pos_left htu hT]
  have hpv : (p : ℝ) ≤ v := by rw [hp]; exact_mod_cast Nat.minFac_le_of_dvd hv₁ hvn
  have hvT : (v : ℝ) < T := by
    have hv₀ : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
    apply lt_of_mul_lt_mul_right _ hu₀.le
    nlinarith [mul_lt_mul_of_pos_right hu hv₀]
  have htp : T < (n.minFac : ℝ) ^ 2 := by
    rw [← hp]
    exact hvt.trans_le (pow_le_pow_left₀ hV.le hpu'.le _)
  exact ⟨hp', prime_of_small_divisor hdn hd₁ (hd.trans_lt htp),
    prime_of_small_divisor hvn hv₁ (hvT.trans htp), hpu', hpd, hd, hpv, hvT⟩

/-- A crossing above the upper edge has exactly three prime factors,
counted with multiplicity, in the prescribed open-closed interval. -/
theorem upper_crossing {n p u : ℕ} (hn : 1 < n) (hc : ¬ n.Prime)
    (hp : p = n.minFac) (hun : u ∣ n) (hpu : p ∣ u)
    {θ : ℝ} (ht : θ < 2 / 5)
    (hd : ((u / p : ℕ) : ℝ) ≤ (n : ℝ) ^ θ)
    (hu : (n : ℝ) ^ (1 - θ) < (u : ℝ)) :
    let d := u / p
    let v := n / u
    n = p * d * v ∧ p.Prime ∧ d.Prime ∧ v.Prime ∧
      (n : ℝ) ^ (1 - 2 * θ) < p ∧ (p : ℝ) ≤ d ∧ (d : ℝ) ≤ (n : ℝ) ^ θ ∧
      (p : ℝ) ≤ v ∧ (v : ℝ) < (n : ℝ) ^ θ := by
  have he : n = p * (u / p) * (n / u) := by
    rw [Nat.mul_div_cancel' hpu, Nat.mul_div_cancel' hun]
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have h₀ : 0 < (n : ℝ) := by linarith
  refine ⟨he, upper_aux (U := (n : ℝ) ^ (1 - θ)) hn hc hp he (by positivity)
    (by positivity) ?_ ?_ ?_ ?_ hd ?_⟩
  · exact Real.rpow_lt_rpow_of_exponent_lt hn' (by linarith)
  · rw [← Real.rpow_add h₀, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
  · rw [← Real.rpow_add h₀, show 1 - 2 * θ + θ = 1 - θ by ring]
  · rw [← Real.rpow_mul_natCast h₀.le]
    exact Real.rpow_lt_rpow_of_exponent_lt hn' (by norm_num; linarith)
  · rwa [← Nat.cast_mul, Nat.mul_div_cancel' hpu]

theorem exponents :
    (376 : ℝ) / 1000 < 2 / 5 ∧ (1 : ℝ) - 2 * (376 / 1000) = 248 / 1000 ∧
      (1 : ℝ) - 376 / 1000 = 624 / 1000 := by norm_num

/-- An upper crossing contributes nonpositively after pairing. If
the second prime equals p its contribution vanishes. -/
theorem upper_sign {n p u : ℕ} (hn : 1 < n) (hc : ¬ n.Prime)
    (hp : p = n.minFac) (hun : u ∣ n) (hpu : p ∣ u)
    {θ : ℝ} (ht : θ < 2 / 5)
    (hd : ((u / p : ℕ) : ℝ) ≤ (n : ℝ) ^ θ)
    (hu : (n : ℝ) ^ (1 - θ) < (u : ℝ)) :
    μ u = if u / p = p then 0 else 1 := by
  obtain ⟨_, h₁, h₂, _⟩ := upper_crossing hn hc hp hun hpu ht hd hu
  split
  · rename_i he
    exact vanishes h₁ hpu (by rw [he])
  · rename_i he
    have hcop : Nat.Coprime p (u / p) := h₁.coprime_iff_not_dvd.mpr
      (fun hx => he ((Nat.prime_dvd_prime_iff_eq h₁ h₂).mp hx).symm)
    calc
      μ u = μ (p * (u / p)) := by rw [Nat.mul_div_cancel' hpu]
      _ = 1 := by
        rw [isMultiplicative_moebius.map_mul_of_coprime hcop,
          moebius_apply_prime h₁, moebius_apply_prime h₂]
        norm_num

end
end GrossCrossings.Directional.StripLeast
