import GrossCrossings.Directional.CriticalDensity
import Mathlib.Tactic.GCongr

/-!
# Critical width: selection and mass of source minors

All masses use the normalized units of CriticalDensity.
-/

namespace GrossCrossings.Directional.CriticalDensity
open Finset
noncomputable section

/-- Source minors carrying every prime in Y. -/
def sources (s Y : Finset ℕ) := s.filter (fun D => Y ⊆ D.primeFactors)

/-- The selected subset of sources with small reciprocal tail. -/
def keep (s Y Z : Finset ℕ) (τ : ℝ) :=
  (sources s Y).filter (fun D => tail Z D ≤ τ)

variable {s Y Z : Finset ℕ} {m : ℕ → ℝ} {D : ℕ} {τ : ℝ}

theorem sources_sub : sources s Y ⊆ s := filter_subset _ _
theorem keep_sub : keep s Y Z τ ⊆ s :=
  (filter_subset _ _).trans sources_sub

theorem keep_mass {μ : ℝ} (hm : ∀ E ∈ s, 0 ≤ m E) (ht : 0 < τ)
    (hsrc : μ ≤ ∑ D ∈ sources s Y, m D)
    (hbad : badMass s Z m ≤ μ / 2 * τ) :
    μ / 2 ≤ ∑ D ∈ keep s Y Z τ, m D := by
  have hh : (∑ D ∈ sources s Y, m D) * τ ≤ (∑ D ∈ keep s Y Z τ, m D) * τ +
      badMass s Z m := by
    have hle : (∑ D ∈ sources s Y, m D * tail Z D) ≤ badMass s Z m :=
      sum_le_sum_of_subset_of_nonneg sources_sub fun D h _ =>
        mul_nonneg (hm D h) (tail_nonneg Z D)
    refine le_trans ?_ (add_le_add le_rfl hle)
    rw [keep, sum_filter, sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun D h => ?_
    have hn := hm D (sources_sub h)
    split
    · exact le_add_of_nonneg_right (mul_nonneg hn (tail_nonneg _ _))
    · rename_i hD
      rw [zero_mul, zero_add]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hD) hn
  apply le_of_mul_le_mul_right _ ht
  linarith only [hh, hbad, mul_le_mul_of_nonneg_right hsrc ht.le]

/-- Summing the two-root estimate over the prime divisors of D. -/
theorem removed_le {C δ : ℝ} (hδ : 0 ≤ δ)
    (hp : ∀ p ∈ D.primeFactors, divisibleMass s m p ≤ C * (1 / (p : ℝ)) + δ)
    (Z : Finset ℕ) :
    (∑ p ∈ D.primeFactors \ Z, divisibleMass s m p) ≤
      C * tail Z D + (D.primeFactors.card : ℝ) * δ := by
  refine (sum_le_sum (fun p h => hp p (mem_sdiff.mp h).1)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card sdiff_subset)) hδ)

/-- If the mass of partners avoiding Z is at least b, one half of b
survives in the Euler-weighted sum. -/
theorem retained_partners {b C δ : ℝ} (hs : ∀ E ∈ s, E ≠ 0)
    (hm : ∀ E ∈ s, 0 ≤ m E) (hd : D ∈ keep s Y Z τ)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hfree : b ≤ freeMass s Z m) (hbad : badMass s Z m ≤ b / 8)
    (ht : C * τ ≤ b / 8)
    (hp : ∀ p ∈ D.primeFactors, divisibleMass s m p ≤ C * (1 / (p : ℝ)) + δ)
    (hcard : (D.primeFactors.card : ℝ) * δ ≤ b / 4) :
    b / 2 ≤ partners s m D := by
  have h1 := partners_lower hs hm Z (hs D (keep_sub hd))
  have h2 := removed_le hδ hp Z
  have h3 := mul_le_mul_of_nonneg_left (mem_filter.mp hd).2 hC
  linarith only [h1,h2,h3,hfree,hbad,ht,hcard]

/-- Transfer from a graph mass estimate with an aggregate absolute error. -/
theorem keep_energy {μ g : ℝ} {W G : ℕ → ℝ}
    (hm : ∀ E ∈ s, 0 ≤ m E) (hp : ∀ p ∈ Z, Nat.Prime p)
    (hg : 0 < g) (ht : 0 < τ) (ht' : τ ≤ 1/2)
    (hsrc : μ ≤ ∑ D ∈ sources s Y, m D)
    (hbad : badMass s Z m ≤ μ / 2 * τ)
    (hgraph : ∀ D ∈ s, g * m D ≤ G D)
    (herr : (∑ D ∈ s, |W D - rho D * G D|) ≤ factor Z * g * μ / 8) :
    factor Z * g * μ / 8 ≤ ∑ D ∈ keep s Y Z τ, W D := by
  have hπ := factor_pos hp
  have hsum : factor Z / 2 * g * (μ / 2) ≤
      (∑ D ∈ keep s Y Z τ, W D) + ∑ D ∈ s, |W D - rho D * G D| := by
    refine (mul_le_mul_of_nonneg_left (keep_mass hm ht hsrc hbad)
      (by positivity : 0 ≤ factor Z / 2 * g)).trans ?_
    have he : (∑ D ∈ keep s Y Z τ, |W D - rho D * G D|) ≤
        ∑ D ∈ s, |W D - rho D * G D| :=
      sum_le_sum_of_subset_of_nonneg keep_sub fun _ _ _ => abs_nonneg _
    refine le_trans ?_ (add_le_add le_rfl he)
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro D h
    have hd := keep_sub h
    have hv : factor Z / 2 ≤ rho D := by
      apply le_trans _ (rho_lower hp D)
      linarith only [mul_le_mul_of_nonneg_left ((mem_filter.mp h).2.trans ht') hπ.le]
    rw [mul_assoc]
    refine le_trans (mul_le_mul hv (hgraph D hd) (mul_nonneg hg.le (hm D hd)) (rho_pos D).le) ?_
    linarith only [neg_le_abs (W D - rho D * G D)]
  linarith only [hsum,herr]

theorem total_energy {a g ε : ℝ} {W G : ℕ → ℝ}
    (hm : ∀ E ∈ s, 0 ≤ m E) (hg : 0 ≤ g) (ha : (∑ D ∈ s, m D) ≤ a)
    (hgraph : ∀ D ∈ s, G D ≤ g * m D)
    (herr : (∑ D ∈ s, |W D - rho D * G D|) ≤ ε) :
    (∑ D ∈ s, W D) ≤ g * a + ε := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left ha hg) herr)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun D h => ?_
  have hu := (mul_le_mul_of_nonneg_left (hgraph D h) (rho_pos D).le).trans
    (mul_le_of_le_one_left (mul_nonneg hg (hm D h)) (rho_le_one D))
  linarith only [hu,le_abs_self (W D - rho D * G D)]

end
end GrossCrossings.Directional.CriticalDensity
