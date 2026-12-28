import GrossCrossings.Directional.CriticalDensityFamily

/-!
# From the two-root estimate to the averaged prime tail

This proves the finite summation in (6) for positive odd determinants.
Only the number of blocks divisible by an individual prime is an input.
-/

namespace GrossCrossings.Directional.CriticalDensity
open Finset Filter
noncomputable section

private theorem squares {Z : ℕ} (hZ : 0 < Z) (Q : ℕ) :
    (∑ p ∈ Ioc Z Q, 1/(p : ℝ)^2) ≤ 1/(Z : ℝ) := by
  by_cases h : Q < Z
  · rw [Ioc_eq_empty_of_le h.le,sum_empty]
    positivity
  have hq := le_of_not_gt h
  suffices (∑ p ∈ Ioc Z Q, 1/(p : ℝ)^2) ≤ 1/(Z : ℝ) - 1/(Q : ℝ) from
    this.trans (sub_le_self _ (by positivity))
  clear h
  induction Q, hq using Nat.le_induction with
  | base => simp
  | succ q hq ih =>
    have hi : Ioc Z (q+1) = insert (q+1) (Ioc Z q) := by
      ext p
      simp only [mem_Ioc,mem_insert]
      omega
    rw [hi, sum_insert (by simp)]
    push_cast
    have hp : (0 : ℝ) < q := by exact_mod_cast hZ.trans_le hq
    have hs : 1 / ((q : ℝ)+1)^2 ≤ 1/(q : ℝ) - 1/((q : ℝ)+1) := by
      field_simp
      linarith
    linarith only [hs,ih]

theorem tail_sum {s : Finset ℕ} {m : ℕ → ℝ} {Q : ℕ} {C δ : ℝ}
    (hm : ∀ E ∈ s, 0 ≤ m E) (ho : ∀ E ∈ s, ¬ 2 ∣ E)
    (hQ : ∀ E ∈ s, E ≤ Q)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hroot : ∀ p : ℕ, Nat.Prime p → p ≤ Q →
      divisibleMass s m p ≤ C * (1 / (p : ℝ)) + δ) (n : ℕ) :
    badMass s (small n) m ≤ C / (2*(n : ℝ)+1) + δ * (1 + Real.log Q) := by
  let P := (Ioc (2*n+1) Q).filter Nat.Prime
  have hsub (E : ℕ) (he : E ∈ s) :
      E.primeFactors \ small n ⊆ P.filter (fun p => p ∣ E) := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    obtain ⟨hpr,hpe,hne⟩ := Nat.mem_primeFactors.mp h1
    have hpeq : p ≠ 2 := fun h => ho E he (h ▸ hpe)
    have hlu := hpr.two_le
    have hpl : 2*n+1 < p := by
      by_contra! hh
      exact h2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hh⟩,hpr⟩)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨hpl,(Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hpe).trans (hQ E he)⟩,hpr⟩,hpe⟩
  have hi : (∑ p ∈ P, 1/(p : ℝ)^2) ≤ 1/(2*(n : ℝ)+1) := by
    have hx := squares (show 0 < 2*n+1 by omega) Q
    push_cast at hx
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity)).trans hx
  have hj : (∑ p ∈ P, 1/(p : ℝ)) ≤ 1 + Real.log Q := by
    have hh := harmonic_le_one_add_log Q
    rw [harmonic_eq_sum_Icc] at hh
    push_cast at hh
    simp only [one_div]
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans hh
    intro p hp
    have hh' := mem_Ioc.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨by omega,hh'.2⟩
  calc
    badMass s (small n) m ≤ ∑ E ∈ s, m E * ∑ p ∈ P with p ∣ E, 1/(p : ℝ) := by
      exact sum_le_sum fun E he => mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (hsub E he) (fun _ _ _ => by positivity)) (hm _ he)
    _ = ∑ p ∈ P, divisibleMass s m p * (1/(p : ℝ)) := by
      unfold divisibleMass
      simp only [sum_filter, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
      rw [sum_comm]
    _ ≤ ∑ p ∈ P, (C * (1/(p : ℝ)^2) + δ * (1/(p : ℝ))) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hi',hprime⟩ := mem_filter.mp hp
      refine (mul_le_mul_of_nonneg_right (hroot p hprime (mem_Ioc.mp hi').2)
        (by positivity : 0 ≤ 1/(p : ℝ))).trans ?_
      apply le_of_eq
      ring
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      have h1 := mul_le_mul_of_nonneg_left hi hC
      rw [mul_one_div] at h1
      exact add_le_add h1 (mul_le_mul_of_nonneg_left hj hδ)

/-- A version using only individual-prime bounds and fixed-cutoff
box counts. In particular no averaged prime tail is assumed.
A single larger constant can absorb the factor two in the roots bound. -/
theorem intervals_of_roots {α : Type*} {l : Filter α} [l.NeBot]
    {f : α → Grid} {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (basic : ∀ᶠ i in l,
      (∀ D ∈ (f i).s, a ≤ (f i).scale / D ∧ (f i).scale / D ≤ A) ∧
      (∑ D ∈ (f i).s, (f i).m D) ≤ A ∧
      (∀ D ∈ (f i).s, a * (f i).m D ≤ (f i).G D ∧ (f i).G D ≤ A * (f i).m D))
    (graph : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      (∑ D ∈ (f i).s, |(f i).W D - rho D * (f i).G D|) ≤ ε)
    (roots : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∃ (Q : ℕ) (δ : ℝ), 0 ≤ δ ∧
      (∀ D ∈ (f i).s, ¬2 ∣ D ∧ D ≤ Q ∧ (D.primeFactors.card : ℝ) * δ ≤ ε) ∧
      (∀ p : ℕ, Nat.Prime p → p ≤ Q →
        divisibleMass (f i).s (f i).m p ≤ A/2 * (1 / (p : ℝ)) + δ) ∧
      δ * (1 + Real.log Q) ≤ ε)
    (box : ∃ N : ℕ, ∀ n ≥ N, ∃ μ : ℝ, 0 < μ ∧ ∀ᶠ i in l,
      μ ≤ (∑ D ∈ sources (f i).s (small n), (f i).m D) ∧
      a * factor (small n) ≤ freeMass (f i).s (small n) (f i).m ∧
      freeMass (f i).s (small n) (f i).m ≤ A * factor (small n))
    (K : ℝ → ℝ → α → ℕ → ℕ → ℕ) (x y : ℝ) (hxy : x < y) :
    0 < liminf (fun i =>
      (({ f i with K := K x y i } : Grid).relative (y-x) : EReal)) l := by
  refine intervals (a := a) (A := A) ?_ K x y hxy
  refine ⟨ha,hA,basic,graph,?_,?_⟩
  · intro ε hε
    filter_upwards [roots ε hε] with i hi
    obtain ⟨Q,δ,hδ,hq,hp,_⟩ := hi
    refine ⟨δ,hδ,?_,fun D hd => (hq D hd).2.2⟩
    intro D hd p hpd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero ((f i).hs D hd))
      (Nat.dvd_of_mem_primeFactors hpd)
    refine (hp p (Nat.prime_of_mem_primeFactors hpd) (hle.trans (hq D hd).2.1)).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right (half_le_self hA.le) (by positivity)) le_rfl
  · obtain ⟨N,hN⟩ := box
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨μ,hμ,hbox⟩ := hN n hn
    refine ⟨μ,hμ,?_⟩
    filter_upwards [hbox,roots (A/2/(2*(n : ℝ)+1)) (by positivity)] with i hi hj
    obtain ⟨Q,δ,hδ,hq,hp,hε⟩ := hj
    refine ⟨hi.1,hi.2.1,hi.2.2,?_⟩
    refine (tail_sum (f i).hm (fun D hd => (hq D hd).1) (fun D hd => (hq D hd).2.1)
      (half_pos hA).le hδ hp n).trans ?_
    refine (add_le_add le_rfl hε).trans ?_
    exact le_of_eq (by ring)

end
end GrossCrossings.Directional.CriticalDensity
