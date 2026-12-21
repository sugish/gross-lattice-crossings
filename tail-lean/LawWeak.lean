import Mathlib

/-!
# Prime frequencies and right-hand limits at atoms

The empirical distribution evaluated at the threshold itself can miss
an atom approached from above. The order here is to take the prime limit
at each small positive offset and then let that offset decrease to zero.
-/

noncomputable section
namespace LowerLaw
open Filter Topology
open scoped Classical

/-- Frequency among primes at most `X`. -/
def primeDensity (A : ℕ → Prop) (X : ℕ) : ℝ :=
  (((Finset.range (X+1)).filter (fun p : ℕ => p.Prime ∧ A p)).card : ℝ) /
    Nat.primeCounting X

/-- If each prime satisfying `A` from `K` onwards satisfies `B`,
at most `K` exceptional integers can affect this inequality. -/
theorem primeDensity_le {A B : ℕ → Prop} {K : ℕ}
    (h : ∀ p : ℕ, K ≤ p → p.Prime → A p → B p) (X : ℕ) :
    primeDensity A X ≤ primeDensity B X + (K : ℝ) / Nat.primeCounting X := by
  let s (P : ℕ → Prop) := (Finset.range (X+1)).filter (fun p : ℕ => p.Prime ∧ P p)
  have hs : s A ⊆ s B ∪ Finset.range K := by
    intro p hp
    obtain ⟨hpX,hp',ha⟩ := Finset.mem_filter.mp hp
    rcases lt_or_ge p K with hk|hk
    · exact Finset.mem_union.mpr (.inr (Finset.mem_range.mpr hk))
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hpX,hp',h p hk hp' ha⟩))
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hc
  unfold primeDensity
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

/-- Finite exceptions on primes do not change the limiting frequency. -/
theorem primeDensity_congr {A B : ℕ → Prop} {L : ℝ}
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → (A p ↔ B p))
    (hA : Tendsto (primeDensity A) atTop (𝓝 L)) :
    Tendsto (primeDensity B) atTop (𝓝 L) := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 h
  have he : Tendsto (fun X : ℕ => (K : ℝ) / Nat.primeCounting X) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (K : ℝ)).comp Nat.tendsto_primeCounting
  have hlow := hA.sub he
  have hupp := hA.add he
  rw [sub_zero] at hlow
  rw [add_zero] at hupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp ?_ ?_
  · intro X
    exact sub_le_iff_le_add.mpr (primeDensity_le (fun p hp hq => (hK p hp hq).mp) X)
  · intro X
    exact primeDensity_le (fun p hp hq => (hK p hp hq).mpr) X

/-- At every sufficiently small positive offset, a gap on the excluded
side recovers the closed-side mass. The prime cutoff may depend on the
offset. No convergence of the empirical CDF at `t` itself is used. -/
theorem closed_limit {z : ℕ → ℝ} {A : ℕ → Prop} {t L : ℝ}
    (hA : Tendsto (primeDensity A) atTop (𝓝 L))
    (hlo : ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop, p.Prime → A p → z p ≤ t+ε)
    (hhi : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ¬A p → t+δ < z p) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Tendsto (primeDensity (fun p => z p ≤ t+ε)) atTop (𝓝 L) := by
  obtain ⟨δ,hδ,hout⟩ := hhi
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
    with ε hε hεδ
  apply primeDensity_congr _ hA
  filter_upwards [hlo ε hε,hout] with p hp hp'
  intro hprime
  refine ⟨hp hprime,fun hle => ?_⟩
  by_contra hnot
  exact not_lt_of_ge hle ((add_lt_add_right (show ε < δ from hεδ) t).trans (hp' hprime hnot))

end LowerLaw
end

#print axioms LowerLaw.primeDensity_le
#print axioms LowerLaw.primeDensity_congr
#print axioms LowerLaw.closed_limit
