import GrossCrossings.Directional.SignFiberVerticalPattern

/-!
# End rows of the signed-fiber experiment

The ordered-distinct fraction is always at most one. When the external
block is large, conditioning on the free signs alone still costs at most
the external arc probability. No lower bound on the internal block size
or upper bound on the order of the moment is needed.
-/

namespace GrossCrossings.Directional.SignFiberEndRows

open Finset Real Filter SignFiberArc SignFiberGrid SignFiberIndependence
open SignFiberVerticalSection SignFiberVerticalPattern SignFiberVerticalPartial
open SignFiberVerticalSieve SignFiberVerticalDecay SignFiberHorizontalLink
open SignFiberHorizontalExp SignFiberClipped SignFiberSignPairs SignFiberHaarPair

noncomputable section

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The falling factorial counts ordered distinct hits and never
exceeds the number of unrestricted sign tuples, even for order zero. -/
theorem observed_bounds (L : κ → ℕ) (y : Inside L) (c : Circle) (ℓ : ℝ) (r : ℕ) :
    0 ≤ observed L y c ℓ r ∧ observed L y c ℓ r ≤ 1 := by
  unfold observed
  dsimp only
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  have h (S : Finset (κ → Bool)) :
      (S.card.descFactorial r : ℝ) ≤ ((2 : ℝ) ^ Fintype.card κ) ^ r := by
    have hc : S.card ≤ 2 ^ Fintype.card κ := by
      simpa only [Fintype.card_fun, Fintype.card_bool] using card_le_univ S
    exact_mod_cast (S.card.descFactorial_le_pow r).trans (Nat.pow_le_pow_left hc r)
  exact h _

private theorem mean_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, f i ≤ B) :
    (∑ i ∈ s, f i) / s.card ≤ B := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hB
  rw [div_le_iff₀ (Nat.cast_pos.mpr hs.card_pos)]
  simpa [mul_comm] using sum_le_sum hf

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Every vertical failure contributes zero. -/
theorem value_bounds (N : ι → ℕ) (σ : ι → Bool) (t : (κ → ℕ) → Circle)
    (L : κ → ℕ) (c : (κ → ℕ) → (∀ i, Point (N i)) → Circle)
    (h z : ℝ) (r : ℕ) (y : Inside L) (x : ∀ i, Point (N i)) :
    0 ≤ value N σ t L c h z r y x ∧ value N σ t L c h z r y x ≤ 1 := by
  unfold value
  split
  · exact observed_bounds _ _ _ _ _
  · exact ⟨le_rfl, zero_le_one⟩

theorem eventMean_bounds (N : ι → ℕ) (J : Finset ι) (σ : ↥Jᶜ → Bool)
    (t : (↥J → ℕ) → Circle)
    (c : (↥J → ℕ) → (∀ i : ↥Jᶜ, Point (N i.val)) → Circle) (h z : ℝ) (r : ℕ) :
    0 ≤ eventMean N J σ t c h z r ∧ eventMean N J σ t c h z r ≤ 1 := by
  unfold eventMean
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => (value_bounds _ _ _ _ _ _ _ _ _ _).1)
      (Nat.cast_nonneg _)
  · rw [← Fintype.card_coe (event N J), ← card_univ]
    exact mean_le _ _ zero_le_one fun _ _ => (value_bounds _ _ _ _ _ _ _ _ _ _).2

/-- The horizontal experiment cannot increase the external pass frequency. -/
theorem average_le_freq (N : ι → ℕ) (σ : ι → Bool) (t : Circle) (h : ℝ)
    (F : (∀ i, Point (N i)) → ℝ) (hf : ∀ x, F x ≤ 1) :
    average N σ t h F ≤ freq (outside N) (fun x => ‖total N σ t x‖ ≤ h) := by
  unfold average freq
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← sum_filter]
  simpa using sum_le_sum (s := (outside N).filter (fun x => ‖total N σ t x‖ ≤ h))
    (fun x _ => hf x)

/-- Only the one-sided vertical arc estimate at height h is needed,
and only at the translations used in the internal sample. -/
theorem conditional_of_arc (N : ι → ℕ) (σ : ι → Bool) (t : (κ → ℕ) → Circle)
    (L : κ → ℕ) (c : (κ → ℕ) → (∀ i, Point (N i)) → Circle)
    (h z : ℝ) (r : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (harc : ∀ y : Inside L, freq (outside N)
      (fun x => ‖total N σ (t (key L y)) x‖ ≤ h) ≤ B) :
    conditional N σ t L c h z r ≤ B := by
  rw [conditional, ← card_univ]
  refine mean_le _ _ hB fun y _ => ?_
  unfold oneTuple
  exact (average_le_freq _ _ _ _ _ fun _ => (observed_bounds _ _ _ _ _).2).trans (harc y)

/-- Upper bound on the original primitive conditioning event, obtained
by transporting the external pass frequency. -/
theorem eventMean_of_arc (N : ι → ℕ) (J : Finset ι) (σ : ↥Jᶜ → Bool)
    (t : (↥J → ℕ) → Circle)
    (c : (↥J → ℕ) → (∀ i : ↥Jᶜ, Point (N i.val)) → Circle)
    (h z : ℝ) (r : ℕ) {ε : ℝ} (hh : 0 ≤ h) (he : 0 ≤ ε)
    (harc : ∀ a : Circle, freq (outside (orders N Jᶜ))
      (fun x => ‖total (orders N Jᶜ) σ a x‖ ≤ h) ≤ 2 * h + ε) :
    0 ≤ eventMean N J σ t c h z r ∧ eventMean N J σ t c h z r ≤ 2 * h + ε := by
  refine ⟨(eventMean_bounds N J σ t c h z r).1, ?_⟩
  rw [eventMean_eq]
  exact conditional_of_arc _ _ _ _ _ _ _ _ (by positivity) fun _ => harc _

/-- Explicit discrepancy for a finite pattern. The size and coprimality
conditions involve only the external block. Above half-height the trivial
bound already suffices. -/
theorem eventMean_external (N : ι → ℕ) (J : Finset ι)
    (hN : ∀ i : ↥Jᶜ, 3 ≤ N i.val)
    (hc : Pairwise (fun i j : ↥Jᶜ => (N i.val).Coprime (N j.val)))
    (σ : ↥Jᶜ → Bool) (t : (↥J → ℕ) → Circle)
    (c : (↥J → ℕ) → (∀ i : ↥Jᶜ, Point (N i.val)) → Circle)
    (h z : ℝ) (r : ℕ) (hh : 0 ≤ h) :
    0 ≤ eventMean N J σ t c h z r ∧
      eventMean N J σ t c h z r ≤ 2 * h + discrepancy (orders N Jᶜ) := by
  have he : 0 ≤ discrepancy (orders N Jᶜ) := by unfold discrepancy; positivity
  by_cases hh' : h ≤ 1 / 2
  · refine eventMean_of_arc N J σ t c h z r hh he fun a => ?_
    have hbound := (abs_le.mp (avoiding_arcs (orders N Jᶜ) hN hc σ a hh hh')).2
    exact (sub_le_iff_le_add'.mp hbound)
  obtain ⟨hl, hu⟩ := eventMean_bounds N J σ t c h z r
  exact ⟨hl, hu.trans (by linarith)⟩

private theorem dyadic_exp (m : ℕ) : exp (-log 2 * (m : ℝ)) = 1 / (2 : ℝ) ^ m := by
  rw [neg_mul, mul_comm (log 2), exp_neg, exp_nat_mul, exp_log (by norm_num), one_div]

/-- An explicit threshold for the dyadic error on the external block. -/
theorem discrepancy_dyadic {δ : ℝ} {m : ℕ} (hδ : 0 < δ)
    (hm : threshold (log 2 / δ) ≤ δ * (m : ℝ))
    (N : ι → ℕ) (J : Finset ι) (hk : δ * m ≤ (Jᶜ.card : ℝ))
    (hN : ∀ i : ↥Jᶜ, 3 ≤ N i.val)
    (hc : Pairwise (fun i j : ↥Jᶜ => (N i.val).Coprime (N j.val))) :
    discrepancy (orders N Jᶜ) ≤ 1 / (2 : ℝ) ^ m := by
  have hfac := factorial_le_product (orders N Jᶜ)
    (fun i => lt_of_lt_of_le (by decide) (hN i)) hc
  rw [← dyadic_exp]
  exact error_dense hδ (log_nonneg (by norm_num)) hm (by rwa [Fintype.card_coe]) hfac

theorem eventMean_dyadic {δ : ℝ} {m : ℕ} (hδ : 0 < δ)
    (hm : threshold (log 2 / δ) ≤ δ * (m : ℝ))
    (N : ι → ℕ) (J : Finset ι) (hk : δ * m ≤ (Jᶜ.card : ℝ))
    (hN : ∀ i : ↥Jᶜ, 3 ≤ N i.val)
    (hc : Pairwise (fun i j : ↥Jᶜ => (N i.val).Coprime (N j.val)))
    (σ : ↥Jᶜ → Bool) (t : (↥J → ℕ) → Circle)
    (c : (↥J → ℕ) → (∀ i : ↥Jᶜ, Point (N i.val)) → Circle)
    (h z : ℝ) (r : ℕ) (hh : 0 ≤ h) :
    0 ≤ eventMean N J σ t c h z r ∧
      eventMean N J σ t c h z r ≤ 2 * h + 1 / (2 : ℝ) ^ m := by
  obtain ⟨hl, hu⟩ := eventMean_external N J hN hc σ t c h z r hh
  exact ⟨hl, hu.trans (add_le_add le_rfl (discrepancy_dyadic hδ hm N J hk hN hc))⟩

universe v

/-- Specialization to the height us and width parameter s/u, uniform over
all moments, grids, patterns, signs, translations and centers. -/
theorem eventMean_eventually {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
    ∀ (I : Type v) [Fintype I] [DecidableEq I] (N : I → ℕ),
      (∀ i, 3 ≤ N i) → Pairwise (fun i j => (N i).Coprime (N j)) →
      ∀ J : Finset I, δ * m ≤ (Jᶜ.card : ℝ) →
        ∀ (σ : ↥Jᶜ → Bool) (t : (↥J → ℕ) → Circle)
          (c : (↥J → ℕ) → (∀ i : ↥Jᶜ, Point (N i.val)) → Circle)
          (u s : ℝ) (r : ℕ), 0 ≤ u * s →
          0 ≤ eventMean N J σ t c (u * s) (s / u) r ∧
            eventMean N J σ t c (u * s) (s / u) r ≤ 2 * (u * s) + 1 / (2 : ℝ) ^ m := by
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hδ
  filter_upwards [ht.eventually (eventually_ge_atTop (threshold (log 2 / δ)))] with m hm
  intro I _ _ N hN hc J hk σ t c u s r hh
  exact eventMean_dyadic hδ hm N J hk (fun i => hN i.val)
    (hc.comp_of_injective Subtype.val_injective) σ t c _ _ r hh

end
end GrossCrossings.Directional.SignFiberEndRows
