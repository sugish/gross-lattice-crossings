import GrossCrossings.Directional.SignFiberDyadicThreshold
import GrossCrossings.Directional.SignFiberGateArc

/-!
# Threshold frequency on a prescribed free-sign pattern

Only the index set of free signs is fixed. All primitive input tuples
occur once. The internal row average retains its actual multiplicity.
The horizontal error is charged only to external tuples passing the
vertical test, including when the requested threshold is the full row.
-/

namespace GrossCrossings.Directional.SignFiberGateRow

open Finset Real MeasureTheory SignFiberGrid SignFiberVerticalSieve
  SignFiberVerticalPartial SignFiberVerticalSection SignFiberVerticalPattern
  SignFiberDiskEvent SignFiberDyadicThreshold SignFiberHorizontalExp SignFiberClipped

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (N : ι → ℕ) (J : Finset ι) (σ : ↥Jᶜ → Bool)

/-- Empirical tail for one external sign assignment, given the pattern J. -/
def eventFreq (s β u t₁ t₂ : ℝ) (n : ℕ) : ℝ :=
  (∑ q : ↥(event N J), if n ≤ (diskHits N J σ q.val s β u t₁ t₂).card
    then (1 : ℝ) else 0) / (event N J).card

theorem eventFreq_eq_freq (s β u t₁ t₂ : ℝ) (n : ℕ) :
    eventFreq N J σ s β u t₁ t₂ n =
      freq (event N J) (fun x => n ≤ (diskHits N J σ x s β u t₁ t₂).card) := by
  let f (x : ∀ i, Point (N i)) :=
    if n ≤ (diskHits N J σ x s β u t₁ t₂).card then (1 : ℝ) else 0
  unfold eventFreq
  rw [sum_coe_sort (event N J) f]
  unfold f
  rw [← sum_filter]
  simp [freq]

theorem eventFreq_mem (s β u t₁ t₂ : ℝ) (n : ℕ) :
    eventFreq N J σ s β u t₁ t₂ n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [eventFreq_eq_freq, freq]
  refine ⟨by positivity, ?_⟩
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _))
    (Nat.cast_nonneg _)).trans (div_self_le_one _)

/-- Splitting the sample and refreshing the horizontal coordinates leave
the unweighted empirical tail unchanged, including for empty samples. -/
theorem eventFreq_eq (s β u t₁ t₂ : ℝ) (n : ℕ) :
    eventFreq N J σ s β u t₁ t₂ n =
      (∑ y : Inside (orders N J), (∑ x : ↥(outside (orders N Jᶜ)),
        diskTail N J σ y x s β u t₁ t₂ n) / (outside (orders N Jᶜ)).card) /
          Fintype.card (Inside (orders N J)) := by
  let L := orders N J
  let T := outside (orders N Jᶜ)
  let f (x : ↥T) (y : Inside L) :=
    if n ≤ (diskHits N J σ ((eventEquiv N J) (y, x)).val s β u t₁ t₂).card
    then (1 : ℝ) else 0
  have he (x : ↥T) :
      (∑ y : Inside L, f x y) = ∑ y : Inside L, diskTail N J σ y x s β u t₁ t₂ n :=
    (sum_resample L (f x)).symm
  unfold eventFreq
  rw [← (eventEquiv N J).sum_comp, ← Fintype.card_coe (event N J),
    ← Fintype.card_congr (eventEquiv N J), Fintype.sum_prod_type, Fintype.card_prod,
    Fintype.card_coe, Nat.cast_mul, mul_comm, ← div_div, ← sum_div]
  change ((∑ y : Inside L, ∑ x : ↥T, f x y) / _ / _) = _
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun y x =>
    diskTail N J σ y x s β u t₁ t₂ n)]
  exact congrArg (fun a : ℝ => a / T.card / Fintype.card (Inside L))
    (sum_congr rfl fun x _ => he x)

/-- Arc frequency at a fixed translated ordinate. -/
def arcMean (M : ι → ℕ) (a : ι → Bool) (b : AddCircle (1 : ℝ)) (h z t : ℝ) : ℝ :=
  ∫ x, (if ‖total M a b x‖ ≤ h then
    gate t (min 1 (width (‖total M a b x‖ / h) / z)) else 0) ∂sample M

/-- The external vertical average with the correct internal multiplicities. -/
def verticalMean (h z t₂ t : ℝ) : ℝ :=
  (∑ y : Inside (orders N J), arcMean (orders N Jᶜ) σ
    (shift (orders N J) t₂ (key (orders N J) y)) h z t) /
      Fintype.card (Inside (orders N J))

/-- Exact comparison with the frequency of a closed test on the retained
external sample, including its endpoint atoms. -/
theorem arcMean_eq_freq (M : ι → ℕ) (a : ι → Bool) (b : AddCircle (1 : ℝ)) (h z t : ℝ) :
    arcMean M a b h z t = freq (outside M) (fun x =>
      ‖total M a b x‖ ≤ h ∧ t ≤ min 1 (width (‖total M a b x‖ / h) / z)) := by
  rw [arcMean, sample_integral]
  have hite (A B : Prop) [Decidable A] [Decidable B] :
      (if A then if B then (1:ℝ) else 0 else 0) = if A ∧ B then 1 else 0 := by
    by_cases ha : A <;> simp [ha]
  simp only [gate, hite, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, freq]

private theorem arcMean_eq_sum (M : ι → ℕ) (a : ι → Bool) (b : AddCircle (1 : ℝ))
    (h z t : ℝ) :
    arcMean M a b h z t =
      (∑ x : ↥(outside M), if ‖total M a b x.val‖ ≤ h then
        gate t (min 1 (width (‖total M a b x.val‖ / h) / z)) else 0) /
          (outside M).card := by
  rw [arcMean, sample_integral]
  exact congrArg (fun a : ℝ => a / (outside M).card) (sum_coe_sort _ _).symm

private theorem avg_local {Ω : Type*} [Fintype Ω] (D : ℝ) (hD : 0 ≤ D)
    (F G P : Ω → ℝ) (R : Ω → Prop) [DecidablePred R] {ε B : ℝ} (hε : 0 ≤ ε)
    (hb : (∑ x, if R x then (1:ℝ) else 0) / D ≤ B)
    (h : ∀ x, (if R x then F x - ε else 0) ≤ P x ∧
      P x ≤ if R x then G x + ε else 0) :
    (∑ x, if R x then F x else 0) / D - B * ε ≤ (∑ x, P x) / D ∧
      (∑ x, P x) / D ≤ (∑ x, if R x then G x else 0) / D + B * ε := by
  have hc := mul_le_mul_of_nonneg_right hb hε
  have hl (x) : (if R x then F x else 0) - (if R x then (1:ℝ) else 0) * ε ≤ P x := by
    by_cases hx : R x <;> simpa [hx] using (h x).1
  have hu (x) : P x ≤ (if R x then G x else 0) + (if R x then (1:ℝ) else 0) * ε := by
    by_cases hx : R x <;> simpa [hx] using (h x).2
  have h₁ := div_le_div_of_nonneg_right (sum_le_sum (s := univ) fun x _ => hl x) hD
  have h₂ := div_le_div_of_nonneg_right (sum_le_sum (s := univ) fun x _ => hu x) hD
  rw [sum_sub_distrib, ← sum_mul, sub_div, mul_div_right_comm] at h₁
  rw [sum_add_distrib, ← sum_mul, add_div, mul_div_right_comm] at h₂
  exact ⟨(sub_le_sub_left hc _).trans h₁, h₂.trans (add_le_add le_rfl hc)⟩

private theorem pass_bound (M : ι → ℕ) (hM : ∀ i, 3 ≤ M i)
    (hc : Pairwise (fun i j => (M i).Coprime (M j))) (a : ι → Bool)
    (b : AddCircle (1 : ℝ)) {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1/2) :
    (∑ x : ↥(outside M), if ‖total M a b x.val‖ ≤ h then (1 : ℝ) else 0) /
      (outside M).card ≤ 2 * h + discrepancy M := by
  rw [sum_coe_sort (outside M) (fun x => if ‖total M a b x‖ ≤ h then (1:ℝ) else 0),
    ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hp := (abs_le.mp (avoiding_arcs M hM hc a b hh hh')).2
  rw [sub_le_iff_le_add, add_comm] at hp
  exact hp

/-- The error in the row average is the horizontal discrepancy times
an upper bound on the probability of passing the vertical test. -/
theorem outside_sandwich (hN : ∀ i, 3 ≤ N i)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) {s u : ℝ}
    (hs : 0 < s) (hu : 0 < u) (hsep : u * s < 1/2)
    (β t₁ t₂ : ℝ) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 2 ^ J.card)
    (hJ : J.Nonempty) {η : ℝ} (hη : 0 < η) (y : Inside (orders N J)) :
    let τ := (n : ℝ) / 2 ^ J.card
    let M := orders N Jᶜ
    let b := shift (orders N J) t₂ (key (orders N J) y)
    let err := (2 * (u * s) + discrepancy M) * (envelope 1 J.card / η)
    let p := (∑ x : ↥(outside M), diskTail N J σ y x s β u t₁ t₂ n) / (outside M).card
    arcMean M σ b (u * s) (s / u) (min 1 (τ + η)) - err ≤ p ∧
      p ≤ arcMean M σ b (u * s) (s / u) (τ - η) + err := by
  dsimp only
  rw [arcMean_eq_sum, arcMean_eq_sum]
  exact avg_local _ (Nat.cast_nonneg _) _ _ _
    (fun x => height N J σ y x t₂ ≤ u * s)
    (div_nonneg (envelope_nonneg _ _) hη.le)
    (pass_bound (orders N Jᶜ) (fun i => hN i.val) (hc.comp_of_injective Subtype.val_injective)
      σ (shift (orders N J) t₂ (key (orders N J) y)) (mul_pos hu hs).le hsep.le)
    (fun x => disk_sandwich N J σ y x hc
      (fun i => le_trans (by decide : 2 ≤ 3) (hN i)) hs hu hsep β t₁ t₂ hn hn' hJ hη)

private theorem avg_sandwich {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (F G P : Ω → ℝ) (E : ℝ) (h : ∀ x, F x - E ≤ P x ∧ P x ≤ G x + E) :
    (∑ x, F x) / Fintype.card Ω - E ≤ (∑ x, P x) / Fintype.card Ω ∧
      (∑ x, P x) / Fintype.card Ω ≤ (∑ x, G x) / Fintype.card Ω + E := by
  have hd : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have h₁ := div_le_div_of_nonneg_right (sum_le_sum (s := univ) fun x _ => (h x).1) hd.le
  have h₂ := div_le_div_of_nonneg_right (sum_le_sum (s := univ) fun x _ => (h x).2) hd.le
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    sub_div, add_div, mul_div_cancel_left₀ _ hd.ne'] at h₁ h₂
  exact ⟨h₁, h₂⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem inside_nonempty (hN : ∀ i, 3 ≤ N i) :
    Nonempty (Inside (orders N J)) := by
  have hf := free_nonempty (orders N J)
    (fun i => lt_of_lt_of_le (by decide : 0 < 3) (hN i.val))
  exact ⟨fun i => ⟨(hf i).choose, (hf i).choose_spec⟩⟩

/-- Average the fixed-row inequalities over all internal tuples, using the
actual multiplicities of the prescribed ordinates. -/
theorem event_sandwich (hN : ∀ i, 3 ≤ N i)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) {s u : ℝ}
    (hs : 0 < s) (hu : 0 < u) (hsep : u * s < 1/2)
    (β t₁ t₂ : ℝ) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 2 ^ J.card)
    (hJ : J.Nonempty) {η : ℝ} (hη : 0 < η) :
    let τ := (n : ℝ) / 2 ^ J.card
    let err := (2 * (u * s) + discrepancy (orders N Jᶜ)) * (envelope 1 J.card / η)
    verticalMean N J σ (u * s) (s / u) t₂ (min 1 (τ + η)) - err ≤
      eventFreq N J σ s β u t₁ t₂ n ∧
    eventFreq N J σ s β u t₁ t₂ n ≤
      verticalMean N J σ (u * s) (s / u) t₂ (τ - η) + err := by
  let _ := inside_nonempty N J hN
  dsimp only
  rw [eventFreq_eq]
  exact avg_sandwich _ _ _ _
    (outside_sandwich N J σ hN hc hs hu hsep β t₁ t₂ hn hn' hJ hη)


/-- A fixed closed threshold has the predicted vertical length up to
one discrepancy, also at the limiting circle of radius zero. -/
theorem verticalMean_bound (hN : ∀ i, 3 ≤ N i)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) {h z t : ℝ}
    (hh : 0 < h) (hh' : h ≤ 1/2) (hz : 0 < z) (t₂ : ℝ)
    (ht : 0 < t) (ht' : t ≤ 1) :
    |verticalMean N J σ h z t₂ t - 2 * h * √(1 - t^2 * z^2 / 4)| ≤
      discrepancy (orders N Jᶜ) := by
  let L := orders N J
  let M := orders N Jᶜ
  let F (y : Inside L) := arcMean M σ (shift L t₂ (key L y)) h z t
  let c := 2 * h * √(1 - t^2 * z^2 / 4)
  let _ := inside_nonempty N J hN
  have hd : 0 < (Fintype.card (Inside L) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp (y : Inside L) : |F y - c| ≤ discrepancy M :=
    SignFiberGateArc.sample_gate M (fun i => hN i.val)
      (hc.comp_of_injective Subtype.val_injective)
      σ (shift L t₂ (key L y)) hh hh' hz ht ht'
  change |(∑ y, F y) / Fintype.card (Inside L) - c| ≤ discrepancy M
  rw [div_sub' hd.ne', abs_div, abs_of_pos hd, div_le_iff₀ hd,
    ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa [mul_comm] using sum_le_sum (s := univ) (fun y _ => hp y)

set_option maxHeartbeats 500000 in
/-- The single-row estimate for the integer event on the actual grid.
The vertical discrepancy is paid once, and the horizontal error is
multiplied by the vertical pass probability bound. -/
theorem event_bound (hN : ∀ i, 3 ≤ N i)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) {s u : ℝ}
    (hs : 0 < s) (hu : 0 < u) (hsep : u * s < 1/2)
    (β t₁ t₂ : ℝ) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 2 ^ J.card)
    (hJ : J.Nonempty) {η : ℝ} (hη : 0 < η)
    (hτη : η < (n : ℝ) / 2 ^ J.card) :
    let τ := (n : ℝ) / 2 ^ J.card
    let Δ := discrepancy (orders N Jᶜ)
    let ε := envelope 1 J.card / η
    2 * u * s * √(1 - (min 1 (τ + η) * s / u)^2 / 4) -
      (Δ + (2 * u * s + Δ) * ε) ≤ eventFreq N J σ s β u t₁ t₂ n ∧
    eventFreq N J σ s β u t₁ t₂ n ≤
      2 * u * s * √(1 - ((τ - η) * s / u)^2 / 4) +
        (Δ + (2 * u * s + Δ) * ε) := by
  let τ := (n : ℝ) / 2 ^ J.card
  have ht : τ ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hn')
  have hp : 0 < min 1 (τ + η) := lt_min zero_lt_one (add_pos (hη.trans hτη) hη)
  have hu' : τ - η ≤ 1 := (sub_le_self _ hη.le).trans ht
  have h₁ := (abs_le.mp (verticalMean_bound N J σ hN hc (mul_pos hu hs)
    hsep.le (div_pos hs hu) t₂ hp (min_le_left _ _))).1
  have h₂ := (abs_le.mp (verticalMean_bound N J σ hN hc (mul_pos hu hs)
    hsep.le (div_pos hs hu) t₂ (sub_pos.mpr hτη) hu')).2
  have h₃ := event_sandwich N J σ hN hc hs hu hsep β t₁ t₂ hn hn' hJ hη
  dsimp only at h₃ ⊢
  have he (t : ℝ) : (t * s / u)^2 = t^2 * (s / u)^2 := by rw [mul_div_assoc, mul_pow]
  simp only [mul_assoc (2 : ℝ) u s, he]
  constructor
  · apply le_trans _ h₃.1
    rw [← sub_sub]
    exact sub_le_sub (by linarith only [h₁]) le_rfl
  · apply le_trans h₃.2
    rw [← add_assoc]
    exact add_le_add (by linarith only [h₂]) le_rfl

end
end GrossCrossings.Directional.SignFiberGateRow
