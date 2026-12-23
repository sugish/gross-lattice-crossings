import GrossCrossings.Directional.SignFiberVerticalSection

/-!
# Conditioning on the free-sign pattern alone

In the conditional section of §4 of `poisson-fiber-law.md`, an internal
ordinate occurs once per primitive point on its row. The row bijection
and resampling identity keep these multiplicities. The final average
counts each full primitive tuple with free-sign pattern J exactly once
and evaluates the observed distinct-label fraction at that tuple.
-/

namespace GrossCrossings.Directional.SignFiberVerticalPattern

open Finset Real SignFiberArc SignFiberGrid SignFiberIndependence SignFiberVerticalSection
open SignFiberVerticalPartial SignFiberVerticalSieve SignFiberHorizontalLink
open SignFiberHorizontalExp SignFiberClipped SignFiberSignPairs SignFiberHaarPair

noncomputable section

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Internal tuples before forgetting the horizontal coordinates. -/
abbrev Inside (L : κ → ℕ) := ∀ i, ↥(freeSigns (vertical L) i)

def points (L : κ → ℕ) (y : Inside L) (i : κ) := (y i).val

/-- The prescribed vertical rows, indexed by their numerators. -/
def key (L : κ → ℕ) (y : Inside L) (i : κ) : ℕ := (points L y i).val.2

abbrev Rows (L : κ → ℕ) (y : Inside L) := ∀ i, Row (points L y i)

/-- Replace only the horizontal coordinates, preserving each vertical row. -/
def resample (L : κ → ℕ) (y : Inside L) (u : Rows L y) : Inside L :=
  fun i => ⟨(u i).val, by
    have h := (y i).property
    have he : vertical L i (u i).val = vertical L i (y i).val := by
      unfold vertical ordinate
      rw [(u i).property]
      rfl
    simp only [freeSigns, mem_filter, mem_univ, true_and, he] at h ⊢
    exact h⟩

omit [Fintype κ] [DecidableEq κ] in
theorem key_resample (L : κ → ℕ) (y : Inside L) (u : Rows L y) :
    key L (resample L y u) = key L y := funext fun i => (u i).property

/-- The entire equivalence class, with horizontal multiplicity intact. -/
def rowClass (L : κ → ℕ) (y : Inside L) : Finset (Inside L) :=
  univ.filter fun w => key L w = key L y

/-- Each horizontal refresh samples a row class bijectively. -/
def rowEquiv (L : κ → ℕ) (y : Inside L) : Rows L y ≃ ↥(rowClass L y) where
  toFun u := ⟨resample L y u, mem_filter.mpr ⟨mem_univ _, key_resample L y u⟩⟩
  invFun w i := ⟨points L w.val i, congrFun (mem_filter.mp w.property).2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Uniform resampling of the horizontal coordinates leaves the full
primitive average unchanged. A vertical class of size d occurs d times
before the refresh and each of its points receives weight 1/d. -/
theorem sum_resample (L : κ → ℕ) (f : Inside L → ℝ) :
    (∑ y : Inside L, (∑ u : Rows L y, f (resample L y u)) / Fintype.card (Rows L y)) =
      ∑ w, f w := by
  have hs (y : Inside L) :
      (∑ u : Rows L y, f (resample L y u)) / Fintype.card (Rows L y) =
        ∑ w ∈ rowClass L y, f w / (rowClass L y).card := by
    have he : (∑ u : Rows L y, f (resample L y u)) = ∑ w ∈ rowClass L y, f w :=
      ((rowEquiv L y).sum_comp (fun w => f w.val)).trans (sum_coe_sort _ f)
    rw [he, Fintype.card_congr (rowEquiv L y), Fintype.card_coe, sum_div]
  simp_rw [hs, rowClass, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  have hw : 0 < (rowClass L w).card := card_pos.mpr
    ⟨w, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  calc
    _ = ∑ y ∈ rowClass L w, f w / (rowClass L w).card := by
      rw [rowClass, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      by_cases h : key L w = key L y
      · rw [if_pos h, if_pos h.symm, h]
      · rw [if_neg h, if_neg (Ne.symm h)]
    _ = f w := by
      rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr hw).ne']

/-- The actual ordered-distinct fraction at one internal tuple, before
taking any averages. -/
def observed (L : κ → ℕ) (y : Inside L) (c : Circle) (ℓ : ℝ) (r : ℕ) : ℝ :=
  let original : Rows L y := fun i => ⟨points L y i, rfl⟩
  ((hits (abscissa L (points L y)) c ℓ original).card.descFactorial r : ℝ) /
    ((2 : ℝ) ^ Fintype.card κ) ^ r

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The external sign row is fixed. Its shift may use all internal row
numbers, and the horizontal center may also use the external tuple. -/
def oneTuple (N : ι → ℕ) (σ : ι → Bool) (t : (κ → ℕ) → Circle)
    (L : κ → ℕ) (y : Inside L)
    (c : (κ → ℕ) → (∀ i, Point (N i)) → Circle) (h z : ℝ) (r : ℕ) : ℝ :=
  average N σ (t (key L y)) h fun x =>
    observed L y (c (key L y) x)
      (min 1 (width (‖total N σ (t (key L y)) x‖ / h) / z)) r

/-- Averaging a single fixed row class gives exactly the finite fraction
used for the conditional horizontal estimate. -/
theorem row_average (N : ι → ℕ) (σ : ι → Bool) (t : (κ → ℕ) → Circle)
    (L : κ → ℕ) (y : Inside L)
    (c : (κ → ℕ) → (∀ i, Point (N i)) → Circle) (h z : ℝ) (r : ℕ) :
    (∑ u : Rows L y, oneTuple N σ t L (resample L y u) c h z r) /
        Fintype.card (Rows L y) =
      fractionAverage N σ (t (key L y)) L (points L y) (c (key L y)) h z r := by
  simp only [oneTuple, fractionAverage, average, key_resample]
  rw [← sum_div, sum_comm, div_right_comm, sum_div]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : ‖total N σ (t (key L y)) x‖ ≤ h
  · simp only [if_pos hx]
    rfl
  · simp [hx]

/-- Conditional mean on primitive inputs, with no vertical rows prescribed
on the internal block. -/
def conditional (N : ι → ℕ) (σ : ι → Bool) (t : (κ → ℕ) → Circle)
    (L : κ → ℕ)
    (c : (κ → ℕ) → (∀ i, Point (N i)) → Circle) (h z : ℝ) (r : ℕ) : ℝ :=
  (∑ y : Inside L, oneTuple N σ t L y c h z r) / Fintype.card (Inside L)

/-- Averaging the fixed-row section estimates uses exactly the primitive
multiplicities, even when two internal vertical rows have different sizes. -/
theorem conditional_eq (N : ι → ℕ) (σ : ι → Bool) (t : (κ → ℕ) → Circle)
    (L : κ → ℕ)
    (c : (κ → ℕ) → (∀ i, Point (N i)) → Circle) (h z : ℝ) (r : ℕ) :
    conditional N σ t L c h z r =
      (∑ y : Inside L,
        fractionAverage N σ (t (key L y)) L (points L y) (c (key L y)) h z r) /
        Fintype.card (Inside L) := by
  rw [conditional, ← sum_resample L (fun y => oneTuple N σ t L y c h z r)]
  exact congrArg (fun x : ℝ => x / Fintype.card (Inside L))
    (sum_congr rfl fun y _ => row_average N σ t L y c h z r)

/-- Averaging over the internal row numbers preserves any uniform bound.
Empty local rows do not occur because each index has the zero ordinate. -/
theorem conditional_bound (N : ι → ℕ) (σ : ι → Bool) (t : (κ → ℕ) → Circle)
    (L : κ → ℕ) (hL : ∀ j, 0 < L j)
    (c : (κ → ℕ) → (∀ i, Point (N i)) → Circle) (h z : ℝ) (r : ℕ)
    {main ε : ℝ}
    (hbound : ∀ y : Inside L,
      |fractionAverage N σ (t (key L y)) L (points L y) (c (key L y)) h z r - main| ≤ ε) :
    |conditional N σ t L c h z r - main| ≤ ε := by
  have hn : Nonempty (Inside L) := ⟨fun j =>
    ⟨(free_nonempty L hL j).choose, (free_nonempty L hL j).choose_spec⟩⟩
  have hc : 0 < (Fintype.card (Inside L) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr hn
  rw [conditional_eq, div_sub' hc.ne', abs_div, abs_of_pos hc, div_le_iff₀ hc,
    ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa [mul_comm] using sum_le_sum (s := univ) (fun y _ => hbound y)

universe v w

/-- Formula (4) after forgetting the internal vertical coordinates. -/
theorem conditional_eventually {δ b : ℝ} (hb : 0 ≤ b) (hb' : 2 * b < δ) :
    ∀ᶠ m : ℕ in Filter.atTop,
    ∀ (I : Type v) [Fintype I] [DecidableEq I] (N : I → ℕ),
      δ * m ≤ (Fintype.card I : ℝ) → (∀ i, 3 ≤ N i) →
      Pairwise (fun i j => (N i).Coprime (N j)) →
      ∀ (σ : I → Bool) (K : Type w) [Fintype K] [DecidableEq K] (L : K → ℕ),
        δ * m ≤ (Fintype.card K : ℝ) → (∀ i, 2 ≤ L i) →
        Pairwise (fun i j => (L i).Coprime (L j)) →
        ∀ (t : (K → ℕ) → Circle) (c : (K → ℕ) → (∀ i, Point (N i)) → Circle)
          (u s : ℝ) (r : ℕ), 0 < u → 0 < s → u * s ≤ 1 / 2 → 0 < r → r ≤ m →
          |conditional N σ t L c (u * s) (s / u) r -
            (u * s) * ∫ v in (-1 : ℝ)..1, profile (s / u) r v| ≤
            2 * (u * s) * exp (-δ / 128 * (m : ℝ)) +
              (1 + exp (-δ / 128 * (m : ℝ))) * exp (-b * (m : ℝ) * log m) := by
  filter_upwards [fraction_eventually.{v,w} hb hb'] with m hm
  intro I _ _ N hk hN hcN σ K _ _ L hj hL hcL t c u s r hu hs hus hr hrm
  refine conditional_bound N σ t L (fun j => lt_of_lt_of_le (by decide) (hL j)) c _ _ _ ?_
  exact fun y => hm I N hk hN hcN σ (t (key L y)) K L hj hL hcL
    (points L y) (c (key L y)) u s r hu hs hus hr hrm

/-- Full primitive tuples giving exactly the indicated free signs. -/
def event (N : ι → ℕ) (J : Finset ι) :=
  univ.filter fun x => pattern (freeSigns (vertical N)) x = J

/-- Orders on one block. -/
abbrev orders (N : ι → ℕ) (J : Finset ι) (i : ↥J) := N i.val

private theorem mem_event (N : ι → ℕ) (J : Finset ι) (x : ∀ i, Point (N i)) :
    x ∈ event N J ↔ ∀ i, x i ∈ freeSigns (vertical N) i ↔ i ∈ J := by
  simp only [event, mem_filter, mem_univ, true_and, Finset.ext_iff, pattern]

private theorem mem_outside (N : ι → ℕ) (x : ∀ i, Point (N i)) :
    x ∈ outside N ↔ ∀ i, x i ∉ freeSigns (vertical N) i := by
  simp only [outside, avoiding, mem_filter, mem_univ, true_and, eq_empty_iff_forall_notMem,
    pattern]

/-- Conditioning only on J gives the Cartesian product of all free
internal points and the retained external sample. -/
def eventEquiv (N : ι → ℕ) (J : Finset ι) :
    Inside (orders N J) × ↥(outside (orders N Jᶜ)) ≃ ↥(event N J) where
  toFun p := ⟨fun i => if hi : i ∈ J then (p.1 ⟨i, hi⟩).val
      else p.2.val ⟨i, mem_compl.mpr hi⟩, by
    apply (mem_event N J _).mpr
    intro i
    by_cases hi : i ∈ J
    · simp only [hi, iff_true]
      exact (p.1 ⟨i, hi⟩).property
    · simp only [hi, iff_false]
      exact (mem_outside _ _).mp p.2.property ⟨i, mem_compl.mpr hi⟩⟩
  invFun x := (fun i => ⟨x.val i.val, ((mem_event N J _).mp x.property i.val).mpr i.property⟩,
    ⟨fun i => x.val i.val, by
      apply (mem_outside _ _).mpr
      intro i hi
      exact (mem_compl.mp i.property) (((mem_event N J _).mp x.property i.val).mp hi)⟩)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · funext i
      apply Subtype.ext
      exact dif_pos i.property
    · apply Subtype.ext
      funext i
      exact dif_neg (mem_compl.mp i.property)
  right_inv x := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · exact dif_pos hi
    · exact dif_neg hi

/-- The observed fraction for a single pair of internal and external tuples. -/
def value (N : ι → ℕ) (σ : ι → Bool) (t : (κ → ℕ) → Circle)
    (L : κ → ℕ) (c : (κ → ℕ) → (∀ i, Point (N i)) → Circle)
    (h z : ℝ) (r : ℕ) (y : Inside L) (x : ∀ i, Point (N i)) : ℝ :=
  if ‖total N σ (t (key L y)) x‖ ≤ h then
    observed L y (c (key L y) x) (min 1 (width (‖total N σ (t (key L y)) x‖ / h) / z)) r
  else 0

/-- Average over the original primitive grid conditioned on J alone. -/
def eventMean (N : ι → ℕ) (J : Finset ι) (σ : ↥Jᶜ → Bool) (t : (↥J → ℕ) → Circle)
    (c : (↥J → ℕ) → (∀ i : ↥Jᶜ, Point (N i.val)) → Circle) (h z : ℝ) (r : ℕ) : ℝ :=
  (∑ q : ↥(event N J), let p := (eventEquiv N J).symm q
    value (orders N Jᶜ) σ t (orders N J) c h z r p.1 p.2.val) / (event N J).card

private theorem average_transport {A B C : Type*} [Fintype A]
    (S : Finset B) (T : Finset C) (e : A × ↥S ≃ ↥T) (f : A → B → ℝ) :
    (∑ q : ↥T, f (e.symm q).1 (e.symm q).2.val) / T.card =
      (∑ y : A, (∑ x ∈ S, f y x) / S.card) / Fintype.card A := by
  rw [← e.sum_comp, ← Fintype.card_coe T, ← Fintype.card_congr e, Fintype.sum_prod_type,
    Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, mul_comm, ← div_div, sum_div]
  simp only [Equiv.symm_apply_apply]
  exact congrArg (fun x : ℝ => x / Fintype.card A)
    (sum_congr rfl fun y _ => congrArg (fun x : ℝ => x / S.card) (sum_coe_sort S (f y)))

theorem eventMean_eq (N : ι → ℕ) (J : Finset ι) (σ : ↥Jᶜ → Bool) (t : (↥J → ℕ) → Circle)
    (c : (↥J → ℕ) → (∀ i : ↥Jᶜ, Point (N i.val)) → Circle) (h z : ℝ) (r : ℕ) :
    eventMean N J σ t c h z r = conditional (orders N Jᶜ) σ t (orders N J) c h z r :=
  average_transport _ _ (eventEquiv N J)
    (value (orders N Jᶜ) σ t (orders N J) c h z r)

/-- Every conditioning event is nonempty when all moduli are at least three. -/
theorem event_nonempty (N : ι → ℕ) (hN : ∀ i, 3 ≤ N i) (J : Finset ι) :
    (event N J).Nonempty := by
  have hf := free_nonempty (orders N J) (fun i => lt_of_lt_of_le (by decide) (hN i.val))
  obtain ⟨x, hx⟩ := card_pos.mp (avoiding_pos (orders N Jᶜ) (fun i => hN i.val))
  let y : Inside (orders N J) := fun i => ⟨(hf i).choose, (hf i).choose_spec⟩
  exact ⟨_, ((eventEquiv N J) (y, ⟨x, hx⟩)).property⟩

/-- Formula (4) uniformly for all central patterns J. Neither the
vertical coordinates on J nor the external inputs are held fixed. -/
theorem eventMean_eventually {δ b : ℝ} (hb : 0 ≤ b) (hb' : 2 * b < δ) :
    ∀ᶠ m : ℕ in Filter.atTop,
    ∀ (I : Type v) [Fintype I] [DecidableEq I] (N : I → ℕ),
      (∀ i, 3 ≤ N i) → Pairwise (fun i j => (N i).Coprime (N j)) →
      ∀ J : Finset I, δ * m ≤ (J.card : ℝ) → δ * m ≤ (Jᶜ.card : ℝ) →
        ∀ (σ : ↥Jᶜ → Bool) (t : (↥J → ℕ) → Circle)
          (c : (↥J → ℕ) → (∀ i : ↥Jᶜ, Point (N i.val)) → Circle)
          (u s : ℝ) (r : ℕ), 0 < u → 0 < s → u * s ≤ 1 / 2 → 0 < r → r ≤ m →
          |eventMean N J σ t c (u * s) (s / u) r -
            (u * s) * ∫ v in (-1 : ℝ)..1, profile (s / u) r v| ≤
            2 * (u * s) * exp (-δ / 128 * (m : ℝ)) +
              (1 + exp (-δ / 128 * (m : ℝ))) * exp (-b * (m : ℝ) * log m) := by
  filter_upwards [conditional_eventually.{v,v} hb hb'] with m hm
  intro I _ _ N hN hc J hj hk σ t c u s r hu hs hus hr hrm
  rw [eventMean_eq]
  refine hm ↥Jᶜ (orders N Jᶜ) ?_ (fun i => hN i.val)
    (hc.comp_of_injective Subtype.val_injective) σ ↥J (orders N J) ?_
    (fun i => le_trans (by decide : 2 ≤ 3) (hN i.val))
    (hc.comp_of_injective Subtype.val_injective) t c u s r hu hs hus hr hrm
  · rwa [Fintype.card_coe]
  · rwa [Fintype.card_coe]

end
end GrossCrossings.Directional.SignFiberVerticalPattern
