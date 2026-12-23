import GrossCrossings.Directional.SignFiberDyadicCRT
import GrossCrossings.Directional.SignFiberPins

/-!
# Controlling the number of external rows passing the vertical test

The sum of the single-row tail probabilities approximates the tail of
the total number of hits. The error is at most the expected number of
unordered pairs passing the vertical test. The final bound follows
by summing the two-row CRT estimate over the actual pinned row set.
-/

namespace GrossCrossings.Directional.SignFiberDyadicOverlap

open Finset SignFiberGrid SignFiberIndependence SignFiberVerticalSieve
  SignFiberDyadicCRT SignFiberPins
open scoped Classical
noncomputable section

variable {α Ω : Type*}

/-- The ordered pair count is twice the unordered count, including
the empty and singleton cases. -/
theorem twice (R : Finset α) : (R.offDiag.card : ℝ) = 2 * (R.card.choose 2 : ℝ) := by
  have h : R.offDiag.card = 2 * R.card.choose 2 := by
    rw [offDiag_card]
    change R.card * R.card - R.card = Nat.factorial 2 * R.card.choose 2
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_succ,
      Nat.descFactorial_one, Nat.sub_mul, one_mul]
  exact_mod_cast h

/-- Pointwise comparison at an inclusive threshold. A row may contribute
any number of hits, subject only to vertical necessity. -/
theorem pointwise (R : Finset α) (P : α → Prop) (f : α → ℕ)
    (hf : ∀ a ∈ R, f a ≠ 0 → P a) {n : ℕ} (hn : 0 < n) :
    |(if n ≤ ∑ a ∈ R, f a then (1:ℝ) else 0) -
        ((R.filter fun a => n ≤ f a).card : ℝ)| ≤
      ((R.filter P).card.choose 2 : ℝ) := by
  let U := R.filter P
  let V := R.filter fun a => n ≤ f a
  have hsub : V ⊆ U := fun a ha => by
    obtain ⟨ha, h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha, hf a ha (by omega)⟩
  change |(if n ≤ ∑ a ∈ R, f a then (1:ℝ) else 0) - (V.card : ℝ)| ≤
    (U.card.choose 2 : ℝ)
  split_ifs with h
  · by_cases hz : V.card = 0
    · have hl : 2 ≤ U.card := by
        by_contra! hh
        have hv : ∀ a ∈ R, ¬ n ≤ f a := card_filter_eq_zero_iff.mp hz
        rw [← sum_filter_of_ne hf] at h
        rcases U.eq_empty_or_nonempty with he | ⟨a,ha⟩
        · change n ≤ ∑ a ∈ U, f a at h
          rw [he, sum_empty] at h
          omega
        · have he : ∑ b ∈ U, f b = f a :=
            sum_eq_single_of_mem a ha fun b hb hne =>
              False.elim (hne (card_le_one.mp (by omega : U.card ≤ 1) b hb a ha))
          exact hv a (mem_filter.mp ha).1 (h.trans_eq he)
      rw [hz, Nat.cast_zero, sub_zero, abs_one]
      have hb := Nat.choose_le_choose 2 hl
      exact_mod_cast (show 1 ≤ U.card.choose 2 from hb)
    · have h1 : (1 : ℝ) ≤ V.card := by exact_mod_cast (show 1 ≤ V.card by omega)
      have h2 : (V.card : ℝ) ≤ U.card := Nat.cast_le.mpr (card_le_card hsub)
      rw [abs_of_nonpos (sub_nonpos.mpr h1), Nat.cast_choose_two]
      nlinarith [show 0 ≤ ((U.card : ℝ)-1)*((U.card : ℝ)-2) by
        rcases le_or_gt U.card 1 with hu | hu
        · have hle : (U.card : ℝ) ≤ 1 := by exact_mod_cast hu
          nlinarith
        · have hge : 2 ≤ (U.card : ℝ) := by exact_mod_cast (show 2 ≤ U.card by omega)
          nlinarith]
  · have hz : V.card = 0 := by
      apply card_filter_eq_zero_iff.mpr
      exact fun a ha hh => h (hh.trans (single_le_sum (fun i _ => Nat.zero_le (f i)) ha))
    simp [hz]

/-- Double counting over the finite input space. -/
theorem pair_mean (R : Finset α) (S : Finset Ω) (P : Ω → α → Prop) :
    2 * ((∑ x ∈ S, ((R.filter (P x)).card.choose 2 : ℝ)) / S.card) =
      ∑ p ∈ R.offDiag, freq S (fun x => P x p.1 ∧ P x p.2) := by
  have h (x : Ω) : (R.filter (P x)).offDiag =
      R.offDiag.filter (fun p => P x p.1 ∧ P x p.2) := by
    ext p
    simp only [mem_filter, mem_offDiag]
    tauto
  rw [← mul_div_assoc, mul_sum]
  simp_rw [← twice, h, ← sum_boole]
  rw [sum_comm, sum_div]
  simp only [freq, sum_boole]

/-- Averaging the pointwise comparison costs one unordered pair count.
This allows arbitrary dependence among all the row hit counts. -/
theorem compare_mean (R : Finset α) (S : Finset Ω) (P : Ω → α → Prop)
    (f : Ω → α → ℕ) (hf : ∀ x ∈ S, ∀ a ∈ R, f x a ≠ 0 → P x a)
    {n : ℕ} (hn : 0 < n) :
    |freq S (fun x => n ≤ ∑ a ∈ R, f x a) -
      ∑ a ∈ R, freq S (fun x => n ≤ f x a)| ≤
      (∑ x ∈ S, ((R.filter (P x)).card.choose 2 : ℝ)) / S.card := by
  have he : (∑ a ∈ R, freq S (fun x => n ≤ f x a)) =
      (∑ x ∈ S, ((R.filter fun a => n ≤ f x a).card : ℝ)) / S.card := by
    unfold freq
    simp_rw [← sum_boole]
    rw [← sum_div, sum_comm]
  rw [he, freq, ← sum_boole, ← sub_div, ← sum_sub_distrib, abs_div,
    abs_of_nonneg (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
  exact div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx =>
      pointwise R (P x) (f x) (hf x hx) hn)) (by positivity)

/-- Sum a uniform pair bound, keeping the unordered factor exactly. -/
theorem pair_mean_le (R : Finset α) (S : Finset Ω) (P : Ω → α → Prop)
    (B : ℝ) (hB : ∀ a ∈ R, ∀ b ∈ R, a ≠ b →
      freq S (fun x => P x a ∧ P x b) ≤ B) :
    (∑ x ∈ S, ((R.filter (P x)).card.choose 2 : ℝ)) / S.card ≤
      (R.card.choose 2 : ℝ) * B := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  rw [pair_mean, ← mul_assoc, ← twice, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp hp
  exact hB p.1 h₁ p.2 h₂ hne

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ι → ℕ)
  (hc : Pairwise (fun i j => (N i).Coprime (N j)))
  (ho : ∀ i, (N i).Coprime 2) (hprime : ∀ i, (N i).Prime)
  (o : ι) (t : AddCircle (1 : ℝ)) (ht : (2 : ℕ) • t = 0)
  {v : ℝ} (hv : 0 ≤ v)

/-- The single-row vertical test, with the boundary included. -/
def passes (t : AddCircle (1 : ℝ)) (v : ℝ) (x : ∀ i, Point (N i)) (σ : ι → Bool) : Prop :=
  ‖SignFiberCRT.vertical t (fun i => ordinate (x i)) σ‖ ≤ v

include hc ho hprime ht hv in
/-- The expected number of pairs at a fixed shape, restricted to the
conditional space of visible external inputs. -/
theorem overlap_bound :
    (∑ x ∈ avoiding (freeSigns (vertical N)),
        (((pins o).filter (passes N t v x)).card.choose 2 : ℝ)) /
      (avoiding (freeSigns (vertical N))).card ≤
      ((pins o).card.choose 2 : ℝ) * (16 * v^2 * (Fintype.card ι + (1 : ℝ))) := by
  apply pair_mean_le (pins o) _ (passes N t v)
  intro σ hσ τ hτ hne
  have hi := (mem_filter.mp hσ).2.trans (mem_filter.mp hτ).2.symm
  refine le_trans ?_ (probability_le N hc ho hprime σ τ o hi hne t ht hv)
  apply le_of_eq
  unfold freq
  congr 2
  apply congrArg Finset.card
  apply filter_congr
  intro x _
  exact Iff.rfl

include hc ho hprime ht hv in
/-- A tail approximation by a finite sum over pinned rows, for every
positive integer threshold and arbitrary nonnegative row counts. -/
theorem tail_bound (f : (∀ i, Point (N i)) → (ι → Bool) → ℕ)
    (hf : ∀ x ∈ avoiding (freeSigns (vertical N)), ∀ σ ∈ pins o,
      f x σ ≠ 0 → passes N t v x σ) {n : ℕ} (hn : 0 < n) :
    |freq (avoiding (freeSigns (vertical N))) (fun x => n ≤ ∑ σ ∈ pins o, f x σ) -
      ∑ σ ∈ pins o, freq (avoiding (freeSigns (vertical N))) (fun x => n ≤ f x σ)| ≤
      ((pins o).card.choose 2 : ℝ) * (16 * v^2 * (Fintype.card ι + (1 : ℝ))) := by
  exact (compare_mean (pins o) _ (passes N t v) f hf hn).trans
    (overlap_bound N hc ho hprime o t ht hv)

end

end GrossCrossings.Directional.SignFiberDyadicOverlap
