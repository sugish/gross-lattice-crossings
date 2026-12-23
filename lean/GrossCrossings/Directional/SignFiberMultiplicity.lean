import GrossCrossings.Directional.SignFiberExperiment
import GrossCrossings.Directional.SignFiberAssembly
import GrossCrossings.Directional.SignFiberCRT

/-!
# Exact multiplicities of single-fiber tuples

The experimental parameter m counts all signs except the fixed one, so
the paper's number of inputs is m+1 and its number of labels is 2^m.
Every key is an actual projected value modulo simultaneous reversal.
We do not choose a preferred sign of a self-opposite value.

The factorial counts ordered distinct hits in a single fiber. Summing
these counts does not count tuples crossing two or more fibers.
-/

namespace GrossCrossings.Directional.SignFiberMultiplicity

open Finset SignFiberExperiment SignFiberCRT SignFiberAssembly
open scoped Classical

noncomputable section

section Abstract

variable {ι α : Type*} {I : Finset ι} {R : Finset α} {j r : ℕ}

/-- The arithmetic identity underlying the multiplicity. A positive order
is needed because the natural exponent r-1 in w is truncated at zero. -/
theorem power_scale (hr : 0 < r) (hR : R.card * 2 ^ j = 2 ^ (I.card - 1)) :
    (R.card : ℝ) * ((2 : ℝ) ^ j) ^ r = M I * w r ^ j := by
  have h : (R.card : ℝ) * (2 : ℝ) ^ j = M I := by
    unfold M
    exact_mod_cast hR
  have he : ((2 : ℝ) ^ j) ^ r = 2 ^ j * w r ^ j := by
    unfold w
    rw [← pow_mul (2 : ℝ) (r - 1) j, Nat.mul_comm (r - 1) j, pow_mul, ← pow_succ',
      Nat.sub_add_cancel hr]
  rw [he, ← mul_assoc, h]

/-- Uniform average over external representatives, with the actual cardinality
in the denominator. No independence or equality of hit probabilities is used. -/
def average (R : Finset α) (n : α → ℕ) (r j : ℕ) : ℝ :=
  (∑ a ∈ R, ((n a).descFactorial r : ℝ) / ((2 : ℝ) ^ j) ^ r) / (R.card : ℝ)

theorem sum_eq_average (n : α → ℕ) (hr : 0 < r)
    (hR : R.card * 2 ^ j = 2 ^ (I.card - 1)) :
    (∑ a ∈ R, ((n a).descFactorial r : ℝ)) = M I * w r ^ j * average R n r j := by
  have hp : 0 < R.card := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, zero_mul] at hR
    exact (by positivity : (0 : ℕ) < 2 ^ (I.card - 1)).ne hR
  have hp' : 0 < (R.card : ℝ) := by exact_mod_cast hp
  rw [← power_scale hr hR, average, ← Finset.sum_div]
  field_simp

/-- In particular one may use this before conditioning on any of the
horizontal or vertical tests. This upper bound includes order zero. -/
theorem sum_le (n : α → ℕ) (r : ℕ)
    (hR : R.card * 2 ^ j = 2 ^ (I.card - 1))
    (hn : ∀ a ∈ R, n a ≤ 2 ^ j) :
    (∑ a ∈ R, ((n a).descFactorial r : ℝ)) ≤ M I * w r ^ j := by
  calc
    _ ≤ ∑ _a ∈ R, ((2 : ℝ) ^ j) ^ r := by
      apply Finset.sum_le_sum
      intro a ha
      exact_mod_cast ((n a).descFactorial_le_pow r).trans (Nat.pow_le_pow_left (hn a ha) r)
    _ = (R.card : ℝ) * ((2 : ℝ) ^ j) ^ r := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      cases r with
      | zero =>
        have hh : R.card ≤ 2 ^ (I.card - 1) := by
          rw [← hR]
          exact Nat.le_mul_of_pos_right _ (by positivity)
        simpa [M, w] using (show (R.card : ℝ) ≤ 2 ^ (I.card - 1) by exact_mod_cast hh)
      | succ r => exact (power_scale (Nat.succ_pos r) hR).le

/-- Version for any external indexing set with the representative count
in the paper's notation. -/
theorem sum_eq_of_count (n : α → ℕ) (hr : 0 < r) (hj : j < I.card)
    (hR : R.card = 2 ^ (I.card - j - 1)) :
    (∑ a ∈ R, ((n a).descFactorial r : ℝ)) = M I * w r ^ j * average R n r j := by
  apply sum_eq_average n hr
  rw [hR, ← pow_add, show I.card - j - 1 + j = I.card - 1 by omega]

end Abstract

variable {G : Type*} [AddCommGroup G] {m : ℕ} {t : G} {b : Fin (m+1) → G}

/-- A key is a projected value with its opposite. -/
def key (t : G) (b : Fin (m+1) → G) (σ : Row m) : Finset G :=
  {vertical t b σ, -vertical t b σ}

theorem key_eq_iff (t : G) (b : Fin (m+1) → G) (σ ρ : Row m) :
    key t b σ = key t b ρ ↔ SameFiber t b σ ρ := by
  constructor
  · intro h
    have hm : vertical t b σ ∈ key t b ρ := by rw [← h]; simp [key]
    simpa [key, SameFiber] using hm
  · rintro (he | he)
    · rw [key, key, he]
    · rw [key, key, he, neg_neg, pair_comm]

/-- Each distinct external choice occurs once, even if the coordinate
used to normalize all sign rows is itself invisible. -/
def representatives (t : G) (b : Fin (m+1) → G) : Finset (Finset G) :=
  (labels m).image (key t b)

def fiber (t : G) (b : Fin (m+1) → G) (k : Finset G) : Finset (Row m) :=
  (labels m).filter (fun σ => key t b σ = k)

theorem fiber_card (t : G) (b : Fin (m+1) → G) (ρ : Row m) :
    (fiber t b (key t b ρ)).card =
      Nat.card {σ // SameFiber t b σ ρ ∧ σ 0 = true} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext σ
  simp [fiber, labels, key_eq_iff, and_comm]

theorem partition_size (t : G) (b : Fin (m+1) → G) :
    (∑ k ∈ representatives t b, (fiber t b k).card) = 2 ^ m := by
  rw [← card_labels]
  exact (Finset.card_eq_sum_card_fiberwise (f := key t b)
    (s := labels m) (t := representatives t b) (fun _ h => mem_image_of_mem _ h)).symm

theorem all_free_iff (b : Fin (m+1) → G) :
    invisible b = m + 1 ↔ ∀ i, (2 : ℕ) • b i = 0 := by
  rw [invisible, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h := Finset.card_filter_eq_iff (s := (univ : Finset (Fin (m+1))))
    (p := fun i => (2 : ℕ) • b i = 0)
  simpa only [card_univ, Fintype.card_fin, mem_univ, forall_const] using h

theorem invisible_bound (b : Fin (m+1) → G) : invisible b ≤ m + 1 := by
  rw [invisible, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa only [card_univ, Fintype.card_fin] using
    (Finset.card_filter_le (univ : Finset (Fin (m+1))) (fun i => (2 : ℕ) • b i = 0))

/-- The all-free case loses one of the free coordinates to global reversal. -/
def width (b : Fin (m+1) → G) : ℕ := min m (invisible b)

/-- The parent statistic M is computed using all m+1 original inputs. -/
abbrev inputs (m : ℕ) := (univ : Finset (Fin (m+1)))

variable {N : Fin (m+1) → ℕ}

theorem size_of_mem (ht : (2 : ℕ) • t = 0)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (hb : ∀ i, N i • b i = 0)
    {k : Finset G} (hk : k ∈ representatives t b) :
    (fiber t b k).card = 2 ^ width b := by
  obtain ⟨ρ, _, rfl⟩ := mem_image.mp hk
  rw [fiber_card, width]
  by_cases h : invisible b = m + 1
  · rw [normalized_card_of_invisible t ht b ((all_free_iff b).mp h), h,
      Fintype.card_fin, Nat.add_sub_cancel, min_eq_left (Nat.le_succ m)]
  · have hv := not_forall.mp (mt (all_free_iff b).mpr h)
    have hl := Nat.le_of_lt_succ (lt_of_le_of_ne (invisible_bound b) h)
    rw [normalized_card_of_visible t ht b N hc hb hv, min_eq_right hl]

theorem size_product (ht : (2 : ℕ) • t = 0)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (hb : ∀ i, N i • b i = 0) :
    (representatives t b).card * 2 ^ width b = 2 ^ m := by
  rw [← partition_size t b, ← smul_eq_mul, ← sum_const]
  exact Finset.sum_congr rfl fun _ hk => (size_of_mem ht hc hb hk).symm

theorem representative_count (ht : (2 : ℕ) • t = 0)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (hb : ∀ i, N i • b i = 0) :
    (representatives t b).card = 2 ^ (m - invisible b) := by
  apply Nat.mul_right_cancel (show 0 < (2 : ℕ) ^ width b by positivity)
  rw [size_product ht hc hb, ← pow_add, show m - invisible b + width b = m by
    unfold width
    omega]

section Experiment

variable {Ω : Type*} [MeasurableSpace Ω] (E : Sample Ω m) (x : Ω)

/-- Number of passing labels in the given actual projected fiber. -/
def hits (t : G) (b : Fin (m+1) → G) (k : Finset G) : ℕ :=
  ((fiber t b k).filter (fun σ => pass E σ x)).card

theorem hits_sum (t : G) (b : Fin (m+1) → G) :
    (∑ k ∈ representatives t b, hits E x t b k) = Y E x := by
  have h := Finset.sum_fiberwise_of_maps_to (g := key t b) (s := labels m)
    (t := representatives t b) (fun _ h => mem_image_of_mem _ h)
    (fun σ => if pass E σ x then (1 : ℕ) else 0)
  simpa only [hits, fiber, Y, card_filter (fun σ => pass E σ x)] using h

/-- The number of ordered distinct r-tuples lying in one fiber. -/
def single (t : G) (b : Fin (m+1) → G) (r : ℕ) : ℝ :=
  ∑ k ∈ representatives t b, ((hits E x t b k).descFactorial r : ℝ)

theorem hits_bound (ht : (2 : ℕ) • t = 0)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (hb : ∀ i, N i • b i = 0)
    {k : Finset G} (hk : k ∈ representatives t b) :
    hits E x t b k ≤ 2 ^ width b := by
  rw [← size_of_mem ht hc hb hk]
  exact card_filter_le _ _

/-- Exact normalization using the effective width, including the full set. -/
theorem single_eq_average (ht : (2 : ℕ) • t = 0)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (hb : ∀ i, N i • b i = 0)
    {r : ℕ} (hr : 0 < r) :
    single E x t b r =
      M (inputs m) * w r ^ width b * average (representatives t b) (hits E x t b) r (width b) :=
  sum_eq_average _ hr (by simpa [inputs] using size_product ht hc hb)

/-- With a visible coordinate the width is exactly j. The representative
count is 2^(m-j) in experiment notation or 2^(number of inputs - j - 1). -/
theorem visible (ht : (2 : ℕ) • t = 0)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (hb : ∀ i, N i • b i = 0)
    (hv : invisible b < m + 1) {r : ℕ} (hr : 0 < r) :
    (representatives t b).card = 2 ^ ((inputs m).card - invisible b - 1) ∧
    (∀ k ∈ representatives t b, (fiber t b k).card = 2 ^ invisible b) ∧
    single E x t b r = M (inputs m) * w r ^ invisible b *
      average (representatives t b) (hits E x t b) r (invisible b) := by
  have he : width b = invisible b := min_eq_right (Nat.le_of_lt_succ hv)
  refine ⟨?_, fun k hk => ?_, ?_⟩
  · rw [representative_count ht hc hb, inputs, card_univ, Fintype.card_fin,
      show m + 1 - invisible b - 1 = m - invisible b by omega]
  · rw [size_of_mem ht hc hb hk, he]
  · rw [single_eq_average E x ht hc hb hr, he]

private theorem widen {i j : ℕ} (hi : i ≤ j) (r : ℕ) :
    M (inputs m) * w r ^ i ≤ M (inputs m) * w r ^ j := by
  apply mul_le_mul_of_nonneg_left _ (by unfold M; positivity)
  exact pow_le_pow_right₀ (by unfold w; exact one_le_pow₀ (by norm_num)) hi

/-- Both regimes have the same envelope M w^j. -/
theorem single_le (ht : (2 : ℕ) • t = 0)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (hb : ∀ i, N i • b i = 0)
    (r : ℕ) : single E x t b r ≤ M (inputs m) * w r ^ invisible b := by
  refine le_trans ?_ (widen (m := m) (show width b ≤ invisible b from min_le_right _ _) r)
  exact sum_le _ r (by simpa [inputs] using size_product ht hc hb)
    (fun _ hk => hits_bound E x ht hc hb hk)

/-- The all-free case needs no coprimality hypothesis. -/
theorem all_free_count (ht : (2 : ℕ) • t = 0) (ha : ∀ i, (2 : ℕ) • b i = 0) :
    (representatives t b).card = 1 := by
  apply Nat.mul_right_cancel (show 0 < (2 : ℕ) ^ m by positivity)
  rw [one_mul, ← partition_size t b, ← smul_eq_mul, ← sum_const]
  refine Finset.sum_congr rfl ?_
  intro k hk
  obtain ⟨ρ, _, rfl⟩ := mem_image.mp hk
  rw [fiber_card, normalized_card_of_invisible t ht b ha, Fintype.card_fin,
    Nat.add_sub_cancel]
  exact partition_size t b

/-- In the single all-free fiber the statistic is the experimental
falling factorial itself, including order zero. -/
theorem all_free_eq (ht : (2 : ℕ) • t = 0) (ha : ∀ i, (2 : ℕ) • b i = 0)
    (r : ℕ) : single E x t b r = SignFiberGridMoment.weight (Y E) r x := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (all_free_count ht ha)
  have hy := hits_sum E x t b
  rw [hk, sum_singleton] at hy
  rw [single, hk, sum_singleton, hy]
  rfl

/-- The bound starts from the actual hit count. Global reversal even
saves a factor w compared to the envelope used in the paper. -/
theorem experiment_le (r : ℕ) :
    SignFiberGridMoment.weight (Y E) r x ≤ M (inputs m) * w r ^ m := by
  have hh := sum_le (I := inputs m) (R := ({()} : Finset Unit)) (j := m)
    (fun _ => Y E x) r (by simp [inputs]) (fun _ _ => Y_le E x)
  simpa only [sum_singleton, SignFiberGridMoment.weight] using hh

theorem all_free_le (ht : (2 : ℕ) • t = 0) (ha : ∀ i, (2 : ℕ) • b i = 0)
    (r : ℕ) : single E x t b r ≤ M (inputs m) * w r ^ invisible b := by
  rw [all_free_eq E x ht ha, (all_free_iff b).mpr ha]
  exact (experiment_le E x r).trans (widen (Nat.le_succ m) r)

end Experiment

end
end GrossCrossings.Directional.SignFiberMultiplicity
