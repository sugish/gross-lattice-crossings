import GrossCrossings.Directional.SignFiberGrid
import GrossCrossings.Directional.SignFiberVertical
import Mathlib.Data.Nat.Choose.Sum

/-!
# Excluding all free signs by finite inclusion-exclusion

For each subset F, force the indicated signs to be free and leave all
others unrestricted. A discrepancy bound for those experiments is the
input. Counting on the full Cartesian product gives inclusion-exclusion
and the normalization for the experiment with no free signs.
-/

namespace GrossCrossings.Directional.SignFiberVerticalSieve

open Finset Real SignFiberIndependence
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]

/-- The larger event imposes no conditions outside F. -/
def forced (E : ∀ i, Finset (Ω i)) (F : Finset ι) : Finset (∀ i, Ω i) :=
  univ.filter fun x => F ⊆ pattern E x

/-- None of the local events occurs. -/
def avoiding (E : ∀ i, Finset (Ω i)) : Finset (∀ i, Ω i) :=
  univ.filter fun x => pattern E x = ∅

/-- Conditional probability on a finite set of inputs. -/
def freq {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] : ℝ :=
  ((S.filter P).card : ℝ) / S.card

omit [Fintype ι] in
private theorem sign_sum (s : Finset ι) :
    (∑ F ∈ s.powerset, (-1 : ℝ) ^ F.card) = if s = ∅ then 1 else 0 := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (sum_powerset_neg_one_pow_card (x := s))
  push_cast at h
  exact h

/-- The signed identity holds even for test functions coupling all coordinates. -/
theorem inclusion_exclusion (E : ∀ i, Finset (Ω i)) (f : (∀ i, Ω i) → ℝ) :
    (∑ x ∈ avoiding E, f x) =
      ∑ F ∈ (univ : Finset ι).powerset, (-1 : ℝ) ^ F.card * ∑ x ∈ forced E F, f x := by
  simp only [avoiding, forced, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have he : (univ.powerset.filter fun F => F ⊆ pattern E x) = (pattern E x).powerset := by
    ext F
    simp [mem_powerset]
  simp only [mul_ite, mul_zero]
  rw [← sum_filter, he, ← sum_mul, sign_sum, ite_mul, one_mul, zero_mul]

/-- The product in the vertical discrepancy estimate. -/
theorem error_product {κ : Type*} (I : Finset κ) (α : κ → ℝ) (N : κ → ℕ) :
    (∑ F ∈ I.powerset, ∏ i ∈ F, α i * √(N i : ℝ)) =
      ∏ i ∈ I, (1 + α i * √(N i : ℝ)) :=
  (prod_one_add I).symm

variable [∀ i, Nonempty (Ω i)]

theorem forced_probability (E : ∀ i, Finset (Ω i)) (F : Finset ι) :
    ((forced E F).card : ℝ) / Fintype.card (∀ i, Ω i) = ∏ i ∈ F, alpha E i := by
  let s (i : ι) := if i ∈ F then E i else univ
  have he : forced E F = Fintype.piFinset s := by
    ext x
    rw [forced, mem_filter, and_iff_right (mem_univ _), Fintype.mem_piFinset]
    constructor
    · intro hx i
      by_cases hi : i ∈ F
      · simpa only [s, if_pos hi] using (mem_filter.mp (hx hi)).2
      · simp [s, hi]
    · intro hx i hi
      exact mem_filter.mpr ⟨mem_univ i, by simpa only [s, if_pos hi] using hx i⟩
  rw [he, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod,
    ← prod_div_distrib, ← Fintype.prod_ite_mem F (alpha E)]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ F
  · simp [s, hi, alpha]
  · simp [s, hi]

theorem avoiding_probability (E : ∀ i, Finset (Ω i)) :
    ((avoiding E).card : ℝ) / Fintype.card (∀ i, Ω i) = ∏ i, (1 - alpha E i) := by
  simpa [SignFiberTilt.mass, avoiding] using
    pattern_probability E ∅

private theorem centered {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] (v : ℝ) :
    (∑ x ∈ S, ((if P x then (1 : ℝ) else 0) - v)) =
      (S.card : ℝ) * (freq S P - v) := by
  rcases S.eq_empty_or_nonempty with he | he
  · subst S
    simp
  have hp : (S.card : ℝ) ≠ 0 := by exact_mod_cast he.card_pos.ne'
  rw [sum_sub_distrib, ← sum_filter, freq, mul_sub, mul_div_cancel₀ _ hp]
  simp

/-- Centering before inclusion-exclusion avoids an extra error from the main term. -/
theorem centered_identity (E : ∀ i, Finset (Ω i)) (P : (∀ i, Ω i) → Prop)
    [DecidablePred P] (v : ℝ) :
    (∏ i, (1 - alpha E i)) * (freq (avoiding E) P - v) =
      ∑ F ∈ (univ : Finset ι).powerset, (-1 : ℝ) ^ F.card *
        (∏ i ∈ F, alpha E i) * (freq (forced E F) P - v) := by
  have he := inclusion_exclusion E (fun x => (if P x then (1 : ℝ) else 0) - v)
  simp only [centered] at he
  rw [← avoiding_probability E, div_mul_eq_mul_div, he, sum_div]
  apply sum_congr rfl
  intro F _
  rw [← forced_probability E F]
  ring

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (Ω i)] in
private theorem alpha_nonneg (E : ∀ i, Finset (Ω i)) (i : ι) : 0 ≤ alpha E i := by
  unfold alpha
  positivity

/-- The product of square roots contributed by F equals the ratio of the
full square root to that of the unrestricted complementary inputs. -/
theorem subset_identity (N : ι → ℕ) (hN : ∀ i, 0 < N i) (α : ι → ℝ) (F : Finset ι) :
    (∏ i ∈ F, α i) * (4 / √((∏ i ∈ Fᶜ, N i : ℕ) : ℝ)) =
      (4 / √((∏ i, N i : ℕ) : ℝ)) * ∏ i ∈ F, α i * √(N i : ℝ) := by
  rw [← prod_mul_prod_compl F N, Nat.cast_mul, Real.sqrt_mul (by positivity),
    prod_mul_distrib, ← Real.sqrt_prod F (fun i _ => Nat.cast_nonneg (N i)), ← Nat.cast_prod]
  have hpos : 0 < ∏ i ∈ F, N i := prod_pos fun i _ => hN i
  have hpos' : 0 < ∏ i ∈ Fᶜ, N i := prod_pos fun i _ => hN i
  field_simp

/-- The price of removing one type of free sign is at most three. -/
theorem factor_le_three {x n : ℝ} (hn : 0 < n) (hx : 0 ≤ x)
    (h₁ : x ≤ 1 / 3) (h₂ : x ≤ 2 / n) :
    (1 + x * √n) / (1 - x) ≤ 3 := by
  have hs : x * √n ≤ 1 := by
    apply (sq_le_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow, Real.sq_sqrt hn.le]
    nlinarith only [h₁, mul_le_mul_of_nonneg_left ((le_div_iff₀ hn).mp h₂) hx]
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The CRT input is only needed when the indices outside F are unrestricted.
The other indices are forced to be free but their values are not prescribed. -/
def PartialBounds (E : ∀ i, Finset (Ω i)) (P : (∀ i, Ω i) → Prop)
    [DecidablePred P] (N : ι → ℕ) (v : ℝ) : Prop :=
  ∀ F : Finset ι, |freq (forced E F) P - v| ≤ 4 / √((∏ i ∈ Fᶜ, N i : ℕ) : ℝ)

/-- The full inclusion-exclusion estimate, retaining the individual local costs. -/
theorem product_bound (E : ∀ i, Finset (Ω i)) (P : (∀ i, Ω i) → Prop)
    [DecidablePred P] (N : ι → ℕ) (hN : ∀ i, 0 < N i)
    (hα : ∀ i, alpha E i < 1) {v : ℝ} (h : PartialBounds E P N v) :
    |freq (avoiding E) P - v| ≤ (4 / √((∏ i, N i : ℕ) : ℝ)) *
      ∏ i, ((1 + alpha E i * √(N i : ℝ)) / (1 - alpha E i)) := by
  have hpos : 0 < ∏ i, (1 - alpha E i) := prod_pos fun i _ => sub_pos.mpr (hα i)
  rw [prod_div_distrib, ← mul_div_assoc, le_div_iff₀ hpos, mul_comm, ← abs_of_pos hpos,
    ← abs_mul, centered_identity, ← error_product _ (alpha E) N, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun F _ => ?_)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (prod_nonneg fun i _ => alpha_nonneg E i), ← subset_identity N hN]
  exact mul_le_mul_of_nonneg_left (h F) (prod_nonneg fun i _ => alpha_nonneg E i)

/-- Uniform estimate with explicit constants. The formula also covers no inputs. -/
theorem sieve_bound (E : ∀ i, Finset (Ω i)) (P : (∀ i, Ω i) → Prop)
    [DecidablePred P] (N : ι → ℕ) (hN : ∀ i, 0 < N i)
    (hα : ∀ i, alpha E i ≤ 1 / 3 ∧ alpha E i ≤ 2 / (N i : ℝ))
    {v : ℝ} (h : PartialBounds E P N v) :
    |freq (avoiding E) P - v| ≤ 4 * 3 ^ Fintype.card ι / √((∏ i, N i : ℕ) : ℝ) := by
  have hα' (i : ι) : alpha E i < 1 := (hα i).1.trans_lt (by norm_num)
  refine (product_bound E P N hN hα' h).trans ?_
  rw [mul_div_right_comm, ← card_univ, ← prod_const]
  refine mul_le_mul_of_nonneg_left (prod_le_prod ?_ ?_) (by positivity)
  · intro i _
    exact div_nonneg (add_nonneg zero_le_one
      (mul_nonneg (alpha_nonneg E i) (Real.sqrt_nonneg _))) (sub_nonneg.mpr (hα' i).le)
  · intro i _
    exact factor_le_three (Nat.cast_pos.mpr (hN i)) (alpha_nonneg E i) (hα i).1 (hα i).2

open SignFiberGrid

/-- The surviving sample consists of the primitive inputs with every 2b nonzero. -/
theorem avoiding_iff (N : ι → ℕ) (hN : ∀ i, 0 < N i) (x : ∀ i, Point (N i)) :
    x ∈ avoiding (freeSigns (vertical N)) ↔ ∀ i, ¬ N i ∣ 2 * (x i).val.2 := by
  simp only [avoiding, mem_filter, mem_univ, true_and, eq_empty_iff_forall_notMem,
    pattern, freeSigns]
  refine forall_congr' fun i => not_congr ?_
  exact multiple_zero (hN i) (x i) 2

theorem avoiding_pos (N : ι → ℕ) (hN : ∀ i, 3 ≤ N i) :
    0 < (avoiding (freeSigns (vertical N))).card := by
  have hp (j : ι) : 0 < N j := by have := hN j; omega
  have hx (i : ι) : ∃ x : Point (N i), ¬ N i ∣ 2 * x.val.2 := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (SignFiberVertical.retained_pos (hN i))
    exact ⟨⟨x, (mem_filter.mp hx).1⟩, (mem_filter.mp hx).2⟩
  choose x hx using hx
  exact Finset.card_pos.mpr ⟨x, (avoiding_iff N hp x).mpr hx⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem primitive_bounds (N : ι → ℕ) (hN : ∀ i, 3 ≤ N i) (i : ι) :
    alpha (freeSigns (vertical N)) i ≤ 1 / 3 ∧
    alpha (freeSigns (vertical N)) i ≤ 2 / (N i : ℝ) := by
  have hp (j : ι) : 0 < N j := by have := hN j; omega
  rw [alpha, count_free N hp, Fintype.card_coe]
  exact SignFiberVertical.free_bounds (hN i)

/-- A conditional arc bound for simultaneous exclusions in the actual grid.
The remaining hypothesis concerns the partial events before exclusion. -/
theorem vertical_bound (N : ι → ℕ) (hN : ∀ i, 3 ≤ N i)
    (P : (∀ i, Point (N i)) → Prop) [DecidablePred P] {v : ℝ}
    (h : PartialBounds (freeSigns (vertical N)) P N v) :
    |freq (avoiding (freeSigns (vertical N))) P - v| ≤
      4 * 3 ^ Fintype.card ι / √((∏ i, N i : ℕ) : ℝ) := by
  have hp (j : ι) : 0 < N j := by have := hN j; omega
  let inst : ∀ i, Nonempty (Point (N i)) := fun i => point_nonempty (hp i)
  exact sieve_bound _ P N hp (primitive_bounds N hN) h

theorem vertical_exponential [Nonempty ι] (N : ι → ℕ) (hN : ∀ i, 3 ≤ N i)
    (P : (∀ i, Point (N i)) → Prop) [DecidablePred P] {v : ℝ}
    (h : PartialBounds (freeSigns (vertical N)) P N v) :
    |freq (avoiding (freeSigns (vertical N))) P - v| ≤
      12 ^ Fintype.card ι / √((∏ i, N i : ℕ) : ℝ) := by
  refine (vertical_bound N hN P h).trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  rw [show (12 : ℝ) = 4 * 3 by norm_num, mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) Fintype.card_pos.ne')
    (by positivity)

end
end GrossCrossings.Directional.SignFiberVerticalSieve
