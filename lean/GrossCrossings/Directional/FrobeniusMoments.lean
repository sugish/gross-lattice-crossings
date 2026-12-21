import GrossCrossings.Directional.FrobeniusWitness

/-!
# Critical moments by finite geometric layers

Geometric summation precedes the supremum. The upper and lower estimates
use the actual uniform sample and strict-tail function. A separate
pointwise inequality is useful when only part of a box is retained.
-/

open Finset
open GrossCrossings.Directional.FrobeniusWitness

namespace GrossCrossings.Directional.FrobeniusMoments

variable {b x : ℝ}

/-- The finite geometric approximation to `x^n`, with a strict threshold.
Equality with a grid point excludes that point's contribution. -/
noncomputable def layers (n N : ℕ) (b x : ℝ) : ℝ :=
  1 + (b ^ n - 1) * ∑ j ∈ range N, if b ^ j < x then (b ^ j) ^ n else 0

private theorem layers_step (n N : ℕ) (b x : ℝ) :
    layers n (N + 1) b x =
      layers n N b x + (b ^ n - 1) * (if b ^ N < x then (b ^ N) ^ n else 0) := by
  simp only [layers, sum_range_succ, mul_add, add_assoc]

/-- Truncated comparison, requiring no upper bound on the sample. -/
theorem layers_bounds (n N : ℕ) (hb : 1 ≤ b) (hx : 1 ≤ x) :
    min (x ^ n) ((b ^ N) ^ n) ≤ layers n N b x ∧
    layers n N b x ≤ (b ^ N) ^ n ∧ layers n N b x ≤ b ^ n * x ^ n := by
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  induction N with
  | zero =>
    have h : 1 ≤ b ^ n * x ^ n :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) (one_le_pow₀ hx)
    simpa only [pow_zero, one_pow, layers, range_zero, sum_empty, mul_zero, add_zero,
      le_refl, true_and] using And.intro (min_le_right (x ^ n) (1 : ℝ)) h
  | succ N ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    rw [layers_step]
    by_cases h : b ^ N < x
    · have hle := pow_le_pow_left₀ (pow_nonneg hb₀ N) h.le n
      rw [min_eq_right hle] at h₁
      have he : layers n N b x = (b ^ N) ^ n := le_antisymm h₂ h₁
      rw [if_pos h, he, pow_succ, mul_pow]
      have hh : (b ^ N) ^ n + (b ^ n - 1) * (b ^ N) ^ n = (b ^ N) ^ n * b ^ n := by ring
      rw [hh]
      refine ⟨min_le_right _ _, le_rfl, ?_⟩
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hle (pow_nonneg hb₀ n)
    · have hle := pow_le_pow_left₀ hx₀ (not_lt.mp h) n
      have hstep := pow_le_pow_left₀ (pow_nonneg hb₀ N)
        (pow_le_pow_right₀ hb (Nat.le_succ N)) n
      rw [min_eq_left hle] at h₁
      rw [if_neg h, mul_zero, add_zero]
      exact ⟨(min_le_left _ _).trans h₁, h₂.trans hstep, h₃⟩

/-- Once the terminal threshold covers `x`, no truncation remains. -/
theorem pointwise (n N : ℕ) (hb : 1 ≤ b) (hx : 1 ≤ x) (hcut : x ≤ b ^ N) :
    x ^ n ≤ layers n N b x ∧ layers n N b x ≤ b ^ n * x ^ n := by
  obtain ⟨h₁, _, h₂⟩ := layers_bounds n N hb hx
  rw [min_eq_left (pow_le_pow_left₀ (zero_le_one.trans hx) hcut n)] at h₁
  exact ⟨h₁, h₂⟩

/-- Exchange grid and sample sums exactly for any finite subfamily.
There is no regularity or zero-mass hypothesis at grid boundaries. -/
theorem sum_layers {α : Type*} (S : Finset α) (X : α → ℝ) (n N : ℕ) (b : ℝ) :
    (∑ a ∈ S, layers n N b (X a)) = (S.card : ℝ) +
      (b ^ n - 1) * ∑ j ∈ range N, (b ^ j) ^ n *
        ((S.filter (fun a => b ^ j < X a)).card : ℝ) := by
  simp only [layers, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum]
  rw [sum_comm]
  congr 2
  apply sum_congr rfl
  intro j _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

variable {ι : Type*} [Fintype ι] {q : ℕ}

/-- Actual critical moment of the fixed-last-coordinate distribution. -/
noncomputable def moment (ι : Type*) [Fintype ι] (q : ℕ) : ℝ :=
  (∑ a ∈ sample ι q, Z a q ^ Fintype.card ι) / (sample ι q).card

/-- Finite expression solely in terms of the strict weak tails. -/
noncomputable def grid (ι : Type*) [Fintype ι] (q N : ℕ) (b : ℝ) : ℝ :=
  1 + (b ^ Fintype.card ι - 1) * ∑ j ∈ range N, weak ι q (b ^ j)

theorem grid_eq_average [Nonempty ι] (hq : 0 < q) (N : ℕ) (b : ℝ) :
    grid ι q N b =
      (∑ a ∈ sample ι q, layers (Fintype.card ι) N b (Z a q)) / (sample ι q).card := by
  have hs : (0 : ℝ) < (sample ι q).card := by exact_mod_cast sample_card_pos ι hq
  rw [sum_layers (sample ι q) (fun a => Z a q), add_div, div_self hs.ne']
  simp only [grid, weak, tail, div_eq_mul_inv, sum_mul, mul_assoc]

/-- Both sides of the geometric comparison on the same sample. -/
theorem moment_sandwich [Nonempty ι] (hq : 0 < q) {N : ℕ} (hb : 1 ≤ b)
    (hcut : ∀ a ∈ sample ι q, Z a q ≤ b ^ N) :
    moment ι q ≤ grid ι q N b ∧
    grid ι q N b ≤ b ^ Fintype.card ι * moment ι q := by
  have hp (a : ι → ℕ) (ha : a ∈ sample ι q) :
      Z a q ^ Fintype.card ι ≤ layers (Fintype.card ι) N b (Z a q) ∧
      layers (Fintype.card ι) N b (Z a q) ≤ b ^ Fintype.card ι * Z a q ^ Fintype.card ι := by
    obtain ⟨hx, hprim⟩ := mem_sample.mp ha
    exact pointwise _ N hb (one_le_Z hprim hq (fun i => (hx i).1) Fintype.card_ne_zero)
      (hcut a ha)
  rw [grid_eq_average hq, moment, ← mul_div_assoc, mul_sum]
  exact ⟨div_le_div_of_nonneg_right (sum_le_sum fun a ha => (hp a ha).1) (by positivity),
    div_le_div_of_nonneg_right (sum_le_sum fun a ha => (hp a ha).2) (by positivity)⟩

/-! ## Explicit support bound, independent of the tail argument -/

/-- Reduce the positive coordinates in a residue representative to `1,...,q`.
If its cost is strictly below the last gap, the remaining positive multiple
of `q` gives the forbidden positive representation. -/
theorem f_le_sum {a : ι → ℕ} (hp : Primitive a q) (hq : 0 < q) :
    f a q ≤ q * ∑ i, a i := by
  obtain ⟨y, hy, _, hmod⟩ := residue_rep hp hq (f a q)
  let b (i : ι) := (y i - 1) % q + 1
  have hb (i : ι) : b i ≤ q := Nat.mod_lt _ hq
  have hm (i : ι) : b i ≡ y i [MOD q] := by
    have hh := (Nat.mod_modEq (y i - 1) q).add_right 1
    rwa [Nat.sub_add_cancel (show 1 ≤ y i from hy i)] at hh
  have hsum : (∑ i, a i * b i) ≡ (∑ i, a i * y i) [MOD q] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro i _
    simpa only [Nat.cast_mul] using ((hm i).mul_left (a i)).dvd
  have hf := hsum.trans (Int.natCast_modEq_iff.mp hmod)
  have hcost : (∑ i, a i * b i) ≤ q * ∑ i, a i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_comm q]
    exact Nat.mul_le_mul_left _ (hb i)
  by_contra! h
  have hlt := hcost.trans_lt h
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hf
  have ht₀ : 0 < t := Nat.pos_of_mul_pos_left (show 0 < q * t by rw [← ht]; omega)
  exact last_gap hp hq ⟨b, t, fun i => Nat.succ_pos _, ht₀, by omega⟩

/-- A crude polynomial bound suffices to justify a logarithmic number of layers. -/
theorem Z_le_box {a : ι → ℕ} (hq : 0 < q) (ha : a ∈ sample ι q) :
    Z a q ≤ (Fintype.card ι : ℝ) * (q : ℝ) ^ 2 := by
  obtain ⟨hx, hp⟩ := mem_sample.mp ha
  have hsum : (∑ i, a i) ≤ Fintype.card ι * q := by
    simpa using (sum_le_sum (s := univ) (f := a) (g := fun _ => q) fun i _ => (hx i).2)
  have hf : f a q ≤ Fintype.card ι * q ^ 2 :=
    (f_le_sum hp hq).trans ((Nat.mul_le_mul_left q hsum).trans_eq (by ring))
  have hp' : (1 : ℝ) ≤ (q : ℝ) * ∏ i, (a i : ℝ) := by
    have : 0 < q * ∏ i, a i := Nat.mul_pos hq (prod_pos fun i _ => (hx i).1)
    exact_mod_cast (show 1 ≤ q * ∏ i, a i from this)
  exact (div_le_self (Nat.cast_nonneg _) (Real.one_le_rpow hp' (by positivity))).trans
    (by exact_mod_cast hf)

/-- A guaranteed terminal exponent. -/
def terminal (n q : ℕ) : ℕ := Nat.log 2 (n * q ^ 2) + 1

theorem terminal_covers {a : ι → ℕ} (hq : 0 < q) (ha : a ∈ sample ι q) :
    Z a q < (2 : ℝ) ^ terminal (Fintype.card ι) q := by
  have hh : Fintype.card ι * q ^ 2 < 2 ^ terminal (Fintype.card ι) q :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  exact (Z_le_box hq ha).trans_lt (by exact_mod_cast hh)

/-- The dyadic estimate has no input about the support, distribution, or tail bounds. -/
theorem dyadic_sandwich [Nonempty ι] (hq : 0 < q) :
    moment ι q ≤ grid ι q (terminal (Fintype.card ι) q) 2 ∧
      grid ι q (terminal (Fintype.card ι) q) 2 ≤ 2 ^ Fintype.card ι * moment ι q :=
  moment_sandwich hq (by norm_num) (fun _ ha => (terminal_covers hq ha).le)

/-- The exact expression from the integer last gaps, without real roots. -/
theorem moment_eq_ratio_sum [Nonempty ι] (q : ℕ) :
    moment ι q =
      (∑ a ∈ sample ι q, (f a q : ℝ) ^ Fintype.card ι / ((q : ℝ) * ∏ i, (a i : ℝ))) /
        (sample ι q).card := by
  simp only [moment, Z_pow _ _ Fintype.card_ne_zero]


end GrossCrossings.Directional.FrobeniusMoments
