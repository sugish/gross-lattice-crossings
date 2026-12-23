import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.BigOperators

/-!
# Finite symmetrization in squared norm

For independent draws with finite laws, average the squared norm of the
centered sum over a second copy, exchange coordinates between the two
copies and average over signs. Taking the target to be `T → ℝ` for finite
`T` gives the squared supremum estimate. The summands may include weights.
-/

namespace GrossCrossings.Directional.ThreeSymm

open Finset

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Copy

variable {X : Type*} [Fintype X]

/-- Finite Jensen inequality for the squared norm. -/
theorem norm_mean_sq_le (q : X → ℝ) (hq : ∀ x, 0 ≤ q x)
    (h1 : ∑ x, q x = 1) (f : X → E) :
    ‖∑ x, q x • f x‖ ^ 2 ≤ ∑ x, q x * ‖f x‖ ^ 2 := by
  let a := ‖∑ x, q x • f x‖
  have h : a ≤ ∑ x, q x * ‖f x‖ := by
    refine (norm_sum_le _ _).trans ?_
    apply sum_le_sum
    intro x _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hq x)]
  have ha : 0 ≤ a := norm_nonneg _
  have h' : (∑ x, q x * (2 * a * ‖f x‖ - a ^ 2)) ≤ ∑ x, q x * ‖f x‖ ^ 2 := by
    apply sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a - ‖f x‖)]) (hq x)
  calc
    a ^ 2 ≤ 2 * a * (∑ x, q x * ‖f x‖) - (∑ x, q x) * a ^ 2 := by
      rw [h1]
      nlinarith [mul_le_mul_of_nonneg_left h ha]
    _ = ∑ x, q x * (2 * a * ‖f x‖ - a ^ 2) := by
      rw [mul_sum, sum_mul, ← sum_sub_distrib]
      apply sum_congr rfl
      intros
      ring
    _ ≤ _ := h'

/-- Weighted mean over two independent copies of the same law. -/
def energy (q : X → ℝ) (f : X → E) : ℝ :=
  ∑ z : X × X, (q z.1 * q z.2) * ‖f z.1 - f z.2‖ ^ 2

/-- An independent copy dominates the squared centered fluctuation. -/
theorem centered_le_energy (q : X → ℝ) (hq : ∀ x, 0 ≤ q x)
    (h1 : ∑ x, q x = 1) (f : X → E) :
    (∑ x, q x * ‖f x - ∑ y, q y • f y‖ ^ 2) ≤ energy q f := by
  rw [energy, Fintype.sum_prod_type]
  apply sum_le_sum
  intro x _
  have h := norm_mean_sq_le q hq h1 (fun y => f x - f y)
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, h1, one_smul] at h
  simpa only [mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left h (hq x)

omit [NormedSpace ℝ E] in
/-- Squared triangle inequality, integrated over the two copies. -/
theorem energy_le_four (q : X → ℝ) (hq : ∀ x, 0 ≤ q x)
    (h1 : ∑ x, q x = 1) (f : X → E) :
    energy q f ≤ 4 * ∑ x, q x * ‖f x‖ ^ 2 := by
  rw [energy, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ x, ∑ y, (q y * (2 * (q x * ‖f x‖ ^ 2)) +
          q x * (2 * (q y * ‖f y‖ ^ 2))) := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      have h : ‖f x - f y‖ ^ 2 ≤ 2 * ‖f x‖ ^ 2 + 2 * ‖f y‖ ^ 2 := by
        have hn := norm_sub_le (f x) (f y)
        have hsq := sq_le_sq' (by linarith [norm_nonneg (f x - f y)]) hn
        nlinarith [sq_nonneg (‖f x‖ - ‖f y‖)]
      exact (mul_le_mul_of_nonneg_left h (mul_nonneg (hq x) (hq y))).trans_eq (by ring)
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul, h1, one_mul]
      ring

end Copy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

/-- Product law on the independent coordinates. -/
def mass (p : ∀ i, Ω i → ℝ) (x : ∀ i, Ω i) : ℝ := ∏ i, p i (x i)

theorem mass_sum (p : ∀ i, Ω i → ℝ) (hp : ∀ i, ∑ a, p i a = 1) :
    ∑ x, mass p x = 1 := by
  simp only [mass, ← Fintype.prod_sum, hp, prod_const_one]

/-- Independent signs, with true meaning a plus sign. -/
def signed (F : ∀ i, Ω i → E) (σ : ι → Bool) (x : ∀ i, Ω i) : E :=
  ∑ i, if σ i then F i (x i) else -F i (x i)

/-- The unsigned total. -/
def total (F : ∀ i, Ω i → E) (x : ∀ i, Ω i) : E := ∑ i, F i (x i)

/-- Swap exactly the coordinates negated by the sign mask. -/
def exchange (σ : ι → Bool) (z : (∀ i, Ω i) × (∀ i, Ω i)) :
    (∀ i, Ω i) × (∀ i, Ω i) :=
  (fun i => if σ i then z.1 i else z.2 i, fun i => if σ i then z.2 i else z.1 i)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] in
theorem exchange_involutive (σ : ι → Bool) :
    Function.Involutive (exchange (Ω := Ω) σ) := by
  intro z
  ext i <;> cases h : σ i <;> simp [exchange, h]

omit [DecidableEq ι] [∀ i, Fintype (Ω i)] in
theorem mass_exchange (p : ∀ i, Ω i → ℝ) (σ : ι → Bool)
    (z : (∀ i, Ω i) × (∀ i, Ω i)) :
    mass p (exchange σ z).1 * mass p (exchange σ z).2 = mass p z.1 * mass p z.2 := by
  simp only [mass, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases h : σ i <;> simp [exchange, h, mul_comm]

omit [NormedSpace ℝ E] [DecidableEq ι] [∀ i, Fintype (Ω i)] in
theorem total_exchange (F : ∀ i, Ω i → E) (σ : ι → Bool)
    (z : (∀ i, Ω i) × (∀ i, Ω i)) :
    total F (exchange σ z).1 - total F (exchange σ z).2 = signed F σ z.1 - signed F σ z.2 := by
  simp only [total, signed, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases h : σ i <;> simp [exchange, h, sub_eq_add_neg, add_comm]

omit [NormedSpace ℝ E] in
/-- Exact invariance of the two-copy energy under arbitrary sign choices. -/
theorem energy_signed (p : ∀ i, Ω i → ℝ) (F : ∀ i, Ω i → E) (σ : ι → Bool) :
    energy (mass p) (signed F σ) = energy (mass p) (total F) := by
  let e := (exchange_involutive (Ω := Ω) σ).toPerm
  unfold energy
  rw [← Equiv.sum_comp e (fun z => mass p z.1 * mass p z.2 * ‖total F z.1 - total F z.2‖ ^ 2)]
  apply sum_congr rfl
  intro z _
  change _ = mass p (exchange σ z).1 * mass p (exchange σ z).2 *
    ‖total F (exchange σ z).1 - total F (exchange σ z).2‖ ^ 2
  rw [mass_exchange, total_exchange]

/-- Each fixed sign choice already gives the factor four. -/
theorem symmetrization_fixed (p : ∀ i, Ω i → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (h1 : ∀ i, ∑ a, p i a = 1) (F : ∀ i, Ω i → E) (σ : ι → Bool) :
    (∑ x, mass p x * ‖total F x - ∑ y, mass p y • total F y‖ ^ 2) ≤
      4 * ∑ x, mass p x * ‖signed F σ x‖ ^ 2 := by
  have hq : ∀ x, 0 ≤ mass p x := fun x => prod_nonneg (fun i _ => hp i (x i))
  have hq1 := mass_sum p h1
  refine (centered_le_energy _ hq hq1 (total F)).trans ?_
  rw [← energy_signed p F σ]
  exact energy_le_four _ hq hq1 _

/-- Finite symmetrization, with independent fair signs averaged explicitly. -/
theorem symmetrization (p : ∀ i, Ω i → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (h1 : ∀ i, ∑ a, p i a = 1) (F : ∀ i, Ω i → E) :
    (∑ x, mass p x * ‖total F x - ∑ y, mass p y • total F y‖ ^ 2) ≤
      4 * ((∑ σ : ι → Bool, ∑ x, mass p x * ‖signed F σ x‖ ^ 2) / 2 ^ Fintype.card ι) := by
  have H := sum_le_sum (s := univ) (fun σ _ => symmetrization_fixed p hp h1 F σ)
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, ← mul_sum] at H
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)).mpr
  rw [mul_comm]
  exact H

/-- For finite observation times the norm here is exactly the supremum
of absolute values, with value zero for an empty time set. -/
theorem symmetrization_sup {T : Type*} [Fintype T] (p : ∀ i, Ω i → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (h1 : ∀ i, ∑ a, p i a = 1) (F : ∀ i, Ω i → T → ℝ) :
    (∑ x, mass p x * ‖total F x - ∑ y, mass p y • total F y‖ ^ 2) ≤
      4 * ((∑ σ : ι → Bool, ∑ x, mass p x * ‖signed F σ x‖ ^ 2) / (Fintype.card (ι → Bool) : ℝ)) := by
  simpa only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] using
    symmetrization p hp h1 F

/-- The one-coordinate marginal of the product law. -/
theorem marginal (p : ∀ i, Ω i → ℝ) (h1 : ∀ i, ∑ a, p i a = 1)
    (i : ι) (a : Ω i) [DecidableEq (Ω i)] :
    (∑ x, if a = x i then mass p x else 0) = p i a := by
  classical
  let g : ∀ j, Ω j → ℝ := fun j b => if h : j = i then
    (if a = h ▸ b then 1 else 0) else 1
  let q : ∀ j, Ω j → ℝ := fun j b => p j b * g j b
  have hx (x : ∀ j, Ω j) : (∏ j, q j (x j)) = if a = x i then mass p x else 0 := by
    dsimp only [q]
    rw [prod_mul_distrib]
    have hg : (∏ j, g j (x j)) = g i (x i) := by
      apply prod_eq_single i
      · intro j _ h
        simp [g, h]
      · simp
    rw [hg]
    simp [g, mass]
  rw [show (∑ x, if a = x i then mass p x else 0) = ∑ x, ∏ j, q j (x j) from
    sum_congr rfl (fun x _ => (hx x).symm), ← Fintype.prod_sum q]
  rw [prod_eq_single i]
  · simp [q, g]
  · intro j _ h
    simp [q, g, h, h1]
  · simp

/-- The centering vector as a sum of the individual means. -/
theorem mean_total (p : ∀ i, Ω i → ℝ) (h1 : ∀ i, ∑ a, p i a = 1)
    (F : ∀ i, Ω i → E) :
    (∑ y, mass p y • total F y) = ∑ i, ∑ a, p i a • F i a := by
  classical
  simp only [total, smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ y, ∑ a : Ω i, (if a = y i then mass p y else 0) • F i a := by
      apply sum_congr rfl
      intro y _
      simp [ite_smul]
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_smul, marginal p h1]

/-- A scalar expectation involving just one coordinate. -/
theorem mean_coord {i : ι} (p : ∀ j, Ω j → ℝ) (h1 : ∀ j, ∑ a, p j a = 1)
    (f : Ω i → ℝ) :
    (∑ x, mass p x * f (x i)) = ∑ a, p i a * f a := by
  classical
  calc
    _ = ∑ x, ∑ a : Ω i, (if a = x i then mass p x else 0) * f a := by
      apply sum_congr rfl
      intro x _
      simp [ite_mul]
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul, marginal p h1]

end

end GrossCrossings.Directional.ThreeSymm
