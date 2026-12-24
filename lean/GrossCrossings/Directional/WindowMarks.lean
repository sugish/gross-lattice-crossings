import GrossCrossings.Directional.ThreeSelectedLimit
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Arbitrarily high independence and a shifted moment threshold

The indices are zero-based. A set S records the coordinates outside a
chosen plane. The deficit is h = d + 1. The correction has total zero
on any subcube with at least h free coordinates. After normalizing by
the original product partition function, the modified weights are a
probability law preserving all the required marginals.
-/

namespace GrossCrossings.Directional.WindowMarks

noncomputable section

open Finset Filter Real Topology

/-- A signed correction at s failures, with h = d + 1. -/
def correction : ℕ → ℕ → ℝ
  | _, 0 => 1
  | d, s + 1 => -((-1 : ℝ) ^ (s + d)) * (s.choose d : ℝ)

/-- Marginalizing one coordinate decreases the deficit by one. -/
theorem correction_step (d s : ℕ) :
    correction (d + 1) s + correction (d + 1) (s + 1) = correction d s := by
  cases s with
  | zero => simp [correction]
  | succ s =>
    simp only [correction, Nat.choose_succ_succ, Nat.cast_add,
      show s + 1 + (d + 1) = s + d + 1 + 1 by omega,
      show s + (d + 1) = s + d + 1 by omega, pow_succ]
    ring

theorem correction_last (s : ℕ) : correction 0 s + correction 0 (s + 1) = 0 := by
  cases s with
  | zero => simp [correction]
  | succ s => simp [correction, pow_succ]

/-- Cancellation on a cylinder with at least d + 1 unobserved coordinates. -/
theorem cancel (U : Finset ℕ) (d s : ℕ) (hu : d < U.card) :
    ∑ T ∈ U.powerset, correction d (s + T.card) = 0 := by
  induction U using Finset.induction_on generalizing d with
  | empty => simp at hu
  | @insert i U hi ih =>
    rw [card_insert_of_notMem hi] at hu
    rw [sum_powerset_insert hi, ← sum_add_distrib]
    cases d with
    | zero =>
      apply sum_eq_zero
      intro T hT
      have h : i ∉ T := fun he => hi (mem_powerset.mp hT he)
      rw [card_insert_of_notMem h, ← Nat.add_assoc, correction_last]
    | succ d =>
      rw [← ih d (by omega)]
      refine sum_congr rfl fun T hT => ?_
      have h : i ∉ T := fun he => hi (mem_powerset.mp hT he)
      rw [card_insert_of_notMem h, ← Nat.add_assoc, correction_step]

private theorem choose_bound (s d : ℕ) :
    (d+1).factorial * s.choose d ≤ (s+1).factorial := by
  by_cases hd : d ≤ s
  · have h : s.descFactorial d ≤ s.factorial := by
      calc
        _ ≤ (s-d).factorial * s.descFactorial d := Nat.le_mul_of_pos_left _
          (Nat.factorial_pos _)
        _ = s.factorial := Nat.factorial_mul_descFactorial hd
    rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc,
      ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul (Nat.succ_le_succ hd) h
  · simp [Nat.choose_eq_zero_of_lt (by omega : s < d)]

/-- Away from the target atom the correction costs at most s!. -/
theorem factorial_bound (s d : ℕ) (hs : 0 < s) :
    |((d+1).factorial : ℝ) * correction d s| ≤ (s.factorial : ℝ) := by
  cases s with
  | zero => omega
  | succ s =>
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (d+1).factorial),
      correction, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ s.choose d)]
    exact_mod_cast choose_bound s d

/-- The i-th odd prime, indexed from zero, has q ≥ 2i + 3.
This inequality controls the associated odds outside a plane. -/
theorem plane_odds {i : ℕ} {q : ℝ} (hq : 2 * (i:ℝ) + 3 ≤ q) :
    2 * ((i:ℝ) + 1) ≤ q ^ 2 / (q + 1) := by
  have hq' : 0 < q := by linarith [(Nat.cast_nonneg (α := ℝ) i)]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

variable {w : ℕ → ℝ}

/-- Every nonempty pattern has exponentially more room than the
factorial bound required to make the signed law nonnegative. -/
theorem room (hw : ∀ i : ℕ, 2 * ((i:ℝ) + 1) ≤ w i) (S : Finset ℕ) :
    (2:ℝ) ^ S.card * S.card.factorial ≤ ∏ i ∈ S, w i := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have hn : a ∉ S := fun h => (ha a h).false
    have hc : S.card ≤ a :=
      (card_le_card (show S ⊆ range a from fun i hi => mem_range.mpr (ha i hi))).trans_eq
        (card_range a)
    have ha' : 2 * ((S.card : ℝ) + 1) ≤ w a :=
      le_trans (by gcongr) (hw a)
    rw [prod_insert hn, card_insert_of_notMem hn, pow_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ = 2 * ((S.card : ℝ) + 1) * ((2:ℝ) ^ S.card * S.card.factorial) := by ring
      _ ≤ _ := mul_le_mul ha' ih (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) S.card])

def base (w : ℕ → ℝ) (S : Finset ℕ) := ∏ i ∈ S, w i

/-- Unnormalized mass. Division by ∏ (1 + w i) is common to both laws. -/
def weight (w : ℕ → ℝ) (d : ℕ) (S : Finset ℕ) :=
  base w S + ((d+1).factorial : ℝ) * correction d S.card

theorem boost (w : ℕ → ℝ) (d : ℕ) :
    weight w d ∅ = 1 + ((d+1).factorial : ℝ) := by
  simp [weight,base,correction]

/-- Relative perturbation outside the target is at most 2^(-s). -/
theorem relative_bound (hw : ∀ i : ℕ, 2 * ((i:ℝ) + 1) ≤ w i) (d : ℕ)
    {S : Finset ℕ} (hs : S.Nonempty) :
    (2:ℝ) ^ S.card * |weight w d S - base w S| ≤ base w S := by
  rw [weight, add_sub_cancel_left]
  exact (mul_le_mul_of_nonneg_left (factorial_bound S.card d (card_pos.mpr hs))
    (by positivity)).trans (room hw S)

theorem nonnegative (hw : ∀ i : ℕ, 2 * ((i:ℝ) + 1) ≤ w i) (d : ℕ) (S : Finset ℕ) :
    0 ≤ weight w d S := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · rw [boost]
    positivity
  have hb := relative_bound hw d hs
  have h := (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    (n := S.card))).trans hb
  linarith [(abs_le.mp h).1]

/-- S specifies the observed failures, U the unobserved coordinates.
This includes total mass preservation when S is empty. -/
theorem cylinder (w : ℕ → ℝ) (d : ℕ) {S U : Finset ℕ}
    (hs : Disjoint S U) (hu : d < U.card) :
    ∑ T ∈ U.powerset, weight w d (S ∪ T) = ∑ T ∈ U.powerset, base w (S ∪ T) := by
  simp only [weight, sum_add_distrib, add_eq_left]
  rw [← mul_sum]
  have he : (∑ T ∈ U.powerset, correction d (S ∪ T).card) =
      ∑ T ∈ U.powerset, correction d (S.card + T.card) := by
    refine sum_congr rfl fun T hT => ?_
    rw [card_union_of_disjoint (Disjoint.mono_right (mem_powerset.mp hT) hs)]
  rw [he, cancel U d S.card hu, mul_zero]

theorem normalization (w : ℕ → ℝ) (d : ℕ) {U : Finset ℕ} (hu : d < U.card) :
    ∑ T ∈ U.powerset, weight w d T = ∏ i ∈ U, (1 + w i) := by
  have he := cylinder w d (S := ∅) (U := U) (by simp) hu
  simp only [empty_union] at he
  rw [he]
  exact (prod_one_add (s := U) (f := w)).symm

/-- Comparison of unnormalized expectations with the exact all-in-plane
increment. The observable may include the factor normalizing both laws. -/
theorem mean_shift (hw : ∀ i : ℕ, 2 * ((i:ℝ) + 1) ≤ w i) (d : ℕ)
    (U : Finset ℕ) (f : Finset ℕ → ℝ) (hf : ∀ S, 0 ≤ f S) :
    |(∑ S ∈ U.powerset, weight w d S * f S) -
      (∑ S ∈ U.powerset, base w S * f S) -
      ((d+1).factorial : ℝ) * f ∅| ≤
      (∑ S ∈ U.powerset, base w S * f S) / 2 := by
  have he : ((d+1).factorial : ℝ) * f ∅ =
      ∑ S ∈ U.powerset, if S = ∅ then ((d+1).factorial : ℝ) * f ∅ else 0 := by
    simp
  rw [he, ← sum_sub_distrib, ← sum_sub_distrib, Finset.sum_div]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro S _
  rcases S.eq_empty_or_nonempty with rfl | hs
  · rw [if_pos rfl, boost, base, prod_empty]
    rw [show (1 + ((d+1).factorial : ℝ)) * f ∅ - 1 * f ∅ -
      ((d+1).factorial : ℝ) * f ∅ = 0 by ring, abs_zero]
    exact div_nonneg (mul_nonneg zero_le_one (hf ∅)) (by norm_num)
  rw [if_neg hs.ne_empty, sub_zero, ← sub_mul, abs_mul, abs_of_nonneg (hf S)]
  have h := relative_bound hw d hs
  have hpow : (2:ℝ) ≤ 2 ^ S.card := le_self_pow₀ (by norm_num) (card_pos.mpr hs).ne'
  have he' := (mul_le_mul_of_nonneg_right hpow (abs_nonneg _)).trans h
  linarith [mul_le_mul_of_nonneg_right he' (hf S)]

/-- The cost of the factorial amplification on a logarithmic scale. -/
theorem log_bounds {h : ℕ} (hh : 0 < h) :
    (h:ℝ) * log h - h ≤ log (h.factorial : ℝ) ∧
    log (h.factorial : ℝ) ≤ (h:ℝ) * log h := by
  have hp : (0:ℝ) < h.factorial := Nat.cast_pos.mpr (Nat.factorial_pos h)
  have ht : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have he := (div_le_iff₀ hp).mp (Real.pow_div_factorial_le_exp h ht.le h)
  have hl := log_le_log (pow_pos ht h) he
  rw [log_pow, log_mul (exp_pos _).ne' hp.ne', log_exp] at hl
  have hle : (h.factorial : ℝ) ≤ (h : ℝ) ^ h := by
    exact_mod_cast Nat.factorial_le_pow h
  have hu := log_le_log hp hle
  rw [log_pow] at hu
  exact ⟨by linarith, hu⟩

variable {ι : Type*} {l : Filter ι} {m : ι → ℝ} {h : ι → ℕ}
    {F H S : ι → ℝ} {α g c C : ℝ}

theorem factorial_rate (hm : Tendsto m l atTop) (hh : ∀ᶠ i in l, 0 < h i)
    (hs : Tendsto (fun i => (h i : ℝ) / m i) l (𝓝 0))
    (ha : Tendsto (fun i => (h i : ℝ) * log (h i) / m i) l (𝓝 α)) :
    Tendsto (fun i => log ((h i).factorial : ℝ) / m i) l (𝓝 α) := by
  have hlo := ha.sub hs
  rw [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo ha
  · filter_upwards [hh, hm.eventually (eventually_ge_atTop 0)] with i hi hi'
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (log_bounds hi).1 hi'
  · filter_upwards [hh, hm.eventually (eventually_ge_atTop 0)] with i hi hi'
    exact div_le_div_of_nonneg_right (log_bounds hi).2 hi'

/-- Given the reference rate, the plane scale and a two-sided comparison
as in (5), the transition moves by exactly the factorial rate. -/
theorem shifted_rate (hm : Tendsto m l atTop)
    (hh : ∀ᶠ i in l, 0 < h i)
    (hs : Tendsto (fun i => (h i : ℝ) / m i) l (𝓝 0))
    (ha : Tendsto (fun i => (h i : ℝ) * log (h i) / m i) l (𝓝 α))
    (hα : 0 ≤ α)
    (hH : ∀ᶠ i in l, 0 < H i) (hS : ∀ᶠ i in l, 0 < S i)
    (href : Tendsto (fun i => log (H i) / m i) l (𝓝 (max 0 g)))
    (hplane : Tendsto (fun i => log (S i) / m i) l (𝓝 g))
    (hc : 0 < c) (hC : 0 < C)
    (hcomp : ∀ᶠ i in l, c * (H i + (h i).factorial * S i) ≤ F i ∧
      F i ≤ C * (H i + (h i).factorial * S i)) :
    Tendsto (fun i => log (F i) / m i) l (𝓝 (max 0 (g + α))) := by
  let B : ι → ℝ := fun i => ((h i).factorial : ℝ) * S i
  have hf (i : ι) : (0:ℝ) < (h i).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hb : ∀ᶠ i in l, 0 < B i := hS.mono fun i hi => mul_pos (hf i) hi
  have hbl : Tendsto (fun i => log (B i) / m i) l (𝓝 (g + α)) := by
    refine (hplane.add (factorial_rate hm hh hs ha)).congr' ?_
    filter_upwards [hS] with i hi
    rw [show B i = ((h i).factorial : ℝ) * S i from rfl,
      log_mul (hf i).ne' hi.ne', add_div, add_comm]
  have ht := ThreeSelectedLimit.sum_rate hm hH hb href hbl
  rw [max_assoc, max_eq_right (le_add_of_nonneg_right hα : g ≤ g + α)] at ht
  have hp : ∀ᶠ i in l, 0 < H i + B i := by
    filter_upwards [hH, hb] with i hi hi'
    exact add_pos hi hi'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (ThreeSelectedLimit.scale_rate hm hp ht hc) (ThreeSelectedLimit.scale_rate hm hp ht hC)
  · filter_upwards [hm.eventually (eventually_ge_atTop 0), hp, hcomp] with i hi h₁ h₂
    exact div_le_div_of_nonneg_right (log_le_log (mul_pos hc h₁) h₂.1) hi
  · filter_upwards [hm.eventually (eventually_ge_atTop 0), hp, hcomp] with i hi h₁ h₂
    exact div_le_div_of_nonneg_right (log_le_log ((mul_pos hc h₁).trans_le h₂.1) h₂.2) hi

end

end GrossCrossings.Directional.WindowMarks
