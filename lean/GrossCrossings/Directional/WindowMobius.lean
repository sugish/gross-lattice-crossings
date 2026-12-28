import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-!
# Full-rank corrections at the first two windows

Codimension k in the Boolean lattice corresponds to deleting a k-subset.
In the second window the exceptional poset is the product of a Boolean
lattice and the face poset of three distinct lines in a plane. The latter
has upper Möbius coefficients 1, -3, 2, grouped by codimension.

The last two results turn these finite identities into probabilities.
They take the rank inversion and the description of the full-rank term
as inputs. No equidistribution or Haar mean formula is used here.
-/

namespace GrossCrossings.Directional.WindowMobius

open Finset MeasureTheory

def row (n k : ℕ) : ℤ := (-1) ^ k * n.choose k

def boolean (n j : ℕ) : ℤ :=
  ∑ k ∈ range (n - j + 1), row n k

/-- Group deleted subsets by their sizes. -/
theorem deleted_subsets {ι : Type*} (s : Finset ι) (j : ℕ) :
    (∑ k ∈ range (s.card - j + 1),
        ∑ t ∈ s.powersetCard k, (-1 : ℤ) ^ t.card) = boolean s.card j := by
  refine sum_congr rfl fun k _ => ?_
  calc
    _ = ∑ _t ∈ s.powersetCard k, (-1 : ℤ) ^ k :=
        sum_congr rfl fun _ ht => by rw [(mem_powersetCard.mp ht).2]
    _ = row s.card k := by simp [row, card_powersetCard, mul_comm]

theorem boolean_eq {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    boolean n j = (-1 : ℤ) ^ (n - j) * (n - 1).choose (j - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    unfold boolean row
    rw [Int.alternating_sum_range_choose_eq_choose, Nat.succ_sub_one,
      Nat.choose_symm_of_eq_add (show m = (m + 1 - j) + (j - 1) by omega)]

/-- One rank-two factor with three lines and m independent factors.
The first two entries are separate to avoid negative indices. -/
def triangleRow (m : ℕ) : ℕ → ℤ
  | 0 => row m 0
  | 1 => row m 1 - 3 * row m 0
  | k+2 => row m (k+2) - 3 * row m (k+1) + 2 * row m k

def exceptional (n j : ℕ) : ℤ :=
  ∑ k ∈ range (n - j + 1), triangleRow (n - 2) k

private theorem pascal (m k : ℕ) :
    row (m+1) (k+1) = row m (k+1) - row m k := by
  simp only [row, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
  ring

theorem triangle_succ (m k : ℕ) :
    triangleRow m (k+1) = row (m+2) (k+1) - row (m+1) k := by
  cases k with
  | zero =>
    rw [triangleRow, pascal, pascal]
    simp [row]
    ring
  | succ k =>
    rw [triangleRow, pascal, pascal, pascal]
    ring

theorem exceptional_eq {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) (hn : 2 ≤ n) :
    exceptional n j = boolean n j + (-1 : ℤ) ^ (n - j) * (n - 2).choose (j - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  by_cases h : j = m + 2
  · subst j
    simp [exceptional, boolean, triangleRow, row]
  have hjm : j ≤ m + 1 := by omega
  have he : exceptional (m + 2) j = boolean (m + 2) j - boolean (m + 1) j := by
    unfold exceptional boolean
    rw [sum_range_succ', sum_range_succ' (f := row (m+2))]
    simp only [Nat.add_sub_cancel, triangle_succ, sum_sub_distrib]
    rw [triangleRow]
    rw [show m + 1 - j + 1 = m + 2 - j by omega]
    have eq0 : row m 0 = row (m + 2) 0 := by simp [row]
    rw [eq0]
    ring
  rw [he, boolean_eq hj hjm, Nat.add_sub_cancel, Nat.add_sub_cancel,
    show m + 2 - j = m + 1 - j + 1 by omega, pow_succ]
  ring

noncomputable def lower (n : ℕ) {Ω : Type*} (a : Ω → ℕ → ℤ) (ω : Ω) : ℝ :=
  ((∑ i ∈ range n, a ω i : ℤ) : ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {E F H : Set Ω} {a : Ω → ℕ → ℤ} {n j : ℕ}

/-- E is the rank-at-least-j event, F the full-rank event and H the
exceptional subset of F. Only the top coefficient requires classification. -/
theorem second_window (hj : 1 ≤ j) (hjn : j ≤ n) (hn : 2 ≤ n)
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hH : MeasurableSet H)
    (hHF : H ⊆ F)
    (hinv : ∀ᵐ ω ∂μ, ((∑ i ∈ range (n + 1), a ω i : ℤ) : ℝ) =
      E.indicator (1 : Ω → ℝ) ω)
    (htop : ∀ᵐ ω ∂μ, (ω ∉ F → a ω n = 0) ∧
      (ω ∈ F → ω ∉ H → a ω n = boolean n j) ∧ (ω ∈ H → a ω n = exceptional n j)) :
    μ.real E = (∫ ω, lower n a ω ∂μ) + (-1 : ℝ) ^ (n - j) *
      (((n - 1).choose (j - 1) : ℝ) * μ.real F + ((n - 2).choose (j - 1) : ℝ) * μ.real H) := by
  let c := (boolean n j : ℝ)
  let d := ((-1 : ℤ) ^ (n-j) * (n - 2).choose (j - 1) : ℤ)
  have heq : lower n a =ᵐ[μ] fun ω =>
      E.indicator (1 : Ω → ℝ) ω - c * F.indicator (1 : Ω → ℝ) ω -
      (d : ℝ) * H.indicator (1 : Ω → ℝ) ω := by
    filter_upwards [hinv, htop] with ω hi ht
    rw [sum_range_succ, Int.cast_add] at hi
    unfold lower
    rw [← hi]
    by_cases h : ω ∈ H
    · rw [ht.2.2 h, exceptional_eq hj hjn hn, Int.cast_add,
        Set.indicator_of_mem (hHF h), Set.indicator_of_mem h]
      change _ = _ - c * 1 - (d : ℝ) * 1
      unfold c d
      ring
    rw [Set.indicator_of_notMem h]
    by_cases hf : ω ∈ F
    · rw [ht.2.1 hf h, Set.indicator_of_mem hf]
      change _ = _ - c * 1 - (d : ℝ) * 0
      unfold c
      ring
    rw [ht.1 hf, Set.indicator_of_notMem hf]
    simp
  have hi := integrable_const (μ := μ) (1 : ℝ)
  have hiE : Integrable (E.indicator (1 : Ω → ℝ)) μ := hi.indicator hE
  have hiF : Integrable (fun ω => c * F.indicator (1 : Ω → ℝ) ω) μ :=
    (hi.indicator hF).const_mul c
  have hiH : Integrable (fun ω => (d : ℝ) * H.indicator (1 : Ω → ℝ) ω) μ :=
    (hi.indicator hH).const_mul (d : ℝ)
  have hiEF : Integrable (fun ω => E.indicator (1 : Ω → ℝ) ω -
      c * F.indicator (1 : Ω → ℝ) ω) μ := hiE.sub hiF
  rw [integral_congr_ae heq, integral_sub hiEF hiH, integral_sub hiE hiF,
    integral_const_mul, integral_const_mul, integral_indicator_one hE,
    integral_indicator_one hF, integral_indicator_one hH]
  simp only [c, d, boolean_eq hj hjn, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast]
  ring

theorem first_window (hj : 1 ≤ j) (hjn : j ≤ n) (hn : 2 ≤ n)
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hinv : ∀ᵐ ω ∂μ, ((∑ i ∈ range (n + 1), a ω i : ℤ) : ℝ) =
      E.indicator (1 : Ω → ℝ) ω)
    (htop : ∀ᵐ ω ∂μ, (ω ∉ F → a ω n = 0) ∧ (ω ∈ F → a ω n = boolean n j)) :
    μ.real E = (∫ ω, lower n a ω ∂μ) + (-1 : ℝ) ^ (n - j) *
      ((n - 1).choose (j - 1) : ℝ) * μ.real F := by
  have h := second_window hj hjn hn hE hF MeasurableSet.empty
    (Set.empty_subset F) hinv (by simpa using htop)
  simpa [mul_assoc] using h

end GrossCrossings.Directional.WindowMobius
