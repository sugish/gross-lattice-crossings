import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tilting horizontal subsets by their cardinality

For Bernoulli parameters 1 / (N i + 1), weighting the atom J by w ^ J.card
produces a product law with parameters w / (N i + w).  The calculation
works after restricting the sum to any event, as in equation (3) of
`poisson-second-order.md`.  The concentration estimate is finite and
requires no assumptions on the distribution of the N i.
-/

namespace GrossCrossings.Directional.SignFiberTilt

open Finset
noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- Product mass of the atom with successes exactly on J, for J ⊆ I. -/
def mass (I : Finset ι) (p : ι → ℝ) (J : Finset ι) : ℝ :=
  ∏ i ∈ I, if i ∈ J then p i else 1 - p i

/-- Horizontal success parameters. The original law uses w = 1. -/
def prob (N : ι → ℝ) (w : ℝ) (i : ι) : ℝ := w / (N i + w)

/-- The factor by which the tilt changes the total mass. -/
def factor (I : Finset ι) (N : ι → ℝ) (w : ℝ) : ℝ :=
  ∏ i ∈ I, (N i + w) / (N i + 1)

variable {I J : Finset ι} {N : ι → ℝ} {w : ℝ}

theorem mass_nonneg (p : ι → ℝ) (hp : ∀ i ∈ I, 0 ≤ p i ∧ p i ≤ 1) (J : Finset ι) :
    0 ≤ mass I p J := by
  apply prod_nonneg
  intro i hi
  split
  · exact (hp i hi).1
  · exact sub_nonneg.mpr (hp i hi).2

/-- Split the law according to one extra coordinate. -/
private theorem split_sum {i : ι} (hi : i ∉ I) (p : ι → ℝ) (g : ℝ → ℝ) :
    ∑ J ∈ (insert i I).powerset, mass (insert i I) p J * g J.card =
      ∑ J ∈ I.powerset, mass I p J *
        ((1 - p i) * g J.card + p i * g ((J.card : ℝ) + 1)) := by
  rw [sum_powerset_insert hi, ← sum_add_distrib]
  refine sum_congr rfl fun J hJ => ?_
  have hij : i ∉ J := fun h => hi (mem_powerset.mp hJ h)
  have he : mass I p (insert i J) = mass I p J := by
    refine prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := by rintro rfl; contradiction
    simp [hji]
  have h₀ : mass (insert i I) p J = (1 - p i) * mass I p J := by
    simp only [mass, prod_insert hi, if_neg hij]
  have h₁ : mass (insert i I) p (insert i J) = p i * mass I p J := by
    rw [← he]
    simp only [mass, prod_insert hi, if_pos (mem_insert_self i J)]
  rw [h₀, h₁, card_insert_of_notMem hij, Nat.cast_add, Nat.cast_one]
  ring

omit [DecidableEq ι] in
theorem prob_bounds {i : ι} (hN : 0 ≤ N i) (hw : 0 < w) :
    0 ≤ prob N w i ∧ prob N w i ≤ 1 := by
  unfold prob
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_left hN)⟩

theorem total (I : Finset ι) (p : ι → ℝ) : ∑ J ∈ I.powerset, mass I p J = 1 := by
  induction I using Finset.induction_on with
  | empty => simp [mass]
  | @insert i I hi ih =>
    have hs := split_sum hi p (fun _ => 1)
    simpa [ih] using hs

/-- Expected number of successes for an arbitrary independent product law. -/
theorem mean (I : Finset ι) (p : ι → ℝ) :
    ∑ J ∈ I.powerset, mass I p J * (J.card : ℝ) = ∑ i ∈ I, p i := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [split_sum hi p (fun x => x), sum_insert hi]
    calc
      _ = ∑ J ∈ I.powerset, (mass I p J * p i + mass I p J * (J.card : ℝ)) := by
        refine sum_congr rfl fun J _ => ?_
        ring
      _ = _ := by rw [sum_add_distrib, ← sum_mul, total, one_mul, ih]

/-- Exact centered second moment of the number of successes. -/
theorem variance (I : Finset ι) (p : ι → ℝ) :
    ∑ J ∈ I.powerset, mass I p J * ((J.card : ℝ) - ∑ i ∈ I, p i)^2 =
      ∑ i ∈ I, p i * (1 - p i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [split_sum hi p (fun x => (x - ∑ j ∈ insert i I, p j)^2),
      sum_insert hi, sum_insert hi]
    calc
      _ = ∑ J ∈ I.powerset, (mass I p J * (p i * (1 - p i)) +
          mass I p J * ((J.card : ℝ) - ∑ j ∈ I, p j)^2) := by
        refine sum_congr rfl fun J _ => ?_
        ring
      _ = _ := by rw [sum_add_distrib, ← sum_mul, total, one_mul, ih]

/-- Equality for one horizontal subset, including the empty subset. -/
theorem tilt_atom (hN : ∀ i ∈ I, 0 ≤ N i) (hw : 0 < w) (hJ : J ⊆ I) :
    mass I (prob N 1) J * w ^ J.card = factor I N w * mass I (prob N w) J := by
  have hpow : w ^ J.card = ∏ i ∈ I, if i ∈ J then w else 1 := by
    have he : I.filter (· ∈ J) = J := by
      ext i
      simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨hJ h, h⟩⟩
    rw [← prod_filter, he, prod_const]
  unfold mass factor prob
  rw [hpow, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have h := hN i hi
  by_cases hij : i ∈ J
  · simp only [if_pos hij]
    field_simp
  · simp only [if_neg hij]
    field_simp
    ring

/-- The tilted identity for any event, not just a cardinality window. -/
theorem tilt_event {B : Finset (Finset ι)} (hB : B ⊆ I.powerset)
    (hN : ∀ i ∈ I, 0 ≤ N i) (hw : 0 < w) :
    ∑ J ∈ B, mass I (prob N 1) J * w ^ J.card =
      factor I N w * ∑ J ∈ B, mass I (prob N w) J := by
  rw [mul_sum]
  exact sum_congr rfl fun _ h => tilt_atom hN hw (mem_powerset.mp (hB h))

/-- Normalizer for the cardinality tilt. -/
theorem tilt_total (hN : ∀ i ∈ I, 0 ≤ N i) (hw : 0 < w) :
    ∑ J ∈ I.powerset, mass I (prob N 1) J * w ^ J.card = factor I N w := by
  rw [tilt_event (Subset.refl I.powerset) hN hw, total, mul_one]

/-- Uniform variance bound, with the sharp constant for fair bits. -/
theorem variance_le (I : Finset ι) (p : ι → ℝ) :
    ∑ J ∈ I.powerset, mass I p J * ((J.card : ℝ) - ∑ i ∈ I, p i)^2 ≤ (I.card : ℝ) / 4 := by
  rw [variance]
  calc
    _ ≤ ∑ _i ∈ I, (1 : ℝ) / 4 := by
      refine sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (p i - 1/2)]
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- An interval containing the mean with a margin of t on both sides retains
at least 1 - (#I)/(4 t²) of the mass. The endpoints are included. -/
theorem window (p : ι → ℝ) (hp : ∀ i ∈ I, 0 ≤ p i ∧ p i ≤ 1)
    {a b t : ℝ} (ht : 0 < t) (ha : a + t ≤ ∑ i ∈ I, p i) (hb : (∑ i ∈ I, p i) + t ≤ b) :
    1 - (I.card : ℝ) / (4 * t^2) ≤
      ∑ J ∈ I.powerset with a ≤ (J.card : ℝ) ∧ (J.card : ℝ) ≤ b, mass I p J := by
  rw [sum_filter]
  calc
    _ ≤ ∑ J ∈ I.powerset,
        (mass I p J - mass I p J * ((J.card : ℝ) - ∑ i ∈ I, p i)^2 / t^2) := by
      rw [sum_sub_distrib, total, ← sum_div, ← div_div]
      exact sub_le_sub_left (div_le_div_of_nonneg_right (variance_le I p) (sq_nonneg _)) _
    _ ≤ _ := by
      refine sum_le_sum fun J _ => ?_
      have hJ := mass_nonneg p hp J
      split
      · exact sub_le_self _ (by positivity)
      · rename_i h
        have hsq : t^2 ≤ ((J.card : ℝ) - ∑ i ∈ I, p i)^2 := by
          rcases not_and_or.mp h with h|h
          · have h' : (J.card : ℝ) - ∑ i ∈ I, p i ≤ -t := by linarith
            nlinarith
          · have h' : t ≤ (J.card : ℝ) - ∑ i ∈ I, p i := by linarith
            nlinarith
        exact sub_nonpos.mpr ((le_div_iff₀ (by positivity : 0 < t^2)).mpr
          (mul_le_mul_of_nonneg_left hsq hJ))

/-- Quantitative lower bound in the original measure for a cardinality window.
The margin δ is in units of the number of coordinates. -/
theorem tilt_window (hI : 0 < I.card) (hN : ∀ i ∈ I, 0 ≤ N i) (hw : 0 < w)
    {a b δ : ℝ} (hδ : 0 < δ)
    (ha : (a + δ) * I.card ≤ ∑ i ∈ I, prob N w i)
    (hb : (∑ i ∈ I, prob N w i) ≤ (b - δ) * I.card) :
    factor I N w * (1 - 1 / (4 * δ^2 * I.card)) ≤
      ∑ J ∈ I.powerset with a * I.card ≤ (J.card : ℝ) ∧ (J.card : ℝ) ≤ b * I.card,
        mass I (prob N 1) J * w ^ J.card := by
  have hi : (0 : ℝ) < I.card := by exact_mod_cast hI
  have hf : 0 ≤ factor I N w := by
    refine prod_nonneg fun i h => ?_
    have hn := hN i h
    positivity
  rw [tilt_event (filter_subset _ _) hN hw]
  refine mul_le_mul_of_nonneg_left ?_ hf
  have hscale : 1 / (4 * δ^2 * I.card) = (I.card : ℝ) / (4 * (δ * I.card)^2) := by
    field_simp
  rw [hscale]
  exact window (prob N w) (fun i h => prob_bounds (hN i h) hw) (mul_pos hδ hi)
    (by linarith) (by linarith)

end
end GrossCrossings.Directional.SignFiberTilt
