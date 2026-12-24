import GrossCrossings.Directional.WindowAmplification
import GrossCrossings.Directional.ThreePrefix

/-!
# From pattern correction to uniform marks on every observed subtuple

S records those observed points outside the plane. O and U are the
observed and hidden index sets. The numerator counts a cylinder of
patterns. Uniform choice within each pattern divides by the product
of the observed cell sizes. We prove that the resulting probability of
each prescribed tuple of marks is independent of S. The gain is arbitrary
as long as the construction supplies nonnegative masses.
-/

namespace GrossCrossings.Directional.WindowLift

noncomputable section

open Finset WindowMarks

def partition (w : ℕ → ℝ) (I : Finset ℕ) := ∏ i ∈ I, (1 + w i)

theorem projected {w : ℕ → ℝ} (hw : ∀ i, 0 < w i)
    (A : ℝ) (d : ℕ) {S O U : Finset ℕ}
    (hS : S ⊆ O) (hOU : Disjoint O U) (hh : d < U.card) :
    (∑ T ∈ U.powerset, (base w (S ∪ T) + A * correction d (S ∪ T).card)) /
      partition w (O ∪ U) = base w S / partition w O := by
  have hsu := Disjoint.mono_left hS hOU
  have hc : (∑ T ∈ U.powerset, correction d (S ∪ T).card) = 0 := by
    rw [← cancel U d S.card hh]
    refine sum_congr rfl fun T ht => ?_
    rw [card_union_of_disjoint (Disjoint.mono_right (mem_powerset.mp ht) hsu)]
  have he : (∑ T ∈ U.powerset, base w (S ∪ T)) = base w S * partition w U := by
    unfold partition
    rw [prod_one_add, mul_sum]
    refine sum_congr rfl fun T ht => ?_
    exact prod_union (Disjoint.mono_right (mem_powerset.mp ht) hsu)
  have hp : 0 < partition w U :=
    prod_pos fun i _ => add_pos zero_lt_one (hw i)
  have hz : partition w (O ∪ U) = partition w O * partition w U :=
    prod_union hOU
  rw [sum_add_distrib, ← mul_sum, hc, mul_zero, add_zero, he, hz,
    mul_div_mul_right _ _ hp.ne']

/-- Inside counts are I and outside counts are V. Every specified
coordinate in the observed subtuple has the full product atom probability. -/
theorem uniform_tuple {w I V : ℕ → ℝ} (hw : ∀ i, 0 < w i)
    (hi : ∀ i, 0 < I i) (hv : ∀ i, V i = I i * w i)
    (A : ℝ) (d : ℕ) {S O U : Finset ℕ}
    (hS : S ⊆ O) (hOU : Disjoint O U) (hh : d < U.card) :
    ((∑ T ∈ U.powerset, (base w (S ∪ T) + A * correction d (S ∪ T).card)) /
      partition w (O ∪ U)) / (∏ i ∈ O, if i ∈ S then V i else I i) =
        1 / ∏ i ∈ O, (I i + V i) := by
  rw [projected hw A d hS hOU hh]
  have he : (∏ i ∈ O, if i ∈ S then V i else I i) = (∏ i ∈ O, I i) * base w S := by
    have ha : base w S = ∏ i ∈ O, if i ∈ S then w i else 1 := by
      rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr hS]
      rfl
    rw [ha, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    split
    · exact hv i
    · simp
  have ht : (∏ i ∈ O, (I i + V i)) = (∏ i ∈ O, I i) * partition w O := by
    unfold partition
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [hv, mul_add, mul_one]
  have hp : 0 < base w S := prod_pos fun i _ => hw i
  have hz : 0 < partition w O :=
    prod_pos fun i _ => add_pos zero_lt_one (hw i)
  have hI : 0 < ∏ i ∈ O, I i := prod_pos fun i _ => hi i
  rw [he, ht]
  field_simp

def odds (q : ℕ → ℝ) (i : ℕ) := q i ^ 2 / (q i + 1)

/-- The actual inside and outside cardinalities for the prime-order
marks. Every pattern of a fixed observed point tuple gives exactly
the same cylinder probability, even for the enlarged coefficient. -/
theorem uniform_plane {q : ℕ → ℝ} (hq : ∀ i, 3 ≤ q i)
    (A : ℝ) (d : ℕ) {S O U : Finset ℕ}
    (hS : S ⊆ O) (hOU : Disjoint O U) (hh : d < U.card) :
    ((∑ T ∈ U.powerset, (base (odds q) (S ∪ T) + A * correction d (S ∪ T).card)) /
      partition (odds q) (O ∪ U)) /
      (∏ i ∈ O, if i ∈ S then q i ^ 3 - q i ^ 2 else q i ^ 2 - 1) =
        1 / ∏ i ∈ O, (q i ^ 3 - 1) := by
  have hw (i : ℕ) : 0 < odds q i := by
    have hp : 0 < q i := by linarith [hq i]
    unfold odds
    positivity
  have hi (i : ℕ) : 0 < q i ^ 2 - 1 := by nlinarith [hq i]
  have hv (i : ℕ) : q i ^ 3 - q i ^ 2 = (q i ^ 2 - 1) * odds q i := by
    have hp : 0 < q i := by linarith [hq i]
    unfold odds
    field_simp
    ring
  rw [uniform_tuple (I := fun i => q i^2 - 1) (V := fun i => q i^3 - q i^2)
    hw hi hv A d hS hOU hh]
  have he (i : ℕ) : q i ^ 2 - 1 + (q i ^ 3 - q i ^ 2) = q i ^ 3 - 1 := by ring
  simp only [he]

open WindowAmplification

def q (i : ℕ) : ℝ := ThreePrefix.oddPrime i

theorem odd_order (i : ℕ) : 2*i + 3 ≤ ThreePrefix.oddPrime i := by
  have hodd (j : ℕ) := (ThreePrefix.oddPrime_prime j).odd_of_ne_two
    (show ThreePrefix.oddPrime j ≠ 2 from by have := ThreePrefix.oddPrime_ge j; omega)
  have hmono : StrictMono ThreePrefix.oddPrime := fun _ _ hij =>
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.succ_lt_succ hij)
  induction i with
  | zero => exact ThreePrefix.oddPrime_ge 0
  | succ i ih =>
    obtain ⟨a, ha⟩ := hodd i
    obtain ⟨b, hb⟩ := hodd i.succ
    have he := hmono (Nat.lt_succ_self i)
    rw [ha, hb] at he
    rw [ha] at ih
    rw [hb]
    omega

theorem q_ge (i : ℕ) : 3 ≤ q i := by
  unfold q
  exact_mod_cast ThreePrefix.oddPrime_ge i

theorem odds_growth (i : ℕ) : 2 * ((i:ℝ) + 1) ≤ odds q i := by
  apply plane_odds
  unfold q
  exact_mod_cast odd_order i

theorem odds_monotone : Monotone (odds q) := by
  intro i j hij
  have hmono : StrictMono ThreePrefix.oddPrime := fun _ _ h =>
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.succ_lt_succ h)
  have hi : 0 < q i := by linarith [q_ge i]
  have hj : 0 < q j := by linarith [q_ge j]
  have he : q i ≤ q j := Nat.cast_le.mpr (hmono.monotone hij)
  unfold odds
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hp := mul_nonneg (sub_nonneg.mpr he) (by positivity : 0 ≤ q i * q j + q i + q j)
  linarith

/-- Normalized law on outside patterns, with actual consecutive odd primes. -/
def law (U : Finset ℕ) (d : ℕ) (S : Finset ℕ) :=
  mass (odds q) d S / partition (odds q) U

theorem partition_pos (U : Finset ℕ) : 0 < partition (odds q) U := by
  apply prod_pos
  intro i _
  have hu : 0 < odds q i := lt_of_lt_of_le (by positivity) (odds_growth i)
  positivity

/-- The amplified law is a probability, retains half the product component,
and gives strictly more mass to the empty pattern than the product law. -/
theorem prime_law {U : Finset ℕ} {d : ℕ} (hd : d < U.card) :
    (∑ S ∈ U.powerset, law U d S) = 1 ∧
    (∀ S, 0 < law U d S ∧
      (base (odds q) S / 2) / partition (odds q) U ≤ law U d S) ∧
    1 / partition (odds q) U < law U d ∅ := by
  have hp := partition_pos U
  unfold law
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.sum_div, total (odds q) d hd]
    exact div_self hp.ne'
  · intro S
    have he := div_le_div_of_nonneg_right (dominates odds_growth odds_monotone d S) hp.le
    exact ⟨(div_pos (half_pos (base_pos odds_growth S)) hp).trans_le he, he⟩
  · rw [boost_empty]
    exact div_lt_div_of_pos_right (lt_add_of_pos_right _
      (half_pos (base_pos odds_growth _))) hp

/-- The probability of a fixed tuple of prescribed observed marks.
S is the subset of O outside the plane, and the conditional choices
within each pattern are uniform. All hidden patterns are summed out. -/
theorem prime_tuple {S O U : Finset ℕ} {d : ℕ}
    (hS : S ⊆ O) (hOU : Disjoint O U) (hh : d < U.card) :
    (∑ T ∈ U.powerset, law (O ∪ U) d (S ∪ T)) /
      (∏ i ∈ O, if i ∈ S then q i ^ 3 - q i ^ 2 else q i ^ 2 - 1) =
        1 / ∏ i ∈ O, (q i ^ 3 - 1) := by
  unfold law
  rw [← Finset.sum_div]
  exact uniform_plane q_ge (gain (odds q) (d+1)) d hS hOU hh

end

end GrossCrossings.Directional.WindowLift
