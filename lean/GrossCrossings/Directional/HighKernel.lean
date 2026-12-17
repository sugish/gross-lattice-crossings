import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Quotient multiplicities of a finite set

The counting estimates only require a group. For a finite group the
kernel has mass |D|² and energy at most |D|³. Its transform at a
unitary character is a squared absolute value, by taking ψ to be
the conjugate character in the final identity.
-/

open Finset

namespace GrossCrossings.Directional.HighKernel
noncomputable section

variable {G : Type*} [Group G] [DecidableEq G]

def count (D : Finset G) (e : G) : ℕ :=
  ((D ×ˢ D).filter fun p => p.1 / p.2 = e).card

/-- The second coordinate determines the first, a = e * b. -/
theorem count_eq (D : Finset G) (e : G) :
    count D e = (D.filter fun b => e * b ∈ D).card := by
  unfold count
  refine card_bij' (fun p _ => p.2) (fun b _ => (e * b, b)) ?_ ?_ ?_ (by intros; rfl)
  · intro p hp
    obtain ⟨hpD, hq⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hpD
    exact mem_filter.mpr ⟨hb, (div_eq_iff_eq_mul.mp hq) ▸ ha⟩
  · intro b hb
    obtain ⟨hbD,he⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_product.mpr ⟨he,hbD⟩, mul_div_cancel_right _ _⟩
  · intro p hp
    exact Prod.ext (div_eq_iff_eq_mul.mp (mem_filter.mp hp).2).symm rfl

theorem upper (D : Finset G) (e : G) : count D e ≤ D.card := by
  rw [count_eq]
  exact card_filter_le _ _

theorem lower {E D : Finset G} (hsub : E ⊆ D)
    (hprod : ∀ e ∈ E, ∀ x ∈ E, e * x ∈ D) (e : G) (he : e ∈ E) :
    E.card ≤ count D e := by
  rw [count_eq]
  exact card_le_card fun x hx => mem_filter.mpr ⟨hsub hx, hprod e he x hx⟩

theorem mass [Fintype G] (D : Finset G) : ∑ e, count D e = D.card ^ 2 := by
  unfold count
  rw [sum_card_fiberwise_eq_card_filter (D ×ˢ D) univ (fun p => p.1 / p.2)]
  simp [card_product, sq]

/-- A restriction of the energy bound also works in infinite groups. -/
theorem restricted_energy (D T : Finset G) : ∑ e ∈ T, count D e ^ 2 ≤ D.card ^ 3 := by
  have hm : ∑ e ∈ T, count D e ≤ D.card ^ 2 := by
    unfold count
    rw [sum_card_fiberwise_eq_card_filter (D ×ˢ D) T (fun p => p.1 / p.2)]
    exact (card_filter_le _ _).trans_eq (by rw [card_product, sq])
  calc
    _ ≤ ∑ e ∈ T, count D e * D.card :=
      sum_le_sum fun e _ => by rw [sq]; exact Nat.mul_le_mul_left _ (upper D e)
    _ = (∑ e ∈ T, count D e) * D.card := (sum_mul _ _ _).symm
    _ ≤ D.card ^ 2 * D.card := Nat.mul_le_mul_right _ hm
    _ = _ := (pow_succ _ 2).symm

theorem energy [Fintype G] (D : Finset G) : ∑ e, count D e ^ 2 ≤ D.card ^ 3 :=
  restricted_energy D univ

theorem transform [Fintype G] {R : Type*} [CommSemiring R] (D : Finset G)
    (χ ψ : G → R) (h : ∀ a b, χ (a / b) = χ a * ψ b) :
    ∑ e, (count D e : R) * χ e = (∑ a ∈ D, χ a) * (∑ b ∈ D, ψ b) := by
  calc
    _ = ∑ e, ∑ p ∈ (D ×ˢ D).filter (fun p => p.1 / p.2 = e), χ (p.1 / p.2) := by
      refine sum_congr rfl fun e _ => ?_
      unfold count
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun p hp => congrArg χ (mem_filter.mp hp).2.symm
    _ = ∑ p ∈ D ×ˢ D, χ (p.1 / p.2) :=
      sum_fiberwise (D ×ˢ D) (fun p => p.1 / p.2) _
    _ = _ := by simp_rw [sum_product, h, ← mul_sum, ← sum_mul]

open scoped Pointwise

/-- The translate need only lie in D. Its multiplier need not lie in E. -/
theorem lower_translate {E D : Finset G} {η : G} (hsub : E ⊆ D)
    (hprod : ∀ x ∈ E, η * x ∈ D) : E.card ≤ count D η := by
  rw [count_eq]
  exact card_le_card fun x hx => mem_filter.mpr ⟨hsub hx, hprod x hx⟩

/-- The buffer B = E²/E and D = B E used for the coloured translates. -/
theorem packet_lower {E : Finset G} (h1 : 1 ∈ E) {η : G} (hη : η ∈ E ^ 2 / E) :
    E.card ≤ count ((E ^ 2 / E) * E) η := by
  have hb : 1 ∈ E ^ 2 / E := by
    simpa using Finset.div_mem_div (Finset.one_mem_pow (n := 2) h1) h1
  refine lower_translate ?_ (fun x hx => Finset.mul_mem_mul hη hx)
  intro x hx
  simpa using Finset.mul_mem_mul hb hx

theorem count_pos_iff {D : Finset G} {η : G} : 0 < count D η ↔ η ∈ D / D := by
  unfold count
  rw [card_pos, Finset.mem_div]
  constructor
  · rintro ⟨⟨a, b⟩, hp⟩
    obtain ⟨hD, heq⟩ := mem_filter.mp hp
    exact ⟨a, (mem_product.mp hD).1, b, (mem_product.mp hD).2, heq⟩
  · rintro ⟨a, ha, b, hb, heq⟩
    exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩, heq⟩⟩

theorem transform_support [Fintype G] {R : Type*} [CommSemiring R] (D : Finset G)
    (χ ψ : G → R) (h : ∀ a b, χ (a / b) = χ a * ψ b) :
    ∑ η ∈ D / D, (count D η : R) * χ η = (∑ a ∈ D, χ a) * (∑ b ∈ D, ψ b) := by
  rw [← transform D χ ψ h]
  refine sum_subset (subset_univ _) ?_
  intro η _ he
  have hz : count D η = 0 := Nat.eq_zero_of_not_pos (mt count_pos_iff.mp he)
  simp [hz]

end
end GrossCrossings.Directional.HighKernel
