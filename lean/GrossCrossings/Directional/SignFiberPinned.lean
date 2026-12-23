import GrossCrossings.Directional.SignFiberDiskEvent
import GrossCrossings.Directional.SignFiberFlip

/-!
# Counting a vertical fiber with the global pin

A full primitive tuple determines its own free-sign pattern. A shift
killed by two makes the actual disk predicate invariant under reversal.
Thus the factorial count of successes in one fiber can be computed using
all internal signs, even if the global pin is an internal coordinate.
-/

namespace GrossCrossings.Directional.SignFiberPinned

open Finset SignFiberGrid SignFiberDiskEvent SignFiberHaarPair SignFiberFlip
open SignFiberIndependence SignFiberVerticalPattern SignFiberRepresentatives

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem reverse_coord (σ : ι → Bool) (f : ι → ℝ) (t : ℝ)
    (ht : (2 : ℕ) • (t : Circle) = 0) :
    ((t + signed (SignFiberCRT.flip σ) f : ℝ) : Circle) =
      ((-(t + signed σ f) : ℝ) : Circle) := by
  rw [AddCircle.coe_neg, AddCircle.coe_add, AddCircle.coe_add, coe_signed, coe_signed]
  exact SignFiberCRT.vertical_flip (t : Circle) ht (fun i => ↑(f i)) σ

omit [DecidableEq ι] in
theorem signedHit_flip (N : ι → ℕ) (x : ∀ i, Point (N i))
    (s β u t₁ t₂ : ℝ) (h₁ : (2 : ℕ) • (t₁ : Circle) = 0) (h₂ : (2 : ℕ) • (t₂ : Circle) = 0)
    (σ : ι → Bool) :
    signedHit N x s β u t₁ t₂ (SignFiberCRT.flip σ) ↔ signedHit N x s β u t₁ t₂ σ :=
  (hit_congr (reverse_coord σ (fun i => a (x i)) t₁ h₁)
    (reverse_coord σ (fun i => b (x i)) t₂ h₂)).trans hit_neg

theorem pattern_iff (N : ι → ℕ) (J : Finset ι) (q : ↥(event N J)) (i : ι) :
    i ∈ J ↔ (2 : ℕ) • vertical N i (q.val i) = 0 := by
  have h := q.property
  simp only [event, mem_filter, mem_univ, true_and, Finset.ext_iff, pattern, freeSigns] at h
  exact (h i).symm

/-- Global positive pin, the same vertical fiber up to sign, and a disk hit. -/
def successes (N : ι → ℕ) (J : Finset ι) (q : ↥(event N J)) (i : ι) (o : ↥Jᶜ)
    (σ : Normal o) (y : ↥J → Bool) (s β u t₁ t₂ : ℝ) : ℕ :=
  Nat.card {τ : ι → Bool // τ i = true ∧
    SignFiberCRT.SameFiber (t₂ : Circle) (fun j => vertical N j (q.val j))
      τ (combine J σ.val y) ∧ signedHit N q.val s β u t₁ t₂ τ}

theorem pinned (N : ι → ℕ) (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (J : Finset ι) (q : ↥(event N J)) (i : ι) (o : ↥Jᶜ) (σ : Normal o) (y : ↥J → Bool)
    (s β u t₁ t₂ : ℝ) (h₁ : (2 : ℕ) • (t₁ : Circle) = 0) (h₂ : (2 : ℕ) • (t₂ : Circle) = 0) :
    successes N J q i o σ y s β u t₁ t₂ =
      (diskHits N J σ.val q.val s β u t₁ t₂).card := by
  have hb (j : ι) : N j • vertical N j (q.val j) = 0 := by
    by_cases hj : N j = 0
    · rw [hj, zero_smul]
    · exact (multiple_zero (Nat.pos_of_ne_zero hj) (q.val j) (N j)).mpr (dvd_mul_right _ _)
  exact successful_finset h₂ N hc hb (pattern_iff N J q) o i σ y
    (signedHit N q.val s β u t₁ t₂) (signedHit_flip N q.val s β u t₁ t₂ h₁ h₂)
    _ (mem_diskHits N J σ.val q.val s β u t₁ t₂)

/-- Sum of ordered tuples contained in a single fiber, with no cross-fiber terms. -/
theorem sum_desc (N : ι → ℕ) (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (J : Finset ι) (q : ↥(event N J)) (i : ι) (o : ↥Jᶜ) (y : ↥J → Bool)
    (s β u t₁ t₂ : ℝ) (h₁ : (2 : ℕ) • (t₁ : Circle) = 0) (h₂ : (2 : ℕ) • (t₂ : Circle) = 0)
    (r : ℕ) :
    (∑ σ : Normal o, (successes N J q i o σ y s β u t₁ t₂).descFactorial r) =
      ∑ σ : Normal o, (diskHits N J σ.val q.val s β u t₁ t₂).card.descFactorial r := by
  exact sum_congr rfl fun σ _ => congrArg (fun n : ℕ => n.descFactorial r)
    (pinned N hc J q i o σ y s β u t₁ t₂ h₁ h₂)

/-- The conditional average of the globally pinned sum is the sum of the
fixed-external-row disk means. Each event tuple keeps its multiplicity. -/
theorem mean_desc (N : ι → ℕ) (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (J : Finset ι) (i : ι) (o : ↥Jᶜ) (y : ↥J → Bool)
    (s β u t₁ t₂ : ℝ) (h₁ : (2 : ℕ) • (t₁ : Circle) = 0) (h₂ : (2 : ℕ) • (t₂ : Circle) = 0)
    (r : ℕ) :
    (∑ q : ↥(event N J),
      ((∑ σ : Normal o, (successes N J q i o σ y s β u t₁ t₂).descFactorial r : ℕ) : ℝ) /
        ((2 : ℝ) ^ J.card) ^ r) / (event N J).card =
      ∑ σ : Normal o, diskMean N J σ.val s β u t₁ t₂ r := by
  simp_rw [fun q => sum_desc N hc J q i o y s β u t₁ t₂ h₁ h₂ r, Nat.cast_sum, diskMean, sum_div]
  rw [sum_comm]

end
end GrossCrossings.Directional.SignFiberPinned
