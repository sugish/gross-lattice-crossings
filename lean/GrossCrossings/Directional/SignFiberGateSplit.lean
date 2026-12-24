import GrossCrossings.Directional.SignFiberExactPattern
import GrossCrossings.Directional.SignFiberPinned
import GrossCrossings.Directional.SignFiberPins

/-!
# Splitting a disk-count tail on an exact free-sign layer

The global positive sign can be internal. Switching to any visible
positive sign carries *all* the disk hits bijectively before testing
the threshold on their sum. The external rows share the same primitive
input. Splitting the input into two averages preserves these dependencies.
-/

namespace GrossCrossings.Directional.SignFiberGateSplit

open Finset SignFiberGrid SignFiberVerticalPattern SignFiberDiskEvent SignFiberPinned
  SignFiberPins SignFiberRepresentatives SignFiberHaarPair SignFiberIndependence
  SignFiberTilt SignFiberVerticalSection
open scoped Classical

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Original count with a single global sign pinned. -/
def Y (N : ι → ℕ) (x : ∀ i, Point (N i)) (i : ι) (s β u t₁ t₂ : ℝ) : ℕ :=
  ((pins i).filter (signedHit N x s β u t₁ t₂)).card

/-- Average over all internal primitive points and all external ones,
including each horizontal coordinate with its actual multiplicity. -/
def twoMean (N : ι → ℕ) (J : Finset ι)
    (f : Inside (orders N J) → ↥(outside (orders N Jᶜ)) → ℝ) : ℝ :=
  (∑ y, (∑ x, f y x) / (outside (orders N Jᶜ)).card) / Fintype.card (Inside (orders N J))

theorem average_split (N : ι → ℕ) (J : Finset ι) (f : ↥(event N J) → ℝ) :
    (∑ q, f q) / (event N J).card =
      twoMean N J (fun y x => f (eventEquiv N J (y, x))) := by
  rw [twoMean, ← (eventEquiv N J).sum_comp f, ← Fintype.card_coe (event N J),
    ← Fintype.card_congr (eventEquiv N J), Fintype.sum_prod_type,
    Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, mul_comm, ← div_div, sum_div]

/-- Threshold the sum, not the summands. -/
def rowsMean (N : ι → ℕ) (J : Finset ι) (o : ↥Jᶜ) (s β u t₁ t₂ : ℝ) (n : ℕ) : ℝ :=
  (∑ q : ↥(event N J), if n ≤ ∑ σ ∈ pins o, (diskHits N J σ q.val s β u t₁ t₂).card
    then (1 : ℝ) else 0) / (event N J).card

def rowTail (N : ι → ℕ) (J : Finset ι) (o : ↥Jᶜ)
    (y : Inside (orders N J)) (x : ↥(outside (orders N Jᶜ)))
    (s β u t₁ t₂ : ℝ) (n : ℕ) : ℝ :=
  if n ≤ ∑ σ ∈ pins o, (diskHits N J σ (eventEquiv N J (y, x)).val s β u t₁ t₂).card
    then 1 else 0

theorem rowsMean_eq (N : ι → ℕ) (J : Finset ι) (o : ↥Jᶜ) (s β u t₁ t₂ : ℝ) (n : ℕ) :
    rowsMean N J o s β u t₁ t₂ n =
      twoMean N J (fun y x => rowTail N J o y x s β u t₁ t₂ n) := by
  rw [rowsMean, average_split]
  rfl

/-- Match sums written on a finset with sums on normal representatives. -/
theorem sum_pins {A : Type*} [AddCommMonoid A] (i : ι) (f : (ι → Bool) → A) :
    (∑ σ ∈ pins i, f σ) = ∑ σ : Normal i, f σ.val := by
  let e : ↥(pins i) ≃ Normal i := {
    toFun := fun σ => ⟨σ.val, (mem_filter.mp σ.property).2⟩
    invFun := fun σ => ⟨σ.val, mem_filter.mpr ⟨mem_univ _, σ.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← sum_coe_sort, ← e.sum_comp (fun σ => f σ.val)]
  rfl

/-- The exact total needs neither pairwise coprimality nor separation of
the horizontal rows. Both coordinates of the common shift are killed by two. -/
theorem count_eq (N : ι → ℕ) (x : ∀ i, Point (N i)) (i : ι) (J : Finset ι)
    (o : ↥Jᶜ) (s β u t₁ t₂ : ℝ)
    (h₁ : (2 : ℕ) • (t₁ : Circle) = 0) (h₂ : (2 : ℕ) • (t₂ : Circle) = 0) :
    Y N x i s β u t₁ t₂ = ∑ σ ∈ pins o, (diskHits N J σ x s β u t₁ t₂).card := by
  rw [Y, card_filter, sum_pins, ← (representatives J o i).sum_comp,
    Fintype.sum_prod_type, sum_pins]
  refine sum_congr rfl fun σ _ => ?_
  rw [diskHits, card_filter]
  refine sum_congr rfl fun τ _ => ?_
  exact if_congr (representatives_test o i (σ, τ) _ (signedHit_flip N x s β u t₁ t₂ h₁ h₂))
    rfl rfl

/-- On a primitive atom, summing the genuine globally pinned fiber counts
also recovers the full count when the orders are pairwise coprime. -/
theorem sum_successes (N : ι → ℕ) (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (J : Finset ι) (q : ↥(event N J)) (i : ι) (o : ↥Jᶜ) (y : ↥J → Bool)
    (s β u t₁ t₂ : ℝ) (h₁ : (2 : ℕ) • (t₁ : Circle) = 0)
    (h₂ : (2 : ℕ) • (t₂ : Circle) = 0) :
    (∑ σ : Normal o, successes N J q i o σ y s β u t₁ t₂) =
      Y N q.val i s β u t₁ t₂ := by
  rw [count_eq N q.val i J o s β u t₁ t₂ h₁ h₂, sum_pins]
  exact sum_congr rfl fun σ _ => pinned N hc J q i o σ y s β u t₁ t₂ h₁ h₂

/-- Threshold on the actual primitive grid. -/
def trial (N : ι → ℕ) (i : ι) (s β u t₁ t₂ : ℝ) (n : ℕ) (x : ∀ i, Point (N i)) : ℝ :=
  if n ≤ Y N x i s β u t₁ t₂ then 1 else 0

/-- The joint probability that exactly k coordinates are free and at
least n disk hits occur. The threshold is inclusive. -/
def layer (N : ι → ℕ) (i : ι) (s β u t₁ t₂ : ℝ) (n k : ℕ) : ℝ :=
  uniform (fun x => if (pattern (freeSigns (vertical N)) x).card = k ∧
    n ≤ Y N x i s β u t₁ t₂ then 1 else 0)

theorem conditional_eq (N : ι → ℕ) (J : Finset ι) (f : (∀ i, Point (N i)) → ℝ) :
    SignFiberExactPattern.conditional (freeSigns (vertical N)) J f =
      (∑ q : ↥(event N J), f q.val) / (event N J).card := by
  rw [SignFiberExactPattern.conditional, SignFiberExactPattern.atom_eq, sum_coe_sort]
  rfl

theorem conditional_rows (N : ι → ℕ) (J : Finset ι) (i : ι) (o : ↥Jᶜ)
    (s β u t₁ t₂ : ℝ) (h₁ : (2 : ℕ) • (t₁ : Circle) = 0)
    (h₂ : (2 : ℕ) • (t₂ : Circle) = 0) (n : ℕ) :
    SignFiberExactPattern.conditional (freeSigns (vertical N)) J (trial N i s β u t₁ t₂ n) =
      rowsMean N J o s β u t₁ t₂ n := by
  rw [conditional_eq, rowsMean]
  simp_rw [trial, fun x => count_eq N x i J o s β u t₁ t₂ h₁ h₂]

abbrev Layer (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :=
  ↥((univ : Finset ι).powersetCard k)

/-- The unconditional pattern weights, also valid on the all-free layer. -/
theorem layer_conditional (N : ι → ℕ) (hN : ∀ i, 0 < N i)
    (i : ι) (s β u t₁ t₂ : ℝ) (n k : ℕ) :
    layer N i s β u t₁ t₂ n k =
      ∑ J : Layer ι k, mass univ (probability N) J.val *
        SignFiberExactPattern.conditional (freeSigns (vertical N)) J.val
          (trial N i s β u t₁ t₂ n) := by
  let inst : ∀ j, Nonempty (Point (N j)) := fun j => point_nonempty (hN j)
  let E := freeSigns (vertical N)
  let f := trial N i s β u t₁ t₂ n
  let g (J : Finset ι) : ℝ := if J.card = k then 1 else 0
  have he : layer N i s β u t₁ t₂ n k = uniform (fun x => g (pattern E x) * f x) := by
    unfold layer
    apply congrArg uniform
    funext x
    by_cases h : (pattern (freeSigns (vertical N)) x).card = k <;> simp [g, f, trial, E, h]
  have hset : ((univ : Finset ι).powerset.filter (fun J => J.card = k)) =
      (univ : Finset ι).powersetCard k := by
    ext J
    simp only [mem_filter, mem_powerset, mem_powersetCard]
  rw [he, SignFiberExactPattern.weighted E g f, ← free_probability N hN,
    sum_coe_sort ((univ : Finset ι).powersetCard k) (fun J => mass univ (alpha E) J *
      SignFiberExactPattern.conditional E J f), ← hset, sum_filter]
  refine sum_congr rfl fun J _ => ?_
  by_cases h : J.card = k <;> simp [g, h, E, f]

/-- The external pin can be chosen separately on each proper pattern. -/
def pin {k : ℕ} (hk : k < Fintype.card ι) (J : Layer ι k) : ↥J.valᶜ := by
  have hj := (mem_powersetCard.mp J.property).2
  have hp : J.valᶜ.Nonempty := card_pos.mp (by rw [card_compl, hj]; omega)
  exact ⟨hp.choose, hp.choose_spec⟩

/-- The weighted sum of actual primitive means, preserving the shared
external tuple of every row in the threshold event. -/
theorem layer_rows (N : ι → ℕ) (hN : ∀ i, 0 < N i)
    (i : ι) (s β u t₁ t₂ : ℝ)
    (h₁ : (2 : ℕ) • (t₁ : Circle) = 0) (h₂ : (2 : ℕ) • (t₂ : Circle) = 0)
    (n k : ℕ) (o : ∀ J : Layer ι k, ↥J.valᶜ) :
    layer N i s β u t₁ t₂ n k =
      ∑ J : Layer ι k, mass univ (probability N) J.val *
        rowsMean N J.val (o J) s β u t₁ t₂ n := by
  rw [layer_conditional N hN]
  exact sum_congr rfl fun J _ => congrArg (_ * ·)
    (conditional_rows N J.val i (o J) s β u t₁ t₂ h₁ h₂ n)

theorem layer_split (N : ι → ℕ) (hN : ∀ i, 0 < N i)
    (i : ι) (s β u t₁ t₂ : ℝ)
    (h₁ : (2 : ℕ) • (t₁ : Circle) = 0) (h₂ : (2 : ℕ) • (t₂ : Circle) = 0)
    (n k : ℕ) (hk : k < Fintype.card ι) :
    layer N i s β u t₁ t₂ n k =
      ∑ J : Layer ι k, mass univ (probability N) J.val *
        twoMean N J.val (fun y x => rowTail N J.val (pin hk J) y x s β u t₁ t₂ n) := by
  rw [layer_rows N hN i s β u t₁ t₂ h₁ h₂ n k (pin hk)]
  simp_rw [rowsMean_eq]

end
end GrossCrossings.Directional.SignFiberGateSplit
