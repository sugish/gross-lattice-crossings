import GrossCrossings.Directional.WindowInversion

/-!
# A rank-filtered Weisner recurrence

In the reverse span order, x ⊓ e is the sum of two spaces.
The non-bottom x satisfying x ⊓ e = ⊥ are precisely the generated
hyperplanes avoiding the line e when e represents a line. The recurrence
also holds for a general finite meet-semilattice.
-/

namespace GrossCrossings.Directional.WindowWeisner

open Finset IncidenceAlgebra WindowInversion

variable {P : Type*} [SemilatticeInf P] [OrderBot P]
    [Fintype P] [LocallyFiniteOrder P] [DecidableEq P] [DecidableLE P]

theorem weisner (e y : P) :
    ∑ x ∈ univ.filter (fun x => x ⊓ e = ⊥), mu ℤ x y =
      if y ≤ e then mu ℤ ⊥ y else 0 := by
  let f := fun z : P => if z ≤ e then mu ℤ ⊥ z else 0
  let g := fun z : P => if z ⊓ e = ⊥ then (1 : ℤ) else 0
  have hg : ∀ z, g z = ∑ x ∈ Iic z, f x := by
    intro z
    have he : ((Iic z).filter fun x => x ≤ e) = Icc ⊥ (z ⊓ e) := by
      ext x
      simp [le_inf_iff]
    unfold g f
    rw [← sum_filter, he, sum_Icc_mu_right]
    simp [eq_comm]
  have hm := moebius_inversion_bot f g hg y
  change _ = f y
  rw [hm, sum_filter]
  unfold g
  simp only [mul_ite, mul_one, mul_zero]
  symm
  refine sum_subset (subset_univ _) fun x _ hx => ?_
  rw [apply_eq_zero_of_not_le (show ¬ x ≤ y by simpa using hx)]
  simp

def avoiding (e : P) : Finset P :=
  (univ.filter fun x => x ⊓ e = ⊥).erase ⊥

def quotientWeight (r : P → ℕ) (j : ℕ) (e : P) : ℤ :=
  ∑ y ∈ (univ.filter fun y => j ≤ r y).filter (fun y => y ≤ e), mu ℤ ⊥ y

theorem recurrence (r : P → ℕ) (j : ℕ) (e : P) :
    weight r j ⊥ = quotientWeight r j e - ∑ x ∈ avoiding e, weight r j x := by
  have h : (⊥ : P) ∈ univ.filter (fun x => x ⊓ e = ⊥) := by simp
  rw [eq_sub_iff_add_eq, avoiding, add_sum_erase _ _ h]
  unfold weight quotientWeight
  rw [sum_comm, sum_filter (p := fun y => y ≤ e)]
  exact sum_congr rfl fun y _ => weisner e y

/-- A lower bound for the signed top coefficient from signed bounds
on all avoiding hyperplanes and the quotient. At j=1 set q = 0. -/
theorem signed_lower (r : P → ℕ) {n j : ℕ} (hj : j < n) (e : P)
    (q a : ℤ) (hq : q ≤ (-1 : ℤ)^(n-j) * quotientWeight r j e)
    (ha : ∀ x ∈ avoiding e, a ≤ (-1 : ℤ)^(n-1-j) * weight r j x) :
    q + (avoiding e).card * a ≤ (-1 : ℤ)^(n-j) * weight r j ⊥ := by
  rw [recurrence r j e, mul_sub, sub_eq_add_neg]
  refine add_le_add hq ?_
  rw [mul_sum, ← sum_neg_distrib]
  have h : ((avoiding e).card : ℤ) * a = ∑ _x ∈ avoiding e, a := by
    simp
  rw [h]
  refine sum_le_sum fun x hx => ?_
  rw [show n - j = n - 1 - j + 1 by omega, pow_succ, mul_neg_one, neg_mul, neg_neg]
  exact ha x hx

theorem binomial_lower (r : P → ℕ) {n j k : ℕ} (hj : 1 ≤ j) (hjn : j < n)
    (e : P) (hk : k+1 ≤ (avoiding e).card)
    (hq : (if j = 1 then 0 else ((n-2).choose (j-2) : ℤ)) ≤
      (-1 : ℤ)^(n-j) * quotientWeight r j e)
    (ha : ∀ x ∈ avoiding e, ((n-2).choose (j-1) : ℤ) ≤
      (-1 : ℤ)^(n-1-j) * weight r j x) :
    ((n-1).choose (j-1) : ℤ) + k * ((n-2).choose (j-1) : ℤ) ≤
       (-1 : ℤ)^(n-j) * weight r j ⊥ := by
  refine le_trans ?_ (signed_lower r hjn e _ _ hq ha)
  have h : ((k : ℤ)+1) * ((n-2).choose (j-1) : ℤ) ≤
      ((avoiding e).card : ℤ) * ((n-2).choose (j-1) : ℤ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
  refine le_trans ?_ (add_le_add (le_refl _) h)
  by_cases h1 : j = 1
  · simp [h1, add_comm]
  rw [if_neg h1, show n - 1 = n - 2 + 1 by omega,
    show j - 1 = j - 2 + 1 by omega, Nat.choose_succ_succ, Nat.cast_add]
  exact le_of_eq (by ring)

end GrossCrossings.Directional.WindowWeisner
