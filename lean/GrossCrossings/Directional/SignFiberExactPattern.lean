import GrossCrossings.Directional.SignFiberGrid

/-!
# Arbitrary observables on exact free-sign patterns

The observable need not be a function of the free set. Restricting the
sample to an exact pattern selects a product of local events and their
complements. Its conditional mean multiplies the pattern probability,
including on the exceptional all-free event.
-/

namespace GrossCrossings.Directional.SignFiberExactPattern

open Finset SignFiberIndependence SignFiberTilt SignFiberGrid
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]

/-- A product set in which exactly the indices of J realize their local events. -/
def atom (E : ∀ i, Finset (Ω i)) (J : Finset ι) : Finset (∀ i, Ω i) :=
  Fintype.piFinset (fun i => if i ∈ J then E i else (E i)ᶜ)

theorem atom_eq (E : ∀ i, Finset (Ω i)) (J : Finset ι) :
    atom E J = univ.filter fun x => pattern E x = J := by
  ext x
  rw [atom, Fintype.mem_piFinset, mem_filter, and_iff_right (mem_univ _)]
  constructor
  · intro h
    ext i
    by_cases hi : i ∈ J <;> simpa [pattern, hi] using h i
  · intro h i
    by_cases hi : i ∈ J
    · rw [if_pos hi]
      exact (mem_filter.mp (show i ∈ pattern E x by rwa [h])).2
    · rw [if_neg hi, mem_compl]
      exact fun hx => hi (h ▸ (show i ∈ pattern E x from mem_filter.mpr ⟨mem_univ _, hx⟩))

/-- Zero by convention on empty atoms, which have zero mass. -/
def conditional (E : ∀ i, Finset (Ω i)) (J : Finset ι) (f : (∀ i, Ω i) → ℝ) : ℝ :=
  (∑ x ∈ atom E J, f x) / (atom E J).card

variable [∀ i, Nonempty (Ω i)]

/-- Disintegration with an arbitrary integrand, including pattern-dependent tests. -/
theorem weighted (E : ∀ i, Finset (Ω i)) (g : Finset ι → ℝ) (f : (∀ i, Ω i) → ℝ) :
    uniform (fun x => g (pattern E x) * f x) =
      ∑ J ∈ univ.powerset, mass univ (alpha E) J * g J * conditional E J f := by
  have h : ∀ x ∈ univ, pattern E x ∈ univ.powerset :=
    fun x _ => mem_powerset.mpr (subset_univ _)
  rw [uniform, ← sum_fiberwise_of_maps_to h, sum_div]
  refine sum_congr rfl fun J _ => ?_
  have hsum : (∑ x ∈ univ.filter (fun x => pattern E x = J), g (pattern E x) * f x) =
      g J * ∑ x ∈ atom E J, f x := by
    rw [mul_sum, atom_eq]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [hsum, ← pattern_probability E J, ← atom_eq, conditional]
  by_cases hzero : atom E J = ∅
  · simp [hzero]
  · have hm : ((atom E J).card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hzero)
    have hp : (Fintype.card (∀ i, Ω i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    field_simp

/-- The all-free correction retains the mean of the test on that atom. -/
theorem replace_full (E : ∀ i, Finset (Ω i)) (w c : ℝ) (f : (∀ i, Ω i) → ℝ) :
    uniform (fun x => (if pattern E x = univ then c else w ^ (pattern E x).card) * f x) =
      (∑ J ∈ univ.powerset, mass univ (alpha E) J * w ^ J.card * conditional E J f) -
        (w ^ Fintype.card ι - c) * (∏ i, alpha E i) * conditional E univ f := by
  rw [weighted E (fun J => if J = univ then c else w ^ J.card)]
  have hstep (J : Finset ι) :
      mass univ (alpha E) J * (if J = univ then c else w ^ J.card) * conditional E J f =
        mass univ (alpha E) J * w ^ J.card * conditional E J f -
          if J = univ then (w ^ Fintype.card ι - c) * (∏ i, alpha E i) *
            conditional E univ f else 0 := by
    by_cases h : J = univ
    · subst J
      have hu : mass univ (alpha E) univ = ∏ i, alpha E i := by simp [mass]
      rw [if_pos rfl, if_pos rfl, hu, card_univ]
      ring
    · rw [if_neg h, if_neg h, sub_zero]
  simp_rw [hstep]
  rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_powerset.mpr (subset_refl _))]

/-- The actual normalized fiber size weights the statistic f on primitive
grids. Neither the values of f inside each pattern nor its correlation with
the all-free event are assumed. For arrival order r set n = r - 1. -/
theorem weighted_grid (N : ι → ℕ) (hN : ∀ i, 0 < N i)
    (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (t : AddCircle (1 : ℝ)) (ht : (2 : ℕ) • t = 0)
    (τ : ι → Bool) (i : ι) (n : ℕ) (f : (∀ i, Point (N i)) → ℝ) :
    let w := (2 : ℝ) ^ n
    let a := probability N
    let E := freeSigns (vertical N)
    uniform (fun x => (fiberSize t (vertical N) τ i x : ℝ) ^ n * f x) =
      (∑ J ∈ univ.powerset, mass univ a J * w ^ J.card * conditional E J f) -
        (w ^ Fintype.card ι - w ^ (Fintype.card ι - 1)) * (∏ j, a j) * conditional E univ f := by
  let inst : ∀ j, Nonempty (Point (N j)) := fun j => point_nonempty (hN j)
  dsimp only
  rw [← free_probability N hN, ← replace_full]
  apply congrArg uniform
  funext x
  rw [fiberSize_eq t ht (vertical N) N hc (killed N hN) τ i x]
  split <;> rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm, pow_mul]

end

end GrossCrossings.Directional.SignFiberExactPattern
