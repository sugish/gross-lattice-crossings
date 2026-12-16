import GrossCrossings.Directional.OrderCompare

/-!
# Intrinsic cutoffs over all maximal orders of a fixed algebra

Both the predicate and the cutoff below are expressed only in terms
of the algebra, its maximal orders and their signed primitive Gross
elements. A single order with a trace basis gives the upper bound.
For equality with the matrix cutoff we use the abstract isomorphism
condition RationalClass. This is the remaining classification input.
-/

open Filter
namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderSubring
noncomputable section

variable {p B : ℕ} {S T : Subring H} {A : Subalgebra ℚ H}

/-- All ordered pairs of maximal orders, excluding conjugacy by units
of the specified rational algebra itself. -/
def MaximalCovers (A : Subalgebra ℚ H) (B : ℕ) : Prop :=
  ∀ S T : Subring H, MaximalIn A S → MaximalIn A T →
    ¬ InAlgebraConjugate A S T → ∃ n : ℤ, 0 < n ∧ n ≤ (B:ℤ) ∧ reps T n < reps S n

def maximalMaximum (A : Subalgebra ℚ H) : ℕ :=
  sInf {B : ℕ | MaximalCovers A B}

/-- One reference order determines the trace determinant of every
maximal order, and the determinant condition is also sufficient. -/
theorem maximal_iff_trace (hp : p.Prime) (O : TraceBasis p S) :
    MaximalIn (Algebra.adjoin ℚ (S : Set H)) T ↔
      T ≤ (Algebra.adjoin ℚ (S : Set H)).toSubring ∧ Nonempty (TraceBasis p T) := by
  constructor
  · intro h
    refine ⟨?_,trace_of_maximal hp O h⟩
    rw [← h.2.1]
    exact fun _ ht => Algebra.subset_adjoin ht
  rintro ⟨ht,⟨U⟩⟩
  rw [← same_algebra O U ht]
  exact trace_maximal hp U

theorem maximal_iff_rational (hp : p.Prime) (O : TraceBasis p S)
    (hA : Algebra.adjoin ℚ (S : Set H) = A) :
    MaximalCovers A B ↔ RationalCovers p B A := by
  subst A
  constructor
  · intro h T U ht hu hT hU
    exact h T U ((maximal_iff_trace hp O).mpr ⟨ht,hT⟩)
      ((maximal_iff_trace hp O).mpr ⟨hu,hU⟩)
  intro h T U hT hU
  obtain ⟨ht,hT'⟩ := (maximal_iff_trace hp O).mp hT
  obtain ⟨hu,hU'⟩ := (maximal_iff_trace hp O).mp hU
  exact h T U ht hu hT' hU'

/-- No isomorphism classification is needed for the one-sided upper bound. -/
theorem maximal_upper (hp : p.Prime) (hs : 1468408 ≤ p) (O : TraceBasis p S) :
    MaximalCovers (Algebra.adjoin ℚ (S : Set H)) ((8*p+121)/23) := by
  have : FiniteDimensional ℚ (Algebra.adjoin ℚ (S : Set H)) :=
    Module.Finite.of_basis (rationalBasis O)
  exact (maximal_iff_rational hp O rfl).mpr (rational_upper _ hp hs)

/-- For large primes the fixed algebra has a reference model as soon
as it meets the abstract classification condition. -/
theorem maximal_model (hp : p.Prime) (hs : 1468408 ≤ p) (hc : RationalClass p A) :
    ∃ S : Subring H, Nonempty (TraceBasis p S) ∧ Algebra.adjoin ℚ (S : Set H) = A := by
  obtain ⟨S,_,⟨O⟩,_⟩ := type_attained hp hs
  obtain ⟨e⟩ := hc S ⟨O⟩
  obtain ⟨U,hu,⟨V⟩,_⟩ := copy_in hp.pos O e
  have : FiniteDimensional ℚ A := Module.Finite.of_basis ((rationalBasis O).map e.toLinearEquiv)
  have hr : Module.finrank ℚ A = 4 := e.toLinearEquiv.finrank_eq.symm.trans (rational_finrank O)
  have hh : (Algebra.adjoin ℚ (U : Set H)).toSubmodule = A.toSubmodule :=
    Submodule.eq_of_le_of_finrank_le (Algebra.adjoin_le hu : Algebra.adjoin ℚ (U : Set H) ≤ A)
      (le_of_eq (hr.trans (rational_finrank V).symm))
  exact ⟨U,⟨V⟩,Subalgebra.toSubmodule_injective hh⟩

theorem maximal_iff_type (hp : p.Prime) (hs : 1468408 ≤ p) (hc : RationalClass p A) :
    MaximalCovers A B ↔ TypeCovers p B := by
  obtain ⟨S,⟨O⟩,hS⟩ := maximal_model hp hs hc
  exact (maximal_iff_rational hp O hS).trans (rational_iff_type hp.pos hc)

theorem maximal_eq_matrix (hp : p.Prime) (hs : 1468408 ≤ p) (hc : RationalClass p A) :
    maximalMaximum A = matrixMaximum p := by
  rw [← type_eq_matrix hp.pos]
  unfold maximalMaximum typeMaximum
  congr 1
  ext B
  exact maximal_iff_type hp hs hc

theorem maximal_attained (hp : p.Prime) (hs : 1468408 ≤ p) (hc : RationalClass p A) :
    ∃ S T : Subring H, MaximalIn A S ∧ MaximalIn A T ∧ ¬ InAlgebraConjugate A S T ∧
      (∀ n : ℤ, 0 < n → n < maximalMaximum A → reps S n ≤ reps T n) ∧
      reps T (maximalMaximum A) < reps S (maximalMaximum A) := by
  have he : maximalMaximum A = typeMaximum p :=
    (maximal_eq_matrix hp hs hc).trans (type_eq_matrix hp.pos).symm
  have hlo := (type_bounds hp hs).1
  have hh : ¬ MaximalCovers A (maximalMaximum A - 1) := by
    intro h
    have hle : maximalMaximum A ≤ maximalMaximum A - 1 :=
      Nat.sInf_le (s := {B | MaximalCovers A B}) h
    omega
  unfold MaximalCovers at hh
  push Not at hh
  obtain ⟨S,T,hS,hT,hne,hbefore⟩ := hh
  have hprev : ∀ n : ℤ, 0 < n → n < maximalMaximum A → reps S n ≤ reps T n :=
    fun n hn ht => hbefore n hn (by omega)
  have hcov : MaximalCovers A (maximalMaximum A) :=
    (maximal_iff_type hp hs hc).mpr (by rw [he]; exact type_cover hp (by omega))
  obtain ⟨n,hn,ht,hlt⟩ := hcov S T hS hT hne
  have heq : n = maximalMaximum A := by
    have hl : ¬ n < maximalMaximum A := fun h => not_lt_of_ge (hprev n hn h) hlt
    omega
  exact ⟨S,T,hS,hT,hne,hprev,heq ▸ hlt⟩

section
variable (A : ℕ → Subalgebra ℚ H)
    (hc : ∀ᶠ q in throughPrimes, RationalClass q (A q))
include hc

theorem maximal_eventually :
    ∀ᶠ q in throughPrimes, maximalMaximum (A q) = matrixMaximum q := by
  have hp : ∀ᶠ q in throughPrimes, Nat.Prime q ∧ 1468408 ≤ q := by
    rw [throughPrimes, eventually_inf_principal, eventually_atTop]
    exact ⟨1468408, fun _ hq hp => ⟨hp,hq⟩⟩
  filter_upwards [hp,hc] with q hq hh
  exact maximal_eq_matrix hq.1 hq.2 hh

theorem maximal_spectrum : SpectrumStatement (fun q => maximalMaximum (A q)) :=
  transfer_spectrum (maximal_eventually A hc) matrix_spectrum_unconditional

theorem maximal_liminf :
    liminf (primeRatio (fun q => maximalMaximum (A q))) throughPrimes = 1/6 :=
  (maximal_spectrum A hc).1

theorem maximal_limsup :
    limsup (primeRatio (fun q => maximalMaximum (A q))) throughPrimes = 8/23 := by
  apply Eq.trans _ matrix_limsup
  exact limsup_congr ((maximal_eventually A hc).mono
    (fun q hq => by rw [primeRatio,primeRatio,hq]))

theorem maximal_correction :
    limsup (fun q : ℕ => 23*(maximalMaximum (A q) : ℤ)-8*(q:ℤ)) throughPrimes = 121 := by
  apply Eq.trans _ matrix_correction
  exact limsup_congr ((maximal_eventually A hc).mono
    (fun _ hq => by rw [hq]))

end

end
end GrossCrossings.Directional.GrossBridge
