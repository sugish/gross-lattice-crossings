import GrossCrossings.Directional.GrossConjugacy
import GrossCrossings.Directional.GrossLimits
import GrossCrossings.Directional.MatrixSharp

/-!
# The spectrum for Hamilton order types of reduced discriminant p

Here a representative is a Hamilton subring admitting an integral trace
basis starting at one, of trace determinant p². Types are compared by
actual conjugation in the ambient algebra. The definition does not
require a chosen basis, a classification of ternary forms, or an assumed
bijection. The arithmetic identification of these subrings with maximal
orders in a specified rational quaternion algebra is a separate issue.
-/

open Filter Topology
namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderGram OrderPresentation OrderSubring
noncomputable section

variable {p B : ℕ}

/-- A uniform bound for the ordered pairs of nonconjugate subrings.
The two multiplicities are counts of actual signed primitive elements. -/
def TypeCovers (p B : ℕ) : Prop :=
  ∀ S T : Subring H, Nonempty (TraceBasis p S) → Nonempty (TraceBasis p T) →
    ¬ Conjugate S T → ∃ n : ℤ, 0 < n ∧ n ≤ (B:ℤ) ∧ reps T n < reps S n

/-- Least uniform cutoff. At large primes it is attained by an ordered pair. -/
def typeMaximum (p : ℕ) : ℕ := sInf {B : ℕ | TypeCovers p B}

theorem type_iff_order (hp : 0 < p) : TypeCovers p B ↔ OrderCovers p B := by
  constructor
  · rintro h S T ⟨O⟩ ⟨U⟩
    rw [← conjugate_iff hp O U]
    exact or_iff_not_imp_left.mpr (h S T ⟨O⟩ ⟨U⟩)
  rintro h S T ⟨O⟩ ⟨U⟩ hn
  exact (h S T ⟨O⟩ ⟨U⟩).resolve_left (fun he => hn (conjugate_of_isometric hp O U he))

/-- All cutoffs agree, including thresholds at which the selected
ordered pair first has a strictly positive primitive excess. -/
theorem type_iff_matrix (hp : 0 < p) : TypeCovers p B ↔ WeakCovers p B :=
  (type_iff_order hp).trans (cutoff_iff hp (fun _ hm => realize hp hm))

theorem type_eq_gross (hp : 0 < p) : typeMaximum p = grossMaximum p := by
  unfold typeMaximum grossMaximum
  congr 1
  ext B
  exact type_iff_order hp

theorem type_eq_matrix (hp : 0 < p) : typeMaximum p = matrixMaximum p :=
  (type_eq_gross hp).trans (gross_eq_matrix hp)

theorem type_cover (hp : p.Prime) (hs : 138240 ≤ p) :
    TypeCovers p (typeMaximum p) :=
  (type_iff_matrix hp.pos).mpr (by rw [type_eq_matrix hp.pos]; exact matrix_cover hp hs)

theorem type_bounds (hp : p.Prime) (hs : 1468408 ≤ p) :
    p < 6 * typeMaximum p ∧ 23 * typeMaximum p ≤ 8*p+121 := by
  constructor
  · rw [type_eq_gross hp.pos]
    exact gross_sixth hp hs
  rw [type_eq_matrix hp.pos]
  exact matrix_sharp hp (by omega)

/-- The common cutoff is an actual first excess. No finiteness
assumption on the number of conjugacy classes is needed. -/
theorem type_attained (hp : p.Prime) (hs : 1468408 ≤ p) :
    ∃ S T : Subring H, Nonempty (TraceBasis p S) ∧ Nonempty (TraceBasis p T) ∧
      ¬ Conjugate S T ∧ (∀ n : ℤ, 0 < n → n < typeMaximum p → reps S n ≤ reps T n) ∧
      reps T (typeMaximum p) < reps S (typeMaximum p) := by
  have hlo := (type_bounds hp hs).1
  have hh : ¬ TypeCovers p (typeMaximum p - 1) := by
    intro h
    have hle : typeMaximum p ≤ typeMaximum p - 1 :=
      Nat.sInf_le (s := {B | TypeCovers p B}) h
    omega
  unfold TypeCovers at hh
  push Not at hh
  obtain ⟨S,T,hS,hT,hne,hbefore⟩ := hh
  have hprev : ∀ n : ℤ, 0 < n → n < typeMaximum p → reps S n ≤ reps T n :=
    fun n hn ht => hbefore n hn (by omega)
  obtain ⟨n,hn,ht,he⟩ := type_cover hp (by omega) S T hS hT hne
  have heq : n = typeMaximum p := by
    have hl : ¬ n < typeMaximum p := fun h => not_lt_of_ge (hprev n hn h) he
    omega
  exact ⟨S,T,hS,hT,hne,hprev,heq ▸ he⟩

private theorem on_primes {f : ℕ → ℕ} (h : ∀ q : ℕ, 0 < q → f q = matrixMaximum q) :
    ∀ᶠ q in throughPrimes, f q = matrixMaximum q :=
  eventually_inf_principal.mpr (Eventually.of_forall fun q hq => h q (Nat.Prime.pos hq))

theorem type_spectrum : SpectrumStatement typeMaximum :=
  transfer_spectrum (on_primes fun _ => type_eq_matrix) matrix_spectrum_unconditional

theorem type_liminf : liminf (primeRatio typeMaximum) throughPrimes = 1/6 :=
  type_spectrum.1

theorem type_limsup : limsup (primeRatio typeMaximum) throughPrimes = 8/23 := by
  apply Eq.trans _ matrix_limsup
  exact limsup_congr ((on_primes (f := typeMaximum) (fun _ => type_eq_matrix)).mono
    (fun q hq => by rw [primeRatio, primeRatio,hq]))

theorem type_correction :
    limsup (fun q : ℕ => 23*(typeMaximum q : ℤ)-8*(q:ℤ)) throughPrimes = 121 := by
  apply Eq.trans _ matrix_correction
  exact limsup_congr ((on_primes (f := typeMaximum) (fun _ => type_eq_matrix)).mono
    (fun _ hq => by rw [hq]))

end
end GrossCrossings.Directional.GrossBridge
