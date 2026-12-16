import GrossCrossings.Directional.GrossOrderTransport
import GrossCrossings.Directional.GrossTypeMaximum

/-!
# Cutoffs for a fixed rational algebra

The upper bound holds for every finite-dimensional rational algebra
of Hamilton quaternions. The reverse transfer needs the arithmetic
classification of the generated rational algebras up to abstract
isomorphism. It needs neither an assumption on the number of types
nor an assumption about matching basis matrices or representation counts.

The representatives counted here carry an integral trace basis of
discriminant p². Identifying every maximal order of a specified
algebra with such a representative is a separate arithmetic step.
-/

open Filter
namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderSubring
noncomputable section

variable {p B : ℕ} {A : Subalgebra ℚ H}

/-- Only an abstract rational isomorphism is required for each order. -/
def RationalClass (p : ℕ) (A : Subalgebra ℚ H) : Prop :=
  ∀ S : Subring H, Nonempty (TraceBasis p S) →
    Nonempty ((Algebra.adjoin ℚ (S : Set H)) ≃ₐ[ℚ] A)

/-- Cutoff inside a fixed rational algebra, with conjugacy by its own units. -/
def RationalCovers (p B : ℕ) (A : Subalgebra ℚ H) : Prop :=
  ∀ S T : Subring H, S ≤ A.toSubring → T ≤ A.toSubring →
    Nonempty (TraceBasis p S) → Nonempty (TraceBasis p T) →
    ¬ InAlgebraConjugate A S T → ∃ n : ℤ, 0 < n ∧ n ≤ (B:ℤ) ∧ reps T n < reps S n

def rationalMaximum (p : ℕ) (A : Subalgebra ℚ H) : ℕ :=
  sInf {B : ℕ | RationalCovers p B A}

/-- Restriction is unconditional for every finite-dimensional target. -/
theorem rational_of_type [FiniteDimensional ℚ A] (hp : 0 < p)
    (h : TypeCovers p B) : RationalCovers p B A := by
  rintro S T hS hT ⟨O⟩ hU hn
  exact h S T ⟨O⟩ hU (fun he => hn ((rational_conjugate_iff hp O A hS hT).mpr he))

theorem rational_upper (A : Subalgebra ℚ H) [FiniteDimensional ℚ A]
    (hp : p.Prime) (hs : 1468408 ≤ p) :
    RationalCovers p ((8*p+121)/23) A := by
  apply rational_of_type hp.pos
  intro S T hS hT hn
  obtain ⟨n,hn₀,hn₁,he⟩ := type_cover hp (by omega) S T hS hT hn
  have hu := (type_bounds hp hs).2
  exact ⟨n,hn₀,by omega,he⟩

private theorem isometry_chain {S T U V : Subring H}
    (hs : Isometric S U) (ht : Isometric T V) (hu : Isometric U V) :
    Isometric S T := by
  obtain ⟨e,he⟩ := hs
  obtain ⟨f,hf⟩ := ht
  obtain ⟨g,hg⟩ := hu
  refine ⟨(e.trans g).trans f.symm,fun x => ?_⟩
  change Quaternion.normSq (f.symm (g (e x))).val = _
  rw [← hf,f.apply_symm_apply,hg,he]

theorem rational_iff_type (hp : 0 < p) (hc : RationalClass p A) :
    RationalCovers p B A ↔ TypeCovers p B := by
  constructor
  · rintro h S T ⟨O⟩ ⟨U⟩ hn
    obtain ⟨e⟩ := hc S ⟨O⟩
    obtain ⟨f⟩ := hc T ⟨U⟩
    obtain ⟨S',hS',hO',hS⟩ := copy_in hp O e
    obtain ⟨T',hT',hU',hT⟩ := copy_in hp U f
    have hs := isometric_of_conjugate hS
    have ht := isometric_of_conjugate hT
    have hne : ¬ InAlgebraConjugate A S' T' := by
      rintro ⟨v,hv⟩
      exact hn (conjugate_of_isometric hp O U (isometry_chain hs ht
        (isometric_of_conjugate ⟨_,hv⟩)))
    rw [reps_eq_of_isometric hs, reps_eq_of_isometric ht]
    exact h S' T' hS' hT' hO' hU' hne
  rintro h S T hS hT ⟨O⟩ hU hn
  obtain ⟨e⟩ := hc S ⟨O⟩
  have : FiniteDimensional ℚ A := Module.Finite.of_basis ((rationalBasis O).map e.toLinearEquiv)
  exact rational_of_type hp h S T hS hT ⟨O⟩ hU hn

theorem rational_eq_matrix (hp : 0 < p) (hc : RationalClass p A) :
    rationalMaximum p A = matrixMaximum p := by
  rw [← type_eq_matrix hp]
  unfold rationalMaximum typeMaximum
  congr 1
  ext B
  exact rational_iff_type hp hc

/-- Prime-by-prime abstract classification, even with finitely many
exceptions, transfers the entire accumulation statement. -/
theorem rational_spectrum (A : ℕ → Subalgebra ℚ H)
    (hc : ∀ᶠ q in throughPrimes, RationalClass q (A q)) :
    SpectrumStatement (fun q => rationalMaximum q (A q)) := by
  apply transfer_spectrum _ matrix_spectrum_unconditional
  have hp : ∀ᶠ q in throughPrimes, 0 < q :=
    eventually_inf_principal.mpr (Eventually.of_forall fun q hq => Nat.Prime.pos hq)
  filter_upwards [hp,hc] with q hq hh
  exact rational_eq_matrix hq hh

end
end GrossCrossings.Directional.GrossBridge
