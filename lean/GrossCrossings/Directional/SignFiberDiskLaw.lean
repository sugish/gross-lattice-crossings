import GrossCrossings.Directional.SignFiberDiskAssembly
import GrossCrossings.Directional.SignFiberRowMix
import GrossCrossings.Directional.SignFiberRowSetup

/-!
# Uniform single-fiber estimates for mixtures of disk experiments

The outer probability measure may mix shear and shift paths, provided
the integrated contributions are measurable in the mixing variable.
This step uses no invariance or equidistribution of an arithmetic sample.
-/

namespace GrossCrossings.Directional.SignFiberDiskLaw

open Finset Filter Real MeasureTheory SignFiberAssembly SignFiberAverageRows
  SignFiberClipped SignFiberDiskAssembly

noncomputable section

/-- A measurable choice as the shortest length varies. A fixed frame
or fixed shift is allowed. Pairing global signs geometrically needs a
shift killed by two, as in SignFiberPinned. -/
structure Path where
  shear : ℝ → ℝ
  hor : ℝ → ℝ
  vert : ℝ → ℝ
  hβ : Measurable shear
  h₁ : Measurable hor
  h₂ : Measurable vert

def Path.count {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Path)
    (N : ι → ℕ) (i : ι) (pin : ∀ J : Finset ι, J ≠ univ → ↥Jᶜ)
    (u a : ℝ) (r : ℕ) : Finset ι → ℝ :=
  single N i pin P.shear P.hor P.vert u a r

universe v w'

/-- One threshold covers all three ranges, the displacements, the
cutoff and every measurable probability mixture of paths. -/
theorem mixed {δ e : ℝ} (hδ : 0 < δ) (hd2 : δ ≤ 1/2) (he : 0 ≤ e) :
    ∀ᶠ m : ℕ in atTop, ∀ (I : Type v) [Fintype I] [DecidableEq I] (N : I → ℕ),
    (univ : Finset I).card = m → (∀ i, 3 ≤ N i) →
    Pairwise (fun i j => (N i).Coprime (N j)) →
    ∀ (r d : ℕ), 0 < r → r ≤ m → (d : ℝ) < δ*m → δ*m ≤ (d : ℝ)+1 →
    ∀ (x u a : ℝ), 0 < x → x ≤ 2 → 0 < u → u^2 = x / (π*M (univ : Finset I)) →
    0 ≤ a → a ≤ exp (e*m) → u^2*a ≤ 1/2 →
    ∀ (i : I) (pin : ∀ J : Finset I, J ≠ univ → ↥Jᶜ)
      (ξ : Type w') [MeasurableSpace ξ] (μ : Measure ξ) [IsProbabilityMeasure μ]
      (P : ξ → Path), (∀ J, Measurable fun z => (P z).count N i pin u a r J) →
    ∀ (o t : ℝ), Conditional univ r d (6/π^2*x^2*K r a)
      (data (fun J => ∫ z, (P z).count N i pin u a r J ∂μ) o t δ e m) := by
  filter_upwards [assemble.{v} hδ hd2 he] with m hm
  intro I _ _ N hI hN hc r d hr hrm hd hd' x u a hx hx' hu hu2 ha ha' hh i pin ξ _ μ _ P hP o t
  apply SignFiberRowMix.mix_of_measurable (S := fun z => (P z).count N i pin u a r)
    (fun J _ => hP J)
  intro z
  exact hm I N hI hN hc r d hr hrm hd hd' x u a hx hx' hu hu2 ha ha' hh _ o t
    (realizes N hN i pin (P z).hβ (P z).h₁ (P z).h₂ hu ha hh hr)

end
end GrossCrossings.Directional.SignFiberDiskLaw
