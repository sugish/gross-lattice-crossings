import GrossCrossings.Directional.SignFiberDiskRow
import GrossCrossings.Directional.SignFiberDiskSum
import GrossCrossings.Directional.SignFiberPins
import GrossCrossings.Directional.SignFiberDiskMass
import GrossCrossings.Directional.SignFiberAllHits
import GrossCrossings.Directional.SignFiberFullIntegral
import GrossCrossings.Directional.SignFiberRowBridge

/-!
# Measured disk integrals for a fixed measurable path of frames

For each free set J, condition on the primitive input tuples with that
pattern. Integrate their mean number of ordered distinct hits from one
fiber, including the case where the exterior is empty. The model below
uses actual lattice translates and contains no supplied error bounds.
-/

namespace GrossCrossings.Directional.SignFiberDiskAssembly

open Finset Real Filter SignFiberAssembly SignFiberAverageRows
  SignFiberVerticalPattern SignFiberDiskEvent SignFiberHaarPair
  SignFiberDiskMass SignFiberDiskRow SignFiberDiskSum SignFiberAllHits
  SignFiberFullIntegral SignFiberPins

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sum the ordered distinct hits within fibers before averaging the
primitive input. The outside pin is fixed throughout the integral. -/
def visible (N : ι → ℕ) (J : Finset ι) (o : ↥Jᶜ)
    (β t₁ t₂ : ℝ → ℝ) (u a : ℝ) (r : ℕ) : ℝ :=
  ∫ s in (0:ℝ)..u*a, 6*s/π *
    ((∑ q : ↥(event N J), ∑ σ ∈ pins o,
      ((diskHits N J σ q.val s (β s) u (t₁ s) (t₂ s)).card.descFactorial r : ℝ)) /
        (event N J).card)

theorem visible_eq (N : ι → ℕ) (hN : ∀ i, 3 ≤ N i) (J : Finset ι)
    (hJ : J ≠ univ) (o : ↥Jᶜ) {β t₁ t₂ : ℝ → ℝ}
    (hβ : Measurable β) (ht₁ : Measurable t₁) (ht₂ : Measurable t₂)
    {u a : ℝ} {r : ℕ} (hu : 0 < u) (ha : 0 ≤ a) (hh : u^2*a ≤ 1/2) (hr : 0 < r) :
    visible N J o β t₁ t₂ u a r =
      avg (pins o) (fun σ => row N J σ (fun s => shift (orders N J) (t₂ s))
        (fun s => arcCenter (orders N Jᶜ) σ (orders N J) (β s) (t₁ s) (t₂ s))
        u (M (univ : Finset ι)) (w r) a r) := by
  unfold visible
  simp_rw [disk_average (pins o) (card_external J o) hJ hr hN, ← mul_assoc _ (M _ * w r ^ J.card) _]
  rw [avg_integral N J (pins o) hβ ht₁ ht₂ u (M (univ : Finset ι)) (w r) a r]
  exact congrArg (avg (pins o)) (funext fun σ =>
    diskRow_eq_of_le N J σ β t₁ t₂ u _ _ a r hu ha hh hr)

/-- All-free hits count the globally pinned sign exactly once. -/
def raw (N : ι → ℕ) (i : ι) (β t₁ t₂ : ℝ → ℝ) (u : ℝ)
    (s : ℝ) (q : ↥(event N univ)) : ℕ :=
  (allHits N i q.val s (β s) u (t₁ s) (t₂ s)).card

/-- Use a single choice of pins, with no dependence on the sampled tuple. -/
def single (N : ι → ℕ) (i : ι) (pin : ∀ J : Finset ι, J ≠ univ → ↥Jᶜ)
    (β t₁ t₂ : ℝ → ℝ) (u a : ℝ) (r : ℕ) (J : Finset ι) : ℝ :=
  if h : J = univ then full N (raw N i β t₁ t₂ u) u a r
  else visible N J (pin J h) β t₁ t₂ u a r

/-- This discharges the row-identification hypothesis for the disk model. -/
theorem realizes (N : ι → ℕ) (hN : ∀ i, 3 ≤ N i)
    (i : ι) (pin : ∀ J : Finset ι, J ≠ univ → ↥Jᶜ)
    {β t₁ t₂ : ℝ → ℝ} (hβ : Measurable β) (ht₁ : Measurable t₁) (ht₂ : Measurable t₂)
    {u a : ℝ} {r : ℕ} (hu : 0 < u) (ha : 0 ≤ a) (hh : u^2*a ≤ 1/2) (hr : 0 < r) :
    Realizes N u a r (single N i pin β t₁ t₂ u a r) := by
  constructor
  · intro J hJ
    refine ⟨pins (pin J hJ), fun _ s => shift (orders N J) (t₂ s),
      fun σ s => arcCenter (orders N Jᶜ) σ (orders N J) (β s) (t₁ s) (t₂ s),
      pins_nonempty _, fun _ _ k => measurable_shift _ ht₂ k,
      fun σ _ k x => measurable_arcCenter _ σ _ hβ ht₁ ht₂ k x, ?_⟩
    rw [single, dif_neg hJ]
    exact visible_eq N hN J hJ _ hβ ht₁ ht₂ hu ha hh hr
  · simpa [single] using full_free N (raw N i β t₁ t₂ u) u a r
      (fun q => card_measurable N i q.val u hβ ht₁ ht₂)
      (fun _ q => SignFiberAllHits.card_le N i q.val _ _ _ _ _)

end
end GrossCrossings.Directional.SignFiberDiskAssembly
