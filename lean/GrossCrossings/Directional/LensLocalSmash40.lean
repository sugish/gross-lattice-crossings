import GrossCrossings.Directional.LensPaste40
import GrossCrossings.Directional.LensSmash40

/-! Smash products of maps defined continuously only on their own closed regions. -/

noncomputable section

namespace GrossCrossings.Directional.LensLocalSmash40

open LensSphere31 LensNormalize39 LensPaste40

variable {X : Type*} {t n : ℕ}
    (dim : Fin t → X → ℕ) (m : ℕ) (f : Fin t → X → E n × ℝ)

/-- Use the given maps on the common region and the south pole elsewhere. -/
def prod : X → E (t * n) × ℝ :=
  paste (region dim m) (fun z => LensSmash40.smash (fun i => f i z.val)) (0, -1)

theorem prod_in (x : X) (hx : ∀ i, dim i x ≤ m) :
    prod dim m f x = LensSmash40.smash (fun i => f i x) :=
  paste_in (region dim m) (fun z => LensSmash40.smash (fun i => f i z.val)) (0, -1) x hx

theorem prod_out (x : X) (hx : ¬ ∀ i, dim i x ≤ m) :
    prod dim m f x = (0, -1) :=
  paste_out _ _ _ x hx

theorem sphere (hu : ∀ i x, dim i x ≤ m → normSq (f i x) = 1) (x : X) :
    normSq (prod dim m f x) = 1 := by
  by_cases hx : ∀ i, dim i x ≤ m
  · rw [prod_in dim m f x hx]
    exact LensSmash40.sphere (fun i => hu i x (hx i))
  · rw [prod_out dim m f x hx]
    simp [normSq]

theorem north (x : X) (hx : ∀ i, dim i x ≤ m) (h : ∀ i, f i x = (0, 1)) :
    prod dim m f x = (0, 1) := by
  rw [prod_in dim m f x hx]
  exact LensSmash40.north h

theorem south (hu : ∀ i x, dim i x ≤ m → normSq (f i x) = 1)
    (i : Fin t) (x : X) (h : f i x = (0, -1)) :
    prod dim m f x = (0, -1) := by
  by_cases hx : ∀ j, dim j x ≤ m
  · rw [prod_in dim m f x hx]
    exact LensSmash40.south (fun j => hu j x (hx j)) i h
  · exact prod_out dim m f x hx

theorem south_of_low (d : Fin t → ℕ)
    (hu : ∀ i x, dim i x ≤ m → normSq (f i x) = 1)
    (hl : ∀ i x, dim i x < d i → f i x = (0, -1)) (x : X)
    (hx : ∃ i, dim i x < d i) : prod dim m f x = (0, -1) := by
  obtain ⟨i, hi⟩ := hx
  exact south dim m f hu i x (hl i x hi)

/-- Equivariance is needed only on the local domains. -/
theorem equiv {p : ℕ} [NeZero p] (c : C p) (x y : X)
    (hd : ∀ i, dim i y = dim i x)
    (he : ∀ i, dim i x ≤ m → f i y = ((c.val : ℂ) • (f i x).1, (f i x).2)) :
    prod dim m f y = ((c.val : ℂ) • (prod dim m f x).1, (prod dim m f x).2) := by
  by_cases hx : ∀ j, dim j x ≤ m
  · have hy : ∀ j, dim j y ≤ m := fun j => (hd j).trans_le (hx j)
    rw [prod_in dim m f y hy, prod_in dim m f x hx]
    have h : (fun i => f i y) = fun i => ((c.val : ℂ) • (f i x).1, (f i x).2) :=
      funext (fun i => he i (hx i))
    rw [h]
    exact LensSmash40.equiv c (fun i => f i x)
  · have hy : ¬ ∀ j, dim j y ≤ m := fun h => hx (fun j => (hd j).symm.trans_le (h j))
    rw [prod_out dim m f y hy, prod_out dim m f x hx]
    simp

/-- Simultaneously permuting the dimension functions and maps permutes the blocks. -/
theorem permute (σ : Equiv.Perm (Fin t)) (x : X) :
    prod (dim ∘ σ) m (f ∘ σ) x =
      (LensFlatten40.perm n σ (prod dim m f x).1, (prod dim m f x).2) := by
  by_cases hx : ∀ j, dim j x ≤ m
  · have hy : ∀ j, (dim ∘ σ) j x ≤ m := fun j => hx (σ j)
    rw [prod_in _ _ _ x hy, prod_in dim m f x hx]
    exact LensSmash40.permute σ (fun i => f i x)
  · have hy : ¬ ∀ j, (dim ∘ σ) j x ≤ m := by
      intro h
      apply hx
      intro i
      simpa using h (σ.symm i)
    rw [prod_out _ _ _ x hy, prod_out dim m f x hx]
    simp

variable [TopologicalSpace X]

theorem continuous_of_frontier (d : Fin t → ℕ)
    (hK : IsClosed (region dim m))
    (hb : ∀ x ∈ frontier (region dim m), ∃ i, dim i x < d i)
    (hf : ∀ i, ContinuousOn (f i) {x | dim i x ≤ m})
    (hu : ∀ i x, dim i x ≤ m → normSq (f i x) = 1)
    (hl : ∀ i x, dim i x < d i → f i x = (0, -1)) :
    Continuous (prod dim m f) := by
  have hs : Continuous (fun z : region dim m => fun i => f i z.val) :=
    continuous_pi fun i => (hf i).comp_continuous continuous_subtype_val (fun z => z.property i)
  have hsph (z : region dim m) (i : Fin t) : normSq (f i z.val) = 1 := hu i z.val (z.property i)
  refine continuous_paste hK _ _ (LensSmash40.continuous_smash hs hsph) ?_
  intro z hz
  obtain ⟨i, hi⟩ := hb z.val hz
  exact LensSmash40.south (hsph z) i (hl i z.val hi)

/-- The sum bound forces one low coordinate on the boundary, so there is
no continuity requirement outside any individual local domain. -/
theorem continuous_prod (d : Fin t → ℕ)
    (hc : ∀ i k, IsClosed {x | dim i x ≤ k})
    (hb : ∀ x j, (∑ i, dim i x) + d j ≤ m + ∑ i, d i)
    (hf : ∀ i, ContinuousOn (f i) {x | dim i x ≤ m})
    (hu : ∀ i x, dim i x ≤ m → normSq (f i x) = 1)
    (hl : ∀ i x, dim i x < d i → f i x = (0, -1)) :
    Continuous (prod dim m f) := by
  have hlo (i : Fin t) : IsClosed {x | dim i x < d i} := by
    cases h : d i with
    | zero => simp
    | succ k => simpa only [Nat.lt_succ_iff] using hc i k
  exact continuous_of_frontier dim m f d (closed_region dim m (fun i => hc i m))
    (fun _ hx => frontier_low_of_sum dim d m hlo hb hx) hf hu hl

#print axioms sphere
#print axioms south_of_low
#print axioms equiv
#print axioms permute
#print axioms continuous_prod

end GrossCrossings.Directional.LensLocalSmash40
