import GrossCrossings.Directional.LensLocalFold40
import GrossCrossings.Directional.LensBorsuk39

/-! # Addition in one slot of local products

The three sections are supplied with local product representatives.
Only the slots of dimension at most the given cutoff are compared.
-/

namespace GrossCrossings.Directional.LensLocalAdd40

open LensSphere31 LensNormalize39 LensPoleClass38 LensLocalSmash40 LensWedge39 LensDescent39

variable {p q t n : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

/-- Folding two alternatives in a fixed slot adds the classes of the
resulting sections for the Borsuk addition on the invariant set. -/
theorem add (hc : IsClosed Z) (hq : q < t*n) (F G U : Sections p q (t*n) Z hs)
    (dim : Fin t → Z → ℕ) (m : ℕ) (f g u : Fin t → Z → E n × ℝ)
    (hF : ∀ z, F.val z = prod dim m f z)
    (hG : ∀ z, G.val z = prod dim m g z)
    (hU : ∀ z, U.val z = prod dim m u z)
    (hf : ∀ j z, dim j z ≤ m → normSq (f j z) = 1)
    (hg : ∀ j z, dim j z ≤ m → normSq (g j z) = 1)
    (i : Fin t)
    (ha : ∀ z, dim i z ≤ m → f i z = (0, -1) ∨ g i z = (0, -1))
    (hi : ∀ z, dim i z ≤ m → u i z = f i z + g i z + (0, 1))
    (ho : ∀ z j, j ≠ i → dim j z ≤ m → f j z = g j z ∧ u j z = f j z) :
    letI := LensBorsuk39.addition hc hq hs
    mk U = mk F + mk G := by
  have h (z : Z) : (F.val z = (0, -1) ∨ G.val z = (0, -1)) ∧
      U.val z = F.val z + G.val z + (0, 1) := by
    rw [hF, hG, hU]
    exact LensLocalFold40.prod_fold_at dim m f g hf hg u z i (ha z) (hi z) (ho z)
  have hap : apart F G := fun z => (h z).1
  have he : U = fold F G hap := Subtype.ext (ContinuousMap.ext fun z => (h z).2)
  exact (congrArg mk he).trans (LensBorsuk39.fold_add hc hq hap)

#print axioms add

end GrossCrossings.Directional.LensLocalAdd40
