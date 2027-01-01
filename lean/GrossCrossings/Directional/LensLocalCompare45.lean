import GrossCrossings.Directional.LensCompare45
import GrossCrossings.Directional.LensNear45
import GrossCrossings.Directional.LensOpenPencil45
import GrossCrossings.Directional.LensPencil45

/-! # A local test for equality of relative classes

The comparison operators need only be continuous at individual north
points. Their values away from a neighbourhood of those points are unused.
The horizontal identity is an input, including all normalization factors.
-/

namespace GrossCrossings.Directional.LensLocalCompare45

open LensSphere31 LensBased44 LensProductDomain43 Filter Topology

variable {p N m n s : ℕ} [Fintype (C p)]

theorem local_compare (f g : Rep p N m n s)
    (hn : ∀ x, f.val x = (0,1) ↔ g.val x = (0,1))
    (hc : {x | f.val x = (0,1)}.Countable)
    (hl : ∀ x, f.val x = (0,1) →
      ∃ M : B p N m → E n →L[ℂ] E n, ContinuousAt M x ∧
        Function.Bijective (M x) ∧
        ∀ᶠ y in 𝓝 x, f.val y ≠ (0,1) →
          (g.val y).1 ≠ 0 ∧ (f.val y).1 = M y (g.val y).1) :
    Rel f g := by
  let K := {x | f.val x = (0,1)}
  let _ : Countable K := hc.to_subtype
  choose M hM hb he using (fun x : K => hl x.val x.property)
  let T (x : K) := LinearEquiv.ofBijective (M x x.val).toLinearMap (hb x)
  obtain ⟨c,hc'⟩ := LensPencil45.pencil T
  have near (x : B p N m) (hx : f.val x = (0,1)) :
      ∀ᶠ y in 𝓝 x, f.val y ≠ (0,1) → ∀ t,
        (c t).1 • (f.val y).1 + (c t).2 • (g.val y).1 ≠ 0 := by
    let i : K := ⟨x,hx⟩
    have hi := LensOpenPencil45.pencil_open c (M i) x (hM i) (hc' i)
    filter_upwards [hi, he i] with y hy hy'
    intro h t
    obtain ⟨h₁,h₂⟩ := hy' h
    rw [h₂]
    exact hy t _ h₁
  obtain ⟨a,ha,hb',ht⟩ := LensNear45.near f g hn c near
  exact LensCompare45.compare f g hn ha hb' c ht

#print axioms local_compare

end GrossCrossings.Directional.LensLocalCompare45
