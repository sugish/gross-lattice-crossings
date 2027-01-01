import GrossCrossings.Directional.LensTuple44
import GrossCrossings.Directional.LensBinary44
import GrossCrossings.Directional.LensFoldPath44

/-! # Uniqueness of a binary fold up to relative homotopy

Separate the two component homotopies simultaneously. Both endpoint
pairs are already separated, and each component stays south over the
lower skeleton. Folding the resulting paths therefore joins the original
two folds relative to that skeleton.
-/

namespace GrossCrossings.Directional.LensWedgeUnique44

open LensSphere31 LensNormalize39 LensProductDomain43 LensBased44 LensBinary44

private abbrev Label := Multiplicative (Fin 2)
private abbrev other : Label := Multiplicative.ofAdd 1

private theorem labels (i : Label) : i = 1 ∨ i = other := by
  change i.toAdd = 0 ∨ i.toAdd = 1
  omega

theorem unique {p N m n s : ℕ} [Fintype (C p)] (hd : m+1 < 4*n)
    {f g a b : Rep p N m n s} (h : Apart f g) (k : Apart a b)
    (hf : Rel f a) (hg : Rel g b) : Rel (fold f g h) (fold a b k) := by
  obtain ⟨H, hc, hu, hl, hr, h₀, h₁, hs⟩ := hf
  obtain ⟨J, jc, ju, jl, jr, j₀, j₁, js⟩ := hg
  let T (i : Label) := if i.toAdd = 0 then H else J
  have tc (i) : Continuous (T i) := by
    rcases labels i with rfl | rfl
    · exact hc
    · exact jc
  have tu (i z) : normSq (T i z) = 1 := by
    rcases labels i with rfl | rfl
    · exact hu z
    · exact ju z
  have tl (i) (c : C p) (x : B p N m) (t) : T i (c • x,t) = T i (x,t) := by
    rcases labels i with rfl | rfl
    · exact hl c x t
    · exact jl c x t
  have tr (i) (c : C p) (x : B p N m) (t) : T i (right c x,t) = T i (x,t) := by
    rcases labels i with rfl | rfl
    · exact hr c x t
    · exact jr c x t
  obtain ⟨P, pc, pu, pl, pr, _, ps, pfix, psep⟩ := LensTuple44.relative hd T tc tu tl tr
  let U (i : Label) (z) := P i (z,1)
  have uc (i) : Continuous (U i) := (pc i).comp (continuous_id.prodMk continuous_const)
  have fixed (z) (hz : H z = (0,-1) ∨ J z = (0,-1)) (i : Label) : U i z = T i z := by
    apply pfix z _ i 1
    intro l r hne
    rcases labels l with rfl | rfl <;> rcases labels r with rfl | rfl
    · exact (hne rfl).elim
    · exact hz
    · exact hz.symm
    · exact (hne rfl).elim
  have sum (z) (hz : H z = (0,-1) ∨ J z = (0,-1)) :
      U 1 z + U other z = H z + J z :=
    congrArg₂ (· + ·) (fixed z hz 1) (fixed z hz other)
  refine LensFoldPath44.relate _ _ (U 1) (U other)
    (fun z => psep z 1 other (by decide)) (uc 1) (uc other)
    (fun z => pu 1 (z,1)) (fun z => pu other (z,1))
    (fun c x t => pl 1 c x t 1) (fun c x t => pl other c x t 1)
    (fun c x t => pr 1 c x t 1) (fun c x t => pr other c x t 1)
    (fun x hx t => (ps 1 (x,t) (hs x hx t) 1).trans (hs x hx t))
    (fun x hx t => (ps other (x,t) (js x hx t) 1).trans (js x hx t)) ?_ ?_
  · intro x
    have hz : H (x,0) = (0,-1) ∨ J (x,0) = (0,-1) := by rw [h₀, j₀]; exact h x
    rw [sum _ hz, h₀, j₀, fold_apply]
  · intro x
    have hz : H (x,1) = (0,-1) ∨ J (x,1) = (0,-1) := by rw [h₁, j₁]; exact k x
    rw [sum _ hz, h₁, j₁, fold_apply]

#print axioms unique

end GrossCrossings.Directional.LensWedgeUnique44
