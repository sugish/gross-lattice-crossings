import GrossCrossings.Directional.LensFactorRaise42

/-! # Raising a representative from a homotopy on a smaller skeleton -/

namespace GrossCrossings.Directional.LensRaiseSmall43

open LensSphere31 LensNormalize39 LensFactorLift42

variable {p N m n s k : ℕ} [Fintype (C p)]

/-- Inclusion of one finite join skeleton into another. -/
def incl (h : k ≤ m) (x : X p N k) : X p N m := ⟨x.val, x.property.trans h⟩

/-- The prescribed homotopy is defined on the smaller skeleton itself.
It stays south through dimension `s` and ends south through dimension `k`. -/
theorem raise (h : k ≤ m) (hsk : s ≤ k)
    {f : X p N m → E n × ℝ} {H : X p N k × unitInterval → E n × ℝ}
    (hf : Continuous f) (hu : ∀ x, normSq (f x) = 1)
    (he : ∀ (a : C p) x, f (translate a x) = f x)
    (hh : Continuous H) (hv : ∀ z, normSq (H z) = 1)
    (hg : ∀ (a : C p) x t, H (translate a x,t) = H (x,t))
    (h0 : ∀ x, H (x,0) = f (incl h x))
    (h1 : ∀ x, H (x,1) = (0,-1))
    (hrel : ∀ x ∈ A s, ∀ t, H (x,t) = (0,-1)) :
    ∃ g : X p N m → E n × ℝ, Continuous g ∧ (∀ x, normSq (g x) = 1) ∧
      (∀ (a : C p) x, g (translate a x) = g x) ∧ (∀ x ∈ A k, g x = (0,-1)) ∧
      ∃ K : X p N m × unitInterval → E n × ℝ, Continuous K ∧ (∀ z, normSq (K z) = 1) ∧
        (∀ (a : C p) x t, K (translate a x,t) = K (x,t)) ∧
        (∀ x, K (x,0) = f x) ∧ (∀ x, K (x,1) = g x) ∧
        ∀ x ∈ A s, ∀ t, K (x,t) = (0,-1) := by
  classical
  let lower (x : X p N m) (hx : x ∈ A k) : X p N k := ⟨x.val, hx⟩
  let J (z : X p N m × unitInterval) :=
    if hz : z.1 ∈ A k then H (lower z.1 hz,z.2) else 0
  have hJ (x : X p N m) (hx : x ∈ A k) (t : unitInterval) :
      J (x,t) = H (lower x hx,t) := dif_pos hx
  refine LensFactorRaise42.raise hsk (H := J) hf hu he ?_ ?_ ?_ ?_ ?_ ?_
  · let D : Set (X p N m × unitInterval) := {z | z.1 ∈ A k}
    let u (z : D) : X p N k × unitInterval := (lower z.val.1 z.property,z.val.2)
    have hc : Continuous u :=
      ((continuous_subtype_val.comp continuous_subtype_val.fst).subtype_mk _).prodMk
        continuous_subtype_val.snd
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (hh.comp hc).congr fun z => (hJ z.val.1 z.property z.val.2).symm
  · intro x hx t
    rw [hJ x hx t]
    exact hv _
  · intro a x hx t
    rw [hJ _ (translate_mem a hx) t, hJ x hx t]
    exact hg a (lower x hx) t
  · intro x hx
    exact (hJ x hx 0).trans (h0 (lower x hx))
  · intro x hx
    exact (hJ x hx 1).trans (h1 (lower x hx))
  · intro x hx t
    have hxk : x ∈ A k := Nat.le_trans hx hsk
    exact (hJ x hxk t).trans (hrel (lower x hxk) hx t)

#print axioms raise

end GrossCrossings.Directional.LensRaiseSmall43
