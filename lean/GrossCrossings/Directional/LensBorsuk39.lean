import GrossCrossings.Directional.LensRelative39
import GrossCrossings.Directional.LensTriple39
import GrossCrossings.Directional.LensRestriction38

/-! Borsuk addition on the actual target in the face calculation. No CW
structure on the invariant region and no family of compatible charts is
needed. This is one part of the calculation, not a construction of its
filtered scalar input. -/

noncomputable section
namespace GrossCrossings.Directional.LensBorsuk39

open LensSphere31 LensPoleClass38 LensWedge39 LensDescent39 LensZero38

variable {p q n : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

/-- Canonical addition on a closed invariant region. In this lemma even p
and composite p are allowed. -/
@[instance_reducible] def addition (hc : IsClosed Z) (hq : q < n)
    (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z) :
    AddCommMonoid (Classes p q n Z hs) :=
  monoid (LensTriple39.triple hc hq) (LensRelative39.congruent hc hq)

theorem zero (hc : IsClosed Z) (hq : q < n) :
    letI := addition hc hq hs
    south n hs = 0 :=
  south_eq (LensTriple39.triple hc hq) (LensRelative39.congruent hc hq)

theorem fold_add (hc : IsClosed Z) (hq : q < n)
    {f g : Sections p q n Z hs} (ha : apart f g) :
    letI := addition hc hq hs
    mk (fold f g ha) = mk f + mk g :=
  fold_eq (LensTriple39.triple hc hq) (LensRelative39.congruent hc hq) ha

/-- The fold rule determines addition on all classes. -/
theorem unique (hc : IsClosed Z) (hq : q < n)
    (op : Classes p q n Z hs → Classes p q n Z hs → Classes p q n Z hs)
    (ho : ∀ f g (ha : apart f g), op (mk f) (mk g) = mk (fold f g ha)) :
    letI := addition hc hq hs
    ∀ a b, op a b = a + b := by
  let _ := addition hc hq hs
  intro a b
  obtain ⟨f,rfl⟩ := onto a
  obtain ⟨g,rfl⟩ := onto b
  obtain ⟨f',g',_,ef,eg,_,ha,_⟩ := LensTriple39.triple hc hq f g g
  rw [← ef, ← eg, ho _ _ ha]
  exact fold_add hc hq ha

omit [NeZero p] in
theorem rank_lt (hp : p.Prime) {b : ℕ} (hb : 1 ≤ b) :
    p^(2*(b*(p-1))+b) < (2*p^(2*(b*(p-1)))-1)*p^b := by
  have h := LensCellDims36.dims hp hb
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] at h
  have hlt := h.q_gt
  have he := h.td_eq
  rw [Nat.mul_left_comm _ 2] at he
  omega

/-- The actual target component space over the entire union of faces. -/
theorem on_faces (hp : p.Prime) (j : ℕ) :
    let b := LensSkeleton36.stride p j
    let c := b*(p-1)
    let q := p^(2*c+b)
    let n := (2*p^(2*c)-1)*p^b
    let hs := stable p q (p^b-c)
    ∃ M : AddCommMonoid (Classes p q n (region q (p^b-c)) hs),
      letI := M
      south n hs = 0 ∧ ∀ (f g : Sections p q n (region q (p^b-c)) hs) (ha : apart f g),
        mk (fold f g ha) = mk f + mk g := by
  intro b c q n hs
  have hq : q < n := rank_lt hp (b := b) (by unfold b LensSkeleton36.stride; omega)
  exact ⟨addition (closed _ _) hq hs, zero (closed _ _) hq, fun _ _ ha =>
    fold_add (closed _ _) hq ha⟩

#print axioms addition
#print axioms unique
#print axioms on_faces
end GrossCrossings.Directional.LensBorsuk39
