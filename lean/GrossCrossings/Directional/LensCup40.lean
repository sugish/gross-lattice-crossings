import GrossCrossings.Directional.LensDistribute40
import GrossCrossings.Directional.LensBorsuk39

/-! # The product on path components of equivariant section spaces

The product is defined without dimension or closedness hypotheses. For a
closed invariant set the output has Borsuk addition when q < t*n. In that
range a fold in one input gives a sum of outputs. When q < n this yields
additivity on the input classes as well.
-/

noncomputable section
namespace GrossCrossings.Directional.LensCup40

open LensSphere31 LensPoleClass38 LensDescent39 LensWedge39 LensProduct40
  LensDistribute40 LensBorsuk39 Function

variable {p q n t : ℕ} [NeZero p] {Z : Set (S q × S q)}
    {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

private def reps (x : Fin t → Classes p q n Z hs) : Fin t → Sections p q n Z hs :=
  fun i => Classical.choose (onto (x i))

private theorem reps_spec (x : Fin t → Classes p q n Z hs) (i : Fin t) :
    mk (reps x i) = x i :=
  Classical.choose_spec (onto (x i))

/-- Take products using representatives in every slot. -/
def cup (x : Fin t → Classes p q n Z hs) : Classes p q (t*n) Z hs :=
  mk (product (reps x))

/-- The value is independent of all the choices of representatives. -/
theorem cup_of_reps (x : Fin t → Classes p q n Z hs) (s : Fin t → Sections p q n Z hs)
    (h : ∀ i, mk (s i) = x i) : cup x = mk (product s) :=
  LensProduct40.class_eq (s := reps x) (fun i => (reps_spec x i).trans (h i).symm)

theorem cup_mk (s : Fin t → Sections p q n Z hs) :
    cup (fun i => mk (s i)) = mk (product s) :=
  cup_of_reps _ s (fun _ => rfl)

theorem cup_permute (x : Fin t → Classes p q n Z hs) (σ : Equiv.Perm (Fin t)) :
    cup (x ∘ σ) = cup x :=
  (cup_of_reps _ (reps x ∘ σ) (fun i => reps_spec x (σ i))).trans
    (class_eq_permute (reps x) σ)

theorem cup_north (t n : ℕ)
    (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z) :
    cup (fun _ : Fin t => north n hs) = north (t*n) hs :=
  (cup_mk (fun _ : Fin t => pole n hs 1 (by simp))).trans
    (congrArg mk (product_north t n hs))

private theorem cup_update_mk (x : Fin t → Classes p q n Z hs) (i : Fin t)
    (f : Sections p q n Z hs) :
    cup (update x i (mk f)) = mk (product (update (reps x) i f)) := by
  apply cup_of_reps
  intro j
  by_cases h : j = i
  · rw [h, update_self, update_self]
  · rw [update_of_ne h, update_of_ne h, reps_spec]

theorem cup_south (x : Fin t → Classes p q n Z hs) (i : Fin t) (hi : x i = south n hs) :
    cup x = south (t*n) hs := by
  have he : update x i (mk (southPole n hs)) = x := by
    funext j
    by_cases h : j = i
    · rw [h, update_self]
      exact hi.symm
    · exact update_of_ne h _ _
  calc
    cup x = cup (update x i (mk (southPole n hs))) := congrArg cup he.symm
    _ = _ := by
      rw [cup_update_mk, product_south _ (fun _ => ⟨i, by rw [update_self]; rfl⟩)]
      rfl

theorem cup_south_zero (hc : IsClosed Z) (hout : q < t*n)
    (x : Fin t → Classes p q n Z hs) (i : Fin t) (hi : x i = south n hs) :
    letI := addition hc hout hs
    cup x = 0 :=
  (cup_south x i hi).trans (LensBorsuk39.zero hc hout)

/-- Only the output needs addition for a disjoint pair of representatives. -/
theorem cup_fold (hc : IsClosed Z) (hout : q < t*n)
    (x : Fin t → Classes p q n Z hs) (i : Fin t)
    {f g : Sections p q n Z hs} (ha : apart f g) :
    letI := addition hc hout hs
    cup (update x i (mk (fold f g ha))) =
      cup (update x i (mk f)) + cup (update x i (mk g)) := by
  let _ := addition hc hout hs
  rw [cup_update_mk, product_fold, cup_update_mk, cup_update_mk]
  exact fold_add hc hout (product_apart _ i ha)

omit [NeZero p] in
theorem output_lt (hin : q < n) (i : Fin t) : q < t*n :=
  hin.trans_le (Nat.le_mul_of_pos_left n ((Nat.zero_le i.val).trans_lt i.isLt))

/-- For a nonempty family the input range also implies the output range. -/
theorem cup_add (hc : IsClosed Z) (hin : q < n)
    (x : Fin t → Classes p q n Z hs) (i : Fin t) (a b : Classes p q n Z hs) :
    letI := addition hc hin hs
    letI := addition hc (output_lt hin i) hs
    cup (update x i (a + b)) = cup (update x i a) + cup (update x i b) := by
  let _ := addition hc hin hs
  let _ := addition hc (output_lt hin i) hs
  obtain ⟨f, rfl⟩ := onto a
  obtain ⟨g, rfl⟩ := onto b
  obtain ⟨f', g', _, ef, eg, _, ha, _⟩ := LensTriple39.triple hc hin f g g
  rw [← ef, ← eg, ← fold_add hc hin ha]
  exact cup_fold hc (output_lt hin i) x i ha

theorem cup_zero (hc : IsClosed Z) (hin : q < n)
    (x : Fin t → Classes p q n Z hs) (i : Fin t) :
    letI := addition hc hin hs
    letI := addition hc (output_lt hin i) hs
    cup (update x i 0) = 0 := by
  let _ := addition hc hin hs
  let _ := addition hc (output_lt hin i) hs
  apply cup_south_zero hc (output_lt hin i) _ i
  rw [update_self]
  exact (LensBorsuk39.zero hc hin).symm

#print axioms cup_mk
#print axioms cup_permute
#print axioms cup_north
#print axioms cup_south_zero
#print axioms cup_fold
#print axioms cup_add
#print axioms cup_zero

end GrossCrossings.Directional.LensCup40
