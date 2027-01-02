import GrossCrossings.Directional.LensConeSection59

/-!
# The two open radial charts and the nonvanishing locus

The two radii descend to the quotient independently. Their positivity
sets intersect exactly where the radial extension has positive norm.
-/

noncomputable section
namespace GrossCrossings.Directional.LensCone59

def left (p n : ℕ) [NeZero p] : Disk p n → ℝ :=
  Quot.lift (fun z : Dom n => z.1.val) (by
    rintro z z' ⟨a,b,h⟩
    exact congrArg Subtype.val h.1)

def right (p n : ℕ) [NeZero p] : Disk p n → ℝ :=
  Quot.lift (fun z : Dom n => z.2.1.val) (by
    rintro z z' ⟨a,b,h⟩
    exact congrArg Subtype.val h.2.1)

@[simp] theorem left_mk (p : ℕ) [NeZero p] {n : ℕ} (z : Dom n) :
    left p n (Quot.mk (baseRel p) z) = z.1.val := rfl

@[simp] theorem right_mk (p : ℕ) [NeZero p] {n : ℕ} (z : Dom n) :
    right p n (Quot.mk (baseRel p) z) = z.2.1.val := rfl

theorem continuous_left (p n : ℕ) [NeZero p] : Continuous (left p n) := by
  unfold left
  apply continuous_quot_lift
  exact continuous_subtype_val.comp continuous_fst

theorem continuous_right (p n : ℕ) [NeZero p] : Continuous (right p n) := by
  unfold right
  apply continuous_quot_lift
  exact continuous_subtype_val.comp (continuous_fst.comp continuous_snd)

def U (p n : ℕ) [NeZero p] := {t : Disk p n | 0 < left p n t}

def V (p n : ℕ) [NeZero p] := {t : Disk p n | 0 < right p n t}

theorem open_left (p n : ℕ) [NeZero p] : IsOpen (U p n) :=
  isOpen_lt continuous_const (continuous_left p n)

theorem open_right (p n : ℕ) [NeZero p] : IsOpen (V p n) :=
  isOpen_lt continuous_const (continuous_right p n)

theorem on_intersection {p n K : ℕ} [NeZero p] (h : Extended p n K) :
    ∃ s : Disk p n → Total p n K, Continuous s ∧
      (∀ t, projection p n K (s t) = t) ∧
      ∀ t, 0 < size p n K (s t) ↔ t ∈ U p n ∩ V p n := by
  obtain ⟨s,hc,hs,hn,_⟩ := h
  refine ⟨s,hc,hs,fun t => ?_⟩
  induction t using Quot.inductionOn with
  | _ z =>
    rw [hn]
    change 0 < z.1.val * z.2.1.val ↔ 0 < z.1.val ∧ 0 < z.2.1.val
    rw [mul_pos_iff]
    exact or_iff_left (fun hneg => (not_lt_of_ge z.1.property.1) hneg.1)

#print axioms open_left
#print axioms open_right
#print axioms on_intersection

end GrossCrossings.Directional.LensCone59
