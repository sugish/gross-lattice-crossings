import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Faces and barycentric weights of a join of regular polygons

The cyclic group at order p rotates a polygon with 3p vertices by multiples
of three steps. A face and each of its nonidentity translates have disjoint
vertex sets, including for edges across the cyclic seam. Summing barycentric
coordinates over either face distinguishes points supported on the two faces.
-/

namespace GrossCrossings.Directional.LensTag40

abbrev V (p : ℕ) (I : Type*) := I × ZMod (3 * p)

variable {p : ℕ} [NeZero p] {I : Type*}

/-- The three-step rotation parameter. -/
def tag (g : ZMod p) : ZMod (3 * p) := ((3 * g.val : ℕ) : ZMod (3 * p))

theorem tag_val (g : ZMod p) : (tag g).val = 3 * g.val :=
  ZMod.val_natCast_of_lt (by have := g.val_lt; omega)

omit [NeZero p] in
@[simp] theorem tag_zero : tag (0 : ZMod p) = 0 := by simp [tag]

theorem tag_add (g h : ZMod p) : tag (g + h) = tag g + tag h := by
  apply ZMod.val_injective
  rw [tag_val]
  by_cases hh : g.val + h.val < p
  · rw [ZMod.val_add_of_lt hh, ZMod.val_add_of_lt (show (tag g).val + (tag h).val < 3 * p by
      rw [tag_val, tag_val]; omega), tag_val, tag_val]
    omega
  · rw [ZMod.val_add_of_le (le_of_not_gt hh),
      ZMod.val_add_of_le (show 3 * p ≤ (tag g).val + (tag h).val by
        rw [tag_val, tag_val]; omega), tag_val, tag_val]
    omega

def shift (g : ZMod p) (x : V p I) : V p I := (x.1, x.2 + tag g)

omit [NeZero p] in
@[simp] theorem shift_zero (x : V p I) : shift 0 x = x := by simp [shift]

theorem shift_add (g h : ZMod p) (x : V p I) :
    shift (g + h) x = shift g (shift h x) := by
  simp only [shift, tag_add, add_assoc, add_comm (tag g) (tag h)]

/-- A face meets each polygon in a subset of an edge. Only the pairwise
condition is needed, so the result also covers any subset satisfying it. -/
def Face (F : Finset (V p I)) : Prop :=
  ∀ (i : I) (a b : ZMod (3 * p)), (i, a) ∈ F → (i, b) ∈ F →
    a = b ∨ a = b + 1 ∨ b = a + 1

private theorem gap {g : ZMod p} (hg : g ≠ 0) :
    tag g ≠ 0 ∧ tag g ≠ 1 ∧ tag g + 1 ≠ 0 := by
  have hv := g.val_lt
  have hz : g.val ≠ 0 := by
    intro he
    apply hg
    apply ZMod.val_injective
    simpa using he
  have hone : (1 : ZMod (3 * p)).val = 1 := by
    simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (show 1 < 3 * p by omega)
  have hsum : (tag g).val + (1 : ZMod (3 * p)).val < 3 * p := by
    rw [tag_val, hone]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have ha := congrArg ZMod.val he
    rw [tag_val, ZMod.val_zero] at ha
    omega
  · intro he
    have ha := congrArg ZMod.val he
    rw [tag_val, hone] at ha
    omega
  · intro he
    have ha := congrArg ZMod.val he
    rw [ZMod.val_add_of_lt hsum, tag_val, hone, ZMod.val_zero] at ha
    omega

/-- No vertex of a face rotates back into that face under a nonzero shift. -/
theorem shift_not_mem {g : ZMod p} {F : Finset (V p I)}
    (hf : Face F) (hg : g ≠ 0) {x : V p I} (hx : x ∈ F) :
    shift g x ∉ F := by
  rcases x with ⟨i, a⟩
  intro hy
  obtain ⟨h0, h1, h2⟩ := gap hg
  rcases hf i (a + tag g) a hy hx with he | he | he
  · exact h0 (add_left_cancel (he.trans (add_zero a).symm))
  · exact h1 (add_left_cancel he)
  · rw [add_assoc] at he
    exact h2 (add_left_cancel (he.symm.trans (add_zero a).symm))

variable [DecidableEq I]

def translate (g : ZMod p) (F : Finset (V p I)) := F.image (shift g)

omit [NeZero p] in
@[simp] theorem translate_zero (F : Finset (V p I)) : translate 0 F = F := by
  ext x
  simp [translate]

theorem translate_add (g h : ZMod p) (F : Finset (V p I)) :
    translate (g + h) F = translate g (translate h F) := by
  simp only [translate, Finset.image_image, Function.comp_def]
  exact Finset.image_congr (fun x _ => shift_add g h x)

theorem disjoint_translate {g : ZMod p} {F : Finset (V p I)}
    (hf : Face F) (hg : g ≠ 0) : Disjoint F (translate g F) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hy
  exact shift_not_mem hf hg hy' hx

/-- The entire orbit is pairwise disjoint on vertices. -/
theorem disjoint_pair {g h : ZMod p} {F : Finset (V p I)}
    (hf : Face F) (hne : g ≠ h) : Disjoint (translate g F) (translate h F) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨v, hv, hvx⟩ := Finset.mem_image.mp hx
  obtain ⟨w, hw, hwx⟩ := Finset.mem_image.mp hy
  have he : shift (g - h) v = w := by
    rw [sub_eq_neg_add, shift_add, hvx, ← hwx, ← shift_add, neg_add_cancel, shift_zero]
  exact shift_not_mem hf (sub_ne_zero.mpr hne) hv (he.symm ▸ hw)

noncomputable def beta (F : Finset (V p I)) (x : V p I → ℝ) : ℝ :=
  ∑ v ∈ F, x v

variable [Fintype I]

def Supported (F : Finset (V p I)) (x : V p I → ℝ) : Prop :=
  (∑ v, x v) = 1 ∧ ∀ v ∉ F, x v = 0

omit [DecidableEq I] in
theorem beta_pair {F E : Finset (V p I)} {x : V p I → ℝ}
    (h : Disjoint F E) (hx : Supported F x) :
    beta F x = 1 ∧ beta E x = 0 := by
  constructor
  · exact (Finset.sum_subset (Finset.subset_univ F) (fun v _ hv => hx.2 v hv)).trans hx.1
  · exact Finset.sum_eq_zero (fun v hv => hx.2 v (fun h' => Finset.disjoint_left.mp h h' hv))

theorem beta_translate {g : ZMod p} {F : Finset (V p I)} {x : V p I → ℝ}
    (hf : Face F) (hg : g ≠ 0) (hx : Supported F x) :
    beta F x = 1 ∧ beta (translate g F) x = 0 :=
  beta_pair (disjoint_translate hf hg) hx

theorem beta_translate_symm {g : ZMod p} {F : Finset (V p I)} {x : V p I → ℝ}
    (hf : Face F) (hg : g ≠ 0) (hx : Supported (translate g F) x) :
    beta (translate g F) x = 1 ∧ beta F x = 0 :=
  beta_pair (disjoint_translate hf hg).symm hx

#print axioms shift_add
#print axioms disjoint_translate
#print axioms beta_translate
#print axioms beta_translate_symm

end GrossCrossings.Directional.LensTag40
