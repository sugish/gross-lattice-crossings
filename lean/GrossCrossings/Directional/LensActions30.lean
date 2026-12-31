import GrossCrossings.Directional.LensSphere30
import GrossCrossings.Directional.LensCubeRoot30
import GrossCrossings.Directional.LensCells30

/-!
# Product carriers for two commuting rotations of the three-sphere

Both rotations use the same generator. The first acts on the first point
and the second on the second point.
-/

noncomputable section

namespace GrossCrossings.Directional.LensActions30

open LensSphere30
open LensCubeRoot30 (w w_pow_three w_re)

abbrev X := S 2 × S 2

def g (x : S 2) : S 2 := w • x
def G (x : X) : X := (g x.1, x.2)
def H (x : X) : X := (x.1, g x.2)

theorem isometry_g : Isometry g := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  exact (scalarIso (n := 2) w).isometry.dist_eq (x : E 2) (y : E 2)

theorem isometry_G : Isometry G := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  simp only [G, Prod.dist_eq, isometry_g.dist_eq]

theorem isometry_H : Isometry H := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  simp only [H, Prod.dist_eq, isometry_g.dist_eq]

theorem commute : Function.Commute G H := fun _ => rfl

theorem cube_g (x : S 2) : g (g (g x)) = x := by
  have hw : w ^ 3 = 1 := Subtype.ext w.property
  unfold g
  rw [← mul_smul, ← mul_smul, ← pow_two, ← pow_succ, hw, one_smul]

theorem cube_G (x : X) : G (G (G x)) = x := by
  simp only [G, cube_g]

theorem cube_H (x : X) : H (H (H x)) = x := by
  simp only [H, cube_g]

/-- The scalar quotient used on each factor is Hausdorff. -/
theorem t2 : T2Space (L 2) := inferInstance

def D (i j : ℕ) : Set X :=
  LensCells30.D (w.val : ℂ) i ×ˢ LensCells30.D (w.val : ℂ) j

theorem nonempty : ∃ x0, x0 ∈ D 0 0 := by
  obtain ⟨p, hp⟩ := (LensCells30.cells _ w_pow_three w_re).1
  exact ⟨(p, p), hp, hp⟩

theorem cells (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 2) :
    IsCompact (D i j) ∧ ContractibleSpace ↥(D i j) := by
  have hc := (LensCells30.cells _ w_pow_three w_re).2.2
  obtain ⟨hsi, hci⟩ := hc i hi
  obtain ⟨hsj, hcj⟩ := hc j (by omega)
  refine ⟨hsi.prod hsj, ?_⟩
  exact (Homeomorph.Set.prod (LensCells30.D (w.val : ℂ) i)
    (LensCells30.D (w.val : ℂ) j)).contractibleSpace_iff.mpr inferInstance

/-- Each carrier contains its predecessor and its translate. At an even
step it contains the double translate as well. -/
def Step (u : X → X) (k : ℕ) (A B : Set X) : Prop :=
  A ⊆ B ∧ Set.MapsTo u A B ∧ (k % 2 = 0 → Set.MapsTo (u ∘ u) A B)

private theorem single (i : ℕ) (hi : i ≤ 3) (hp : 0 < i) (x : S 2)
    (hx : x ∈ LensCells30.D (w.val : ℂ) (i-1)) :
    x ∈ LensCells30.D (w.val : ℂ) i ∧ g x ∈ LensCells30.D (w.val : ℂ) i ∧
      (i % 2 = 0 → g (g x) ∈ LensCells30.D (w.val : ℂ) i) := by
  obtain ⟨ha, hb, hc⟩ :=
    (LensCells30.cells _ w_pow_three w_re).2.1 (i-1) (by omega) x hx
  rw [Nat.sub_add_cancel hp] at ha hb hc
  refine ⟨ha, hb, fun he => hc ?_⟩
  exact Nat.odd_iff.mpr (by omega)

theorem step_G (i j : ℕ) (hi : i ≤ 3) (_hj : j ≤ 2) (hp : 0 < i) :
    Step G i (D (i-1) j) (D i j) := by
  refine ⟨fun x hx => ⟨(single i hi hp x.1 hx.1).1, hx.2⟩, ?_, ?_⟩
  · exact fun x hx => ⟨(single i hi hp x.1 hx.1).2.1, hx.2⟩
  · exact fun he x hx => ⟨(single i hi hp x.1 hx.1).2.2 he, hx.2⟩

theorem step_H (i j : ℕ) (_hi : i ≤ 3) (hj : j ≤ 2) (hp : 0 < j) :
    Step H j (D i (j-1)) (D i j) := by
  have hj' : j ≤ 3 := by omega
  refine ⟨fun x hx => ⟨hx.1, (single j hj' hp x.2 hx.2).1⟩, ?_, ?_⟩
  · exact fun x hx => ⟨hx.1, (single j hj' hp x.2 hx.2).2.1⟩
  · exact fun he x hx => ⟨hx.1, (single j hj' hp x.2 hx.2).2.2 he⟩

#print axioms isometry_G
#print axioms isometry_H
#print axioms commute
#print axioms cube_G
#print axioms cube_H
#print axioms t2
#print axioms nonempty
#print axioms cells
#print axioms step_G
#print axioms step_H

end GrossCrossings.Directional.LensActions30
