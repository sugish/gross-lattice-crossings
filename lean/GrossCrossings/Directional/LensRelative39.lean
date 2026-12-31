import GrossCrossings.Directional.LensControl39
import GrossCrossings.Directional.LensPairMove39
import GrossCrossings.Directional.LensDescent39
import GrossCrossings.Directional.LensAdjust39
import GrossCrossings.Directional.LensSumPath39

/-! Independence of the folded class. Move two homotopies jointly on the
closed invariant region. The motion is stationary wherever one original
value is the south pole, including both ends of the cylinder. -/

noncomputable section
namespace GrossCrossings.Directional.LensRelative39

open LensSphere31 LensPoleClass38 LensWedge39 LensDescent39 LensControl39 LensAdjust39 LensTilt37

variable {p q n : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}
  {s u : unitInterval → Sections p q n Z hs}

theorem pair (hc : IsClosed Z) (hq : q < n) (h : Continuous s) (h' : Continuous u) :
    ∃ D : Near s, ∃ B : Near u, ∀ z, atTime D.F z ≠ 0 ∨ atTime B.F z ≠ 0 := by
  have hε : (0:ℝ) < 1 / 4 := by norm_num
  obtain ⟨f,hf,ef,cf⟩ := LensSpread39.approx_lt hc s h hε
  obtain ⟨g,hg,eg,cg⟩ := LensSpread39.approx_lt hc u h' hε
  obtain ⟨F,G,hF,hG,eF,eG,cF,cG,sep⟩ :=
    LensPairMove39.perturb hq f g hf hg ef eg _ hε
  refine ⟨⟨F,hF,eF,?_⟩,⟨G,hG,eG,?_⟩,sep⟩
  · intro z t
    exact (dist_triangle _ (atTime f (z.val,t)) _).trans_lt
      ((add_lt_add (cF (z.val,t)) (cf z t)).trans_le (by norm_num))
  · intro z t
    exact (dist_triangle _ (atTime g (z.val,t)) _).trans_lt
      ((add_lt_add (cG (z.val,t)) (cg z t)).trans_le (by norm_num))

def shift (D : Near s) (u : unitInterval → Sections p q n Z hs) (t : unitInterval) :
    Sections p q n Z hs :=
  adjust (s t) (D.field u t) (D.cont u t) (D.smul u t) (D.dist_lt u t)

theorem cont (hc : IsClosed Z) (D : Near s) (h : Continuous s) (h' : Continuous u) :
    Continuous (shift D u) :=
  continuous_adjust hc s (D.field u) h (D.joint u hc h h') (D.smul u) (D.dist_lt u)

theorem fixed (D : Near s) {t : unitInterval} (h : apart (s t) (u t)) :
    shift D u t = s t :=
  adjust_eq (s t) (D.field u t) (D.cont u t) (D.smul u t) (D.dist_lt u t) (D.unchanged u t h)

theorem below {D : Near s} {B : Near u}
    (h : ∀ z, atTime D.F z ≠ 0 ∨ atTime B.F z ≠ 0) (z : Z) (t : unitInterval) :
    ((shift D u t).val z).2 < 1 ∨ ((shift B s t).val z).2 < 1 := by
  have bound (f : Sections p q n Z hs) : (f.val z).2 ≤ 1 := by
    nlinarith [f.property.1 z, sq_nonneg ‖(f.val z).1‖]
  by_contra! hn
  obtain ⟨hz,hh⟩ := height_one (s t) (D.field u t) (D.cont u t) (D.smul u t) (D.dist_lt u t) z
    ((bound (shift D u t)).antisymm hn.1)
  obtain ⟨hz',hh'⟩ := height_one (u t) (B.field s t) (B.cont s t) (B.smul s t) (B.dist_lt s t) z
    ((bound (shift B s t)).antisymm hn.2)
  exact (h (z.val,t)).elim (fun e => e (D.forced u z t hh hh' hz))
    (fun e => e (B.forced s z t hh' hh hz'))

/-- The two endpoint pairs may use entirely unrelated paths between
their components. No compatible choice of paths is assumed. -/
theorem congruent (hc : IsClosed Z) (hq : q < n) : Congruent n hs := by
  intro f g f' g' h h' hf hg
  obtain ⟨γ⟩ : Joined f f' := Quotient.exact (s := pathSetoid _) hf
  obtain ⟨δ⟩ : Joined g g' := Quotient.exact (s := pathSetoid _) hg
  obtain ⟨D,B,sep⟩ := pair hc hq γ.continuous δ.continuous
  have z : apart (γ 0) (δ 0) := by rw [γ.source,δ.source]; exact h
  have o : apart (γ 1) (δ 1) := by rw [γ.target,δ.target]; exact h'
  exact LensSumPath39.fold_eq hc h h' (shift D δ) (shift B γ)
    (cont hc D γ.continuous δ.continuous) (cont hc B δ.continuous γ.continuous)
    ((fixed D z).trans γ.source) ((fixed B z.symm).trans δ.source)
    ((fixed D o).trans γ.target) ((fixed B o.symm).trans δ.target)
    (below (D := D) (B := B) sep)

#print axioms congruent
end GrossCrossings.Directional.LensRelative39
