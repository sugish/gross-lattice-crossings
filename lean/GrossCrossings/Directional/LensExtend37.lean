import GrossCrossings.Directional.LensTietze37
import Mathlib.Topology.UnitInterval

/-! Exact equivariant extension of a vector field on a closed invariant cylinder. -/

noncomputable section

namespace GrossCrossings.Directional.LensExtend37

open LensSphere31

variable {p q k : ℕ} [NeZero p]

private def χ : C p × C p →* C p :=
  (MonoidHom.fst _ _)⁻¹ * MonoidHom.snd _ _

private def turn (a : C p × C p) (z : (S q × S q) × unitInterval) :
    (S q × S q) × unitInterval := ((a.1 • z.1.1, a.2 • z.1.2), z.2)

private theorem turn_mul (a b : C p × C p) (z : (S q × S q) × unitInterval) :
    turn (a * b) z = turn a (turn b z) := by
  simp only [turn, Prod.fst_mul, Prod.snd_mul, mul_smul]

private theorem turn_continuous (a : C p × C p) : Continuous (turn (q := q) a) :=
  ((continuous_fst.fst.const_smul a.1).prodMk
    (continuous_fst.snd.const_smul a.2)).prodMk continuous_snd

private theorem rot_mul (a b : C p) (x : E k) :
    scalarIso (a * b) x = scalarIso a (scalarIso b x) :=
  mul_smul (a.val : ℂ) (b.val : ℂ) x

/-- Extend over the cylinder and average with inverse rotations in the target.
The original values on the invariant subset are retained term by term. -/
theorem extend {p q k : ℕ} [NeZero p] {Z : Set (S q × S q)} (hc : IsClosed Z)
    (hs : ∀ (a b : C p) x y, (x, y) ∈ Z → (a • x, b • y) ∈ Z)
    (V : Z × unitInterval → E k) (hv : Continuous V)
    (he : ∀ (a b : C p) x y (h : (x, y) ∈ Z) t,
      V (⟨(a • x, b • y), hs a b x y h⟩, t) = ((a⁻¹ * b).val : ℂ) • V (⟨(x, y), h⟩, t)) :
    ∃ W : (S q × S q) × unitInterval → E k, Continuous W ∧
      (∀ (a b : C p) x y t, W ((a • x, b • y), t) = ((a⁻¹ * b).val : ℂ) • W ((x, y), t)) ∧
      ∀ x : Z, ∀ t, W (x.val, t) = V (x, t) := by
  classical
  let A := {z : (S q × S q) × unitInterval | z.1 ∈ Z}
  have hA : IsClosed A := hc.preimage continuous_fst
  let φ : A → Z × unitInterval := fun z => (⟨z.val.1, z.property⟩, z.val.2)
  have hφ : Continuous φ :=
    (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
  obtain ⟨g, hg, hgZ⟩ := LensTietze37.extend hA (V ∘ φ) (hv.comp hφ)
  let _ : Fintype (C p) := Fintype.ofFinite _
  let w := (Fintype.card (C p × C p) : ℝ)⁻¹
  have hcard : 0 < (Fintype.card (C p × C p) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : ∑ _a : C p × C p, w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard.ne'
  let W (z : (S q × S q) × unitInterval) :=
    ∑ a : C p × C p, w • scalarIso (χ a)⁻¹ (g (turn a z))
  refine ⟨W, ?_, ?_, ?_⟩
  · exact continuous_finsetSum _ fun a _ =>
      ((scalarIso (n := k) (χ a)⁻¹).continuous.comp (hg.comp (turn_continuous a))).const_smul w
  · intro a b x y t
    change W (turn (a, b) ((x, y), t)) = scalarIso (χ (a, b)) (W ((x, y), t))
    unfold W
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulRight (a, b)) _ _ ?_
    intro c
    rw [map_smul, ← rot_mul, show Equiv.mulRight (a, b) c = c * (a, b) by rfl,
      map_mul, mul_inv_rev, mul_inv_cancel_left, turn_mul]
  · rintro ⟨⟨x, y⟩, hxy⟩ t
    let z : Z := ⟨(x, y), hxy⟩
    have hterm (a : C p × C p) :
        scalarIso (χ a)⁻¹ (g (turn a ((x, y), t))) = V (z, t) := by
      have hg' : g (turn a ((x, y), t)) = scalarIso (χ a) (V (z, t)) :=
        (hgZ ⟨turn a ((x, y), t), hs _ _ _ _ hxy⟩).trans (he a.1 a.2 x y hxy t)
      rw [hg', ← rot_mul, inv_mul_cancel]
      exact one_smul ℂ _
    change (∑ a : C p × C p, w • scalarIso (χ a)⁻¹ (g (turn a ((x, y), t)))) = V (z, t)
    simp only [hterm, ← Finset.sum_smul, hw, one_smul]

#print axioms extend

end GrossCrossings.Directional.LensExtend37
