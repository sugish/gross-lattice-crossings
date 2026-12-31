import GrossCrossings.Directional.LensJoinClosed41
import GrossCrossings.Directional.LensTietze37

/-!
# Equivariant vector extension from a join sublevel

Both label shifts act on the ambient arrays, without positivity or
normalization requirements. On the closed sublevel the inverse rotation
in each term of the average recovers the original sphere value.
-/

noncomputable section
namespace GrossCrossings.Directional.LensJoinExtend41

open LensSphere31 LensJoinModel41

variable {p N k m : ℕ}

def turn (a : C p × C p) (x : Pair p N) : Pair p N :=
  (fun i g => x.1 i (a.1⁻¹ * g), fun i g => x.2 i (a.2⁻¹ * g))

theorem turn_moves (a : C p × C p) (x : Pair p N) :
    MovesBy a.1 a.2 x (turn a x) := by
  constructor <;> intro i g <;> simp only [turn, inv_mul_cancel_left]

theorem eq_turn {a b : C p} {x y : Pair p N} (h : MovesBy a b x y) :
    y = turn (a,b) x := by
  apply Prod.ext
  · funext i g
    simpa only [turn, mul_inv_cancel_left] using h.1 i (a⁻¹ * g)
  · funext i g
    simpa only [turn, mul_inv_cancel_left] using h.2 i (b⁻¹ * g)

theorem turn_mul (a b : C p × C p) (x : Pair p N) :
    turn (a * b) x = turn a (turn b x) := by
  simp only [turn, Prod.fst_mul, Prod.snd_mul, mul_inv_rev, mul_assoc]

theorem turn_continuous (a : C p × C p) : Continuous (turn (N := N) a) := by
  exact (continuous_pi fun i => continuous_pi fun g =>
    (continuous_apply (a.1⁻¹ * g)).comp ((continuous_apply i).comp continuous_fst)).prodMk
    (continuous_pi fun i => continuous_pi fun g =>
    (continuous_apply (a.2⁻¹ * g)).comp ((continuous_apply i).comp continuous_snd))

private def χ : C p × C p →* C p :=
  (MonoidHom.fst _ _)⁻¹ * MonoidHom.snd _ _

variable [Fintype (C p)]

theorem turn_good (a : C p × C p) {x : Pair p N} (hx : Good x) : Good (turn a x) :=
  (turn_moves a x).good hx

variable [NeZero p]

theorem turn_lowSet (a : C p × C p) {x : Pair p N} (hx : x ∈ lowSet p N m) :
    turn a x ∈ lowSet p N m :=
  (turn_moves a x).mem_lowSet hx

omit [Fintype (C p)] in
private theorem rot_mul (a b : C p) (x : E k) :
    scalarIso (a * b) x = scalarIso a (scalarIso b x) :=
  mul_smul (a.val : ℂ) (b.val : ℂ) x

/-- The extension is sphere-valued on the sublevel and vector-valued elsewhere. -/
theorem extend (f : ↥(lowSet p N m) → S k) (hf : Continuous f)
    (he : ∀ (a b : C p) (x y : ↥(lowSet p N m)),
      MovesBy a b x.val y.val → f y = (a⁻¹*b) • f x) :
    ∃ c : Pair p N → E k, Continuous c ∧
      (∀ (a b : C p) x y, MovesBy a b x y → c y = ((a⁻¹*b).val : ℂ) • c x) ∧
      ∀ x : ↥(lowSet p N m), c x.val = (f x).val := by
  obtain ⟨g,hg,hgf⟩ := LensTietze37.extend (LensJoinClosed41.isClosed_lowSet p N m)
    (fun x => (f x).val) (continuous_subtype_val.comp hf)
  let w := (Fintype.card (C p × C p) : ℝ)⁻¹
  have hcard : 0 < (Fintype.card (C p × C p) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : ∑ _a : C p × C p, w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard.ne'
  let c (z : Pair p N) := ∑ a : C p × C p, w • scalarIso (χ a)⁻¹ (g (turn a z))
  refine ⟨c, ?_, ?_, ?_⟩
  · exact continuous_finsetSum _ fun a _ =>
      ((scalarIso (n := k) (χ a)⁻¹).continuous.comp (hg.comp (turn_continuous a))).const_smul w
  · intro a b x y h
    rw [eq_turn h]
    change c (turn (a,b) x) = scalarIso (χ (a,b)) (c x)
    unfold c
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulRight (a,b)) _ _ ?_
    intro u
    rw [map_smul, ← rot_mul, show Equiv.mulRight (a,b) u = u * (a,b) by rfl,
      map_mul, mul_inv_rev, mul_inv_cancel_left, turn_mul]
  · intro x
    have hterm (a : C p × C p) :
        scalarIso (χ a)⁻¹ (g (turn a x.val)) = (f x).val := by
      let y : ↥(lowSet p N m) := ⟨turn a x.val,turn_lowSet a x.property⟩
      have hg' : g (turn a x.val) = scalarIso (χ a) (f x).val :=
        (hgf y).trans (congrArg Subtype.val (he a.1 a.2 x y (turn_moves a x.val)))
      rw [hg', ← rot_mul, inv_mul_cancel]
      exact one_smul ℂ _
    unfold c
    simp only [hterm, ← Finset.sum_smul, hw, one_smul]

#print axioms extend
end GrossCrossings.Directional.LensJoinExtend41
