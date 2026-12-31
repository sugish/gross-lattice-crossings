import GrossCrossings.Directional.LensSphere31
import GrossCrossings.Directional.LensMotionLabel30
import GrossCrossings.Directional.LensTC30
import GrossCrossings.Directional.LensColors32
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Planner labels on products of odd spheres at any nonzero order

Pull back the endpoints of a lens space planner along zero padding. Negating
the additive coordinate of the endpoint label gives steps +1 on the first
sphere and -1 on the second. The closed shrinking in `LensColors32` gives
a uniform separation radius for pairs of the same color.
-/

noncomputable section

namespace GrossCrossings.Directional.LensLabels32

open LensSphere31

abbrev X (k : ℕ) := S (k + 1) × S (k + 1)

variable {p m k : ℕ} [NeZero p]

def g (w : C p) (x : X k) : X k := (w • x.1, x.2)
def h (w : C p) (x : X k) : X k := (x.1, w • x.2)

private abbrev q (p m : ℕ) [NeZero p] : S (m + 1) → L p (m + 1) :=
  Quotient.mk (MulAction.orbitRel (C p) (S (m + 1)))

private abbrev proj (p : ℕ) [NeZero p] (hkm : k ≤ m) (x : X k) :
    L p (m + 1) × L p (m + 1) :=
  (q p m (pad (Nat.succ_le_succ hkm) x.1), q p m (pad (Nat.succ_le_succ hkm) x.2))

private theorem planner_label (hkm : k ≤ m) (e : C p ≃* Multiplicative (ZMod p))
    (w : C p) (hw : e w = Multiplicative.ofAdd 1)
    {U : Set (L p (m + 1) × L p (m + 1))} (hu : LensTC30.Planner U) :
    ∃ v : {x : X k // proj p hkm x ∈ U} → ZMod p, IsLocallyConstant v ∧
      (∀ x (hx : proj p hkm x ∈ U) (hgx : proj p hkm (g w x) ∈ U),
        v ⟨g w x, hgx⟩ = v ⟨x, hx⟩ + 1) ∧
      (∀ x (hx : proj p hkm x ∈ U) (hhx : proj p hkm (h w x) ∈ U),
        v ⟨h w x, hhx⟩ = v ⟨x, hx⟩ - 1) := by
  obtain ⟨P, hP, h0, h1⟩ := hu
  obtain ⟨l, hl, spec⟩ := LensMotionLabel30.exists_motion_label (covering p (m + 1)) P hP h0 h1
  let f := pad (Nat.succ_le_succ hkm)
  have hf : Continuous f := continuous_pad _
  have he (c : C p) (x : S (k + 1)) : f (c • x) = c • f x := pad_smul _ c x
  let liftPair : {x : X k // proj p hkm x ∈ U} →
      {z : S (m + 1) × S (m + 1) // (q p m z.1, q p m z.2) ∈ U} :=
    fun x => ⟨(f x.1.1, f x.1.2), x.2⟩
  have ht : Continuous liftPair :=
    ((hf.comp continuous_subtype_val.fst).prodMk
      (hf.comp continuous_subtype_val.snd)).subtype_mk _
  let label : C p → ZMod p := fun c => -(e c).toAdd
  have left (c : C p) : label (w⁻¹ * c) = label c + 1 := by
    dsimp only [label]
    rw [map_mul, map_inv, hw]
    change -(-1 + (e c).toAdd) = -(e c).toAdd + 1
    rw [neg_add_rev, neg_neg]
  have right (c : C p) : label (w * c) = label c - 1 := by
    dsimp only [label]
    rw [map_mul, hw]
    change -(1 + (e c).toAdd) = -(e c).toAdd - 1
    rw [neg_add_rev, sub_eq_add_neg]
  refine ⟨fun z => label (l (liftPair z)), (hl.comp_continuous ht).comp label, ?_, ?_⟩
  · intro x hx hgx
    have h' := spec w 1 (f x.1) (f x.2) hx (by rw [one_smul, ← he]; exact hgx)
    simp only [one_smul, mul_one, ← he] at h'
    have hg : l (liftPair ⟨g w x, hgx⟩) = w⁻¹ * l (liftPair ⟨x, hx⟩) := h'
    exact (congrArg label hg).trans (left _)
  · intro x hx hhx
    have h' := spec 1 w (f x.1) (f x.2) hx (by rw [one_smul, ← he]; exact hhx)
    simp only [one_smul, inv_one, one_mul, ← he] at h'
    have hh : l (liftPair ⟨h w x, hhx⟩) = w * l (liftPair ⟨x, hx⟩) := h'
    exact (congrArg label hh).trans (right _)

/-- The labeling exists for a generator of the full scalar group. -/
theorem from_cover_order_cyclic (hkm : k ≤ m)
    (hc : LensTC30.Cover (L p (m + 1)) (4 * k + 1)) :
    ∃ (w : C p) (ε : ℝ) (col : X k → Fin (4 * k + 1)) (val : X k → ZMod p),
      orderOf w = p ∧ 0 < ε ∧
      (∀ x, col (g w x) = col x) ∧ (∀ x, col (h w x) = col x) ∧
      (∀ x, val (g w x) = val x + 1) ∧ (∀ x, val (h w x) = val x - 1) ∧
      (∀ x y, dist x y < ε → col x = col y → val x = val y) := by
  have hcard : Nat.card (Multiplicative (ZMod p)) = p :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_eq_fintype_card.trans (ZMod.card p))
  let e : C p ≃* Multiplicative (ZMod p) :=
    mulEquivOfCyclicCardEq ((Complex.card_rootsOfUnity p).trans hcard.symm)
  let w := e.symm (Multiplicative.ofAdd 1)
  have hw : e w = Multiplicative.ofAdd 1 := e.apply_symm_apply _
  have ho : orderOf w = p := by
    rw [← e.orderOf_eq, hw, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  obtain ⟨U, hopen, hplan, hcov⟩ := hc
  choose v hv vg vh using fun i => planner_label hkm e w hw (hplan i)
  let f := pad (Nat.succ_le_succ hkm)
  have orbit (x : S (k + 1)) : q p m (f (w • x)) = q p m (f x) := by
    rw [show f (w • x) = w • f x from pad_smul _ _ _]
    exact (covering p (m + 1)).map_smul w
  have hg : proj p hkm ∘ g w = proj p hkm := funext fun x => Prod.ext (orbit x.1) rfl
  have hh : proj p hkm ∘ h w = proj p hkm := funext fun x => Prod.ext rfl (orbit x.2)
  have hq : Continuous (q p m ∘ f) := (covering p (m + 1)).continuous.comp (continuous_pad _)
  have hproj : Continuous (proj p hkm) := (hq.comp continuous_fst).prodMk (hq.comp continuous_snd)
  obtain ⟨ε, hε, col, val, step, sep⟩ :=
    LensColors32.exists_colors (g w) (h w) (proj p hkm) hg hh hproj U hopen hcov v
      (fun i x => (hv i).eventually_eq x) vg vh
  exact ⟨w, ε, col, val, ho, hε, fun x => (step x).1, fun x => (step x).2.1,
    fun x => (step x).2.2.1, fun x => (step x).2.2.2, sep⟩

theorem from_cover_order (_hp : p.Prime) (hkm : k ≤ m)
    (hc : LensTC30.Cover (L p (m + 1)) (4 * k + 1)) :
    ∃ (w : C p) (ε : ℝ) (col : X k → Fin (4 * k + 1)) (val : X k → ZMod p),
      orderOf w = p ∧ 0 < ε ∧
      (∀ x, col (g w x) = col x) ∧ (∀ x, col (h w x) = col x) ∧
      (∀ x, val (g w x) = val x + 1) ∧ (∀ x, val (h w x) = val x - 1) ∧
      (∀ x y, dist x y < ε → col x = col y → val x = val y) :=
  from_cover_order_cyclic hkm hc

/-- The form used by the finite coloring obstruction. -/
theorem from_cover (hp : p.Prime) (hkm : k ≤ m)
    (hc : LensTC30.Cover (L p (m + 1)) (4 * k + 1)) :
    ∃ (w : C p) (ε : ℝ) (col : X k → Fin (4 * k + 1)) (val : X k → ZMod p),
      0 < ε ∧
      (∀ x, col (g w x) = col x) ∧ (∀ x, col (h w x) = col x) ∧
      (∀ x, val (g w x) = val x + 1) ∧ (∀ x, val (h w x) = val x - 1) ∧
      (∀ x y, dist x y < ε → col x = col y → val x = val y) := by
  obtain ⟨w, ε, col, val, _, hs⟩ := from_cover_order hp hkm hc
  exact ⟨w, ε, col, val, hs⟩

#print axioms from_cover_order
#print axioms from_cover

end GrossCrossings.Directional.LensLabels32
