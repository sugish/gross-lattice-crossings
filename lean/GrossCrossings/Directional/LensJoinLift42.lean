import GrossCrossings.Directional.LensJoinExtend41
import GrossCrossings.Directional.LensHomotopy42

/-!
# Relative homotopy extension on pairs of joins

We restrict both label shifts to the upper sublevel. The sublevel
of smaller total dimension is closed and invariant. The action
instances are local so the statement only uses `MovesBy`.
-/

noncomputable section
namespace GrossCrossings.Directional.LensJoinLift42

open LensSphere31 LensJoinModel41 LensJoinExtend41 LensNormalize39

variable {p N k m : ℕ} [NeZero p] [Fintype (C p)]

local instance : MulAction (C p × C p) ↥(lowSet p N m) where
  smul a x := ⟨turn a x.val,turn_lowSet a x.property⟩
  one_smul x := by
    apply Subtype.ext
    change turn 1 x.val = x.val
    simp [turn]
  mul_smul a b x := Subtype.ext (turn_mul a b x.val)

local instance : ContinuousConstSMul (C p × C p) ↥(lowSet p N m) where
  continuous_const_smul a :=
    ((turn_continuous a).comp continuous_subtype_val).subtype_mk _

private theorem moves (a : C p × C p) (x : ↥(lowSet p N m)) :
    MovesBy a.1 a.2 x.val (a • x).val := turn_moves a x.val

/-- The homotopy only needs to satisfy its hypotheses on the lower
sublevel. No condition on its other values is used. -/
theorem extend (r : ℕ) {f : ↥(lowSet p N m) → E k × ℝ}
    {H : ↥(lowSet p N m) × unitInterval → E k × ℝ}
    (hf : Continuous f) (hu : ∀ x, normSq (f x) = 1)
    (he : ∀ (a b : C p) (x y : ↥(lowSet p N m)), MovesBy a b x.val y.val → f y = f x)
    (hh : ContinuousOn H {z | ht z.1.val ≤ r})
    (hv : ∀ x : ↥(lowSet p N m), ht x.val ≤ r → ∀ t, normSq (H (x,t)) = 1)
    (hg : ∀ (a b : C p) (x y : ↥(lowSet p N m)), MovesBy a b x.val y.val →
      ht x.val ≤ r → ∀ t, H (y,t) = H (x,t))
    (h0 : ∀ x : ↥(lowSet p N m), ht x.val ≤ r → H (x,0) = f x) :
    ∃ K : ↥(lowSet p N m) × unitInterval → E k × ℝ, Continuous K ∧
      (∀ z, normSq (K z) = 1) ∧
      (∀ (a b : C p) (x y : ↥(lowSet p N m)), MovesBy a b x.val y.val →
        ∀ t, K (y,t) = K (x,t)) ∧
      (∀ x, K (x,0) = f x) ∧ ∀ x : ↥(lowSet p N m), ht x.val ≤ r → ∀ t, K (x,t) = H (x,t) := by
  let A : Set ↥(lowSet p N m) := {x | ht x.val ≤ r}
  have ha : IsClosed A :=
    (LensJoinClosed41.isClosed_ht_le p N r).preimage continuous_subtype_val
  have hi : ∀ a : C p × C p, ∀ x ∈ A, a • x ∈ A :=
    fun a x hx => (moves a x).ht_eq.trans_le hx
  obtain ⟨K,hK,huK,heK,hK0,hKA⟩ := LensHomotopy42.extend ha hi hf hu
    (fun a x => he a.1 a.2 x _ (moves a x)) hh hv
    (fun a x => hg a.1 a.2 x _ (moves a x)) h0
  refine ⟨K,hK,huK,?_,hK0,hKA⟩
  intro a b x y h t
  have hy : y = (a,b) • x := Subtype.ext (eq_turn h)
  rw [hy,heK]

/-- Inclusion of the lower sublevel into the upper one. -/
def incl {r : ℕ} (hr : r ≤ m) (x : ↥(lowSet p N r)) : ↥(lowSet p N m) :=
  ⟨x.val,x.property.1,x.property.2.trans hr⟩

/-- A version where the prescribed homotopy is defined only on the
lower sublevel. No prior extension of that map is needed. -/
theorem extend_sublevel {r : ℕ} (hr : r ≤ m) {f : ↥(lowSet p N m) → E k × ℝ}
    {H : ↥(lowSet p N r) × unitInterval → E k × ℝ}
    (hf : Continuous f) (hu : ∀ x, normSq (f x) = 1)
    (he : ∀ (a b : C p) (x y : ↥(lowSet p N m)), MovesBy a b x.val y.val → f y = f x)
    (hh : Continuous H) (hv : ∀ z, normSq (H z) = 1)
    (hg : ∀ (a b : C p) (x y : ↥(lowSet p N r)), MovesBy a b x.val y.val →
      ∀ t, H (y,t) = H (x,t))
    (h0 : ∀ x, H (x,0) = f (incl hr x)) :
    ∃ K : ↥(lowSet p N m) × unitInterval → E k × ℝ, Continuous K ∧
      (∀ z, normSq (K z) = 1) ∧
      (∀ (a b : C p) (x y : ↥(lowSet p N m)), MovesBy a b x.val y.val →
        ∀ t, K (y,t) = K (x,t)) ∧
      (∀ x, K (x,0) = f x) ∧ ∀ x t, K (incl hr x,t) = H (x,t) := by
  let lower (x : ↥(lowSet p N m)) (hx : ht x.val ≤ r) : ↥(lowSet p N r) :=
    ⟨x.val,x.property.1,hx⟩
  let J (z : ↥(lowSet p N m) × unitInterval) :=
    if hz : ht z.1.val ≤ r then H (lower z.1 hz,z.2) else 0
  have hJ (x : ↥(lowSet p N m)) (hx : ht x.val ≤ r) (t : unitInterval) :
      J (x,t) = H (lower x hx,t) := dif_pos hx
  have hc : ContinuousOn J {z | ht z.1.val ≤ r} := by
    let D : Set (↥(lowSet p N m) × unitInterval) := {z | ht z.1.val ≤ r}
    let u (z : D) : ↥(lowSet p N r) × unitInterval := (lower z.val.1 z.property,z.val.2)
    have hcu : Continuous u :=
      ((continuous_subtype_val.comp continuous_subtype_val.fst).subtype_mk _).prodMk
        continuous_subtype_val.snd
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (hh.comp hcu).congr fun z => (hJ z.val.1 z.property z.val.2).symm
  have hvJ : ∀ x : ↥(lowSet p N m), ht x.val ≤ r → ∀ t, normSq (J (x,t)) = 1 := by
    intro x hx t
    rw [hJ x hx t]
    exact hv _
  have hgJ : ∀ (a b : C p) (x y : ↥(lowSet p N m)), MovesBy a b x.val y.val →
      ht x.val ≤ r → ∀ t, J (y,t) = J (x,t) := by
    intro a b x y h hx t
    rw [hJ x hx t,hJ y (h.ht_eq.trans_le hx) t]
    exact hg a b (lower x hx) (lower y (h.ht_eq.trans_le hx)) h t
  have h0J : ∀ x : ↥(lowSet p N m), ht x.val ≤ r → J (x,0) = f x := by
    intro x hx
    exact (hJ x hx 0).trans (h0 (lower x hx))
  obtain ⟨K,hK,huK,heK,hK0,hKA⟩ := extend r hf hu he hc hvJ hgJ h0J
  exact ⟨K,hK,huK,heK,hK0,fun x t =>
    (hKA (incl hr x) x.property.2 t).trans (hJ (incl hr x) x.property.2 t)⟩

#print axioms extend
#print axioms extend_sublevel

end GrossCrossings.Directional.LensJoinLift42
