import GrossCrossings.Directional.LensJoinLift42

/-!
# The precise remaining test for raising a scalar representative

Use the pair of joins with *invariant* values in the ordinary sphere.
A relative nullhomotopy need only be given on the smaller sublevel.
In particular we may take the two heights to be 2P-2 and 2P.
-/

namespace GrossCrossings.Directional.LensJoinRaise42

open LensSphere31 LensNormalize39 LensJoinModel41 LensJoinLift42

variable {p N k s r m : ℕ} [NeZero p] [Fintype (C p)]

def Relative (s : ℕ) (H : ↥(lowSet p N m) × unitInterval → E k × ℝ) : Prop :=
  Continuous H ∧ (∀ z, normSq (H z) = 1) ∧
  (∀ (a b : C p) (x y : ↥(lowSet p N m)), MovesBy a b x.val y.val →
    ∀ t, H (y,t) = H (x,t)) ∧
  ∀ x : ↥(lowSet p N m), ht x.val ≤ s → ∀ t, H (x,t) = (0,-1)

theorem raise_iff (hs : s ≤ r) (hr : r ≤ m)
    {f : ↥(lowSet p N m) → E k × ℝ}
    (hf : Continuous f) (hu : ∀ x, normSq (f x) = 1)
    (he : ∀ (a b : C p) (x y : ↥(lowSet p N m)), MovesBy a b x.val y.val → f y = f x) :
    (∃ K : ↥(lowSet p N m) × unitInterval → E k × ℝ, Relative s K ∧
      (∀ x, K (x,0) = f x) ∧ ∀ x, ht x.val ≤ r → K (x,1) = (0,-1)) ↔
    (∃ H : ↥(lowSet p N r) × unitInterval → E k × ℝ, Relative s H ∧
      (∀ x, H (x,0) = f (incl hr x)) ∧ ∀ x, H (x,1) = (0,-1)) := by
  constructor
  · rintro ⟨K,⟨hK,hk,hi,hrel⟩,h0,h1⟩
    have hc : Continuous (incl (p := p) (N := N) hr) := continuous_subtype_val.subtype_mk _
    exact ⟨fun z => K (incl hr z.1,z.2),
      ⟨hK.comp ((hc.comp continuous_fst).prodMk continuous_snd),
        fun z => hk (incl hr z.1,z.2), fun a b x y e => hi a b (incl hr x) (incl hr y) e,
        fun x h => hrel (incl hr x) h⟩, fun x => h0 (incl hr x), fun x => h1 (incl hr x) x.property.2⟩
  · rintro ⟨H,⟨hH,hv,hg,hrel⟩,h0,h1⟩
    obtain ⟨K,hK,hk,hi,hK0,hKA⟩ := extend_sublevel hr hf hu he hH hv hg h0
    let down (x : ↥(lowSet p N m)) (hx : ht x.val ≤ r) : ↥(lowSet p N r) :=
      ⟨x.val,x.property.1,hx⟩
    refine ⟨K,⟨hK,hk,hi,?_⟩,hK0,?_⟩
    · intro x hx t
      exact (hKA (down x (hx.trans hs)) t).trans (hrel (down x (hx.trans hs)) hx t)
    · intro x hx
      exact (hKA (down x hx) 1).trans (h1 (down x hx))

#print axioms raise_iff
end GrossCrossings.Directional.LensJoinRaise42
