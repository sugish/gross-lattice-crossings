import GrossCrossings.Directional.LensAgreement40

/-! Cancellation of the actual pasted section classes. A chart,
single-slot deformations, a permutation homotopy and local support
representatives remain inputs. There is no abstract product or
cohomology calculation in the hypotheses of the pole criterion. -/

noncomputable section
namespace GrossCrossings.Directional.LensRecipes40.Chart

open LensSphere31 LensPoleClass38 LensDescent39 LensWedge39 LensLocalSlot40
open LensCost37 LensSupport38 LensArity40

variable {p q r Q n t d w : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}
  {A : Type}

/-- A local representative meeting the requested dimensions can be
chosen independently at each slot. -/
def available (C : Chart A r t n w hs) (x : A) (a b c : ℕ) : Prop :=
  ∀ i, ∃ u, C.rep i x u ∧ Slot C.dims (n+w+1) i u (a,b,c)

def ExtendsNorth (C : Chart A r t n w hs) (x : A) : Prop :=
  ∃ f, C.Valid (fun _ => x) f ∧
    ∀ i, ∃ s : Sections p q r Z hs, LensDescent39.mk s = north r hs ∧
      ∀ z, dim C.dims i z ≤ n+w+1 → s.val z = f i z

/-- Only one tuple of compatible extensions is needed. Representatives
picked by arbitrary choice need not extend over the entire region. -/
theorem value_north (C : Chart A r t n w hs) (paths : C.Paths)
    {x : A} (h : C.ExtendsNorth x) :
    C.value (fun _ => x) = north (t*r) hs := by
  obtain ⟨f, hf, ex⟩ := h
  choose s hv he using ex
  rw [← C.independent paths hf]
  exact LensLocalNorth40.north_eq (dim C.dims) (by omega : n ≤ n+w+1) C.bound
    f (C.cond hf).hl s he hv _ (fun _ => rfl)

theorem fits (C : Chart A r (2*Q-1) n w hs)
    (hc : IsClosed Z) (hq : q < (2*Q-1)*r)
    (paths : C.Paths) (budget : ∀ z, Budget Q n w (List.ofFn (C.dims z))) :
    letI := LensBorsuk39.addition hc hq hs
    Fits C.available (lift C.value) Q n w := by
  let _ := LensBorsuk39.addition hc hq hs
  apply fit_of_local hc hq C.dims (n+w+1) C.rep budget
  · exact fun _ _ _ _ i h => h i
  · intro x f h
    rw [lift_ofFn]
    exact C.presents (C.independent paths) (x := x) h

/-- This version only asks for the indicated multiples of X, the
single mixed term and the single right term. No filtration or
primary homomorphism needs to be supplied. -/
theorem poles [AddCommGroup A] (C : Chart A r (2*p^d-1) n w hs)
    (hc : IsClosed Z) (hq : q < (2*p^d-1)*r) (hp : p.Prime) (hw : w ≤ d)
    (paths : C.Paths) (wedges : C.Wedges) (swaps : C.Swaps)
    (budget : ∀ z, Budget (p^d) n w (List.ofFn (C.dims z)))
    (X Y E : A) (northData : C.ExtendsNorth (X+Y+E))
    (left : ∀ s : ℕ, C.available ((p^s : ℕ) • X)
      (n + min s (w+1)) 0 (n + min s (w+1)))
    (right : C.available Y 0 n n) (mixed : C.available E 0 0 (n+1)) :
    north ((2*p^d-1)*r) hs = south ((2*p^d-1)*r) hs := by
  let _ := LensBorsuk39.addition hc hq hs
  have hleft : C.available X n 0 n := by simpa using left 0
  have hz := vanish (lift C.value) (lift_perm C.value (C.symmetric (C.independent paths) swaps))
    (lift_add C.value (C.add hc hq (C.independent paths) wedges)) hp hw X Y E
    hleft right mixed left (C.fits hc hq paths budget)
  rw [lift_replicate, C.value_north paths northData] at hz
  exact hz.trans (LensBorsuk39.zero hc hq).symm

#print axioms fits
#print axioms poles
end GrossCrossings.Directional.LensRecipes40.Chart
