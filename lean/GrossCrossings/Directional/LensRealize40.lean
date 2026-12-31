import GrossCrossings.Directional.LensFaceProduct40
import GrossCrossings.Directional.LensPeriod40
import GrossCrossings.Directional.LensFormal40
import GrossCrossings.Directional.LensFiltration40

/-! The interface to OnFaces in terms of local maps. The three labels
are formal integer combinations. We construct the target monoid, the
list operation, the support proof and all algebraic components. -/

noncomputable section
namespace GrossCrossings.Directional.LensRealize40

open LensSphere31 LensPoleClass38 LensDescent39 LensRecipes40 LensFormal40
open LensRestriction38 LensSupport38 LensSkeleton36 LensZero38

variable {p b d w q : ℕ} [NeZero p]

/-- Remaining inputs on a single union of faces. A label (a,b,c) stands
for aX + bY + cE. The coordinates of Z are (1,1,1). The congruence
condition is used only to select representatives, not as a criterion for
equality of scalar homotopy classes. -/
structure Local (p b d w q : ℕ) [NeZero p] where
  chart : Chart A₀ (p^b) (2*p^d-1) (2*p^b) w
    (stable p q (p^b-b*(p-1)))
  budget : ∀ z, Budget (p^d) (2*p^b) w (List.ofFn (chart.dims z))
  paths : chart.Paths
  wedges : chart.Wedges
  swaps : chart.Swaps
  north : chart.ExtendsNorth LensFormal40.Z
  left : ∀ i, i ≤ w+1 → ∀ k : ℤ,
    chart.available (k • ((p^i : ℕ) • X)) (2*p^b+i) 0 (2*p^b+i)
  right : chart.available Y 0 (2*p^b) (2*p^b)
  extra : ∀ v : A₀, (p : ℤ) ∣ v.1 → (p : ℤ) ∣ v.2.1 →
    chart.available v 0 0 (2*p^b+1)

/-- The comparison bijection is literally the identity on components.
The primary ring is a bookkeeping ring, with no identification with the
cohomology ring of the product. -/
def Local.calculation (L : Local p b d w q) (hq : q < (2*p^d-1)*p^b) :
    Calculation p b d w q := by
  let hs := stable p q (p^b-b*(p-1))
  have hc := closed q (p^b-b*(p-1))
  let _ := LensBorsuk39.addition hc hq hs
  have hi : L.chart.Independent := L.chart.independent L.paths
  refine {
    A := A₀
    B := Classes p q ((2*p^d-1)*p^b) _ hs
    R := R p
    X := X
    Y := Y
    Z := LensFormal40.Z
    x := x p
    y := y p
    hx := hx p
    hy := hy p
    primary := primary p
    hX := hX p b
    hY := hY p b
    hZ := hZ p b
    G := (primary p).ker
    ker := fun _ hv => hv
    F := LensFiltration40.F p X
    base := LensFiltration40.base p X
    steps := LensPeriod40.steps p (2*p^b) w _ (fun i _ => LensFiltration40.raise p X i)
    Ψ := LensArity40.lift L.chart.value
    sym := LensArity40.lift_perm L.chart.value (L.chart.symmetric hi L.swaps)
    add := LensArity40.lift_add L.chart.value (L.chart.add hc hq hi L.wedges)
    cost := L.chart.available
    left := ?_
    right := L.right
    extra := ?_
    support := L.chart.fits hc hq L.paths L.budget
    identify := Equiv.refl _
    unit := (LensBorsuk39.zero hc hq).symm
    value := ?_
  }
  · intro i hi' v hv
    obtain ⟨k, rfl⟩ := LensFiltration40.mem_iff.mp hv
    exact L.left i hi' k
  · intro v hv
    obtain ⟨l,r⟩ := (primary_eq_zero_iff p v).mp hv
    exact L.extra v l r
  · exact (LensArity40.lift_replicate L.chart.value LensFormal40.Z).trans
      (L.chart.value_north L.paths L.north)

/-- All remaining data are geometric, on the same face union. -/
def Charts (p : ℕ) [NeZero p] : Prop :=
  ∀ j : ℕ, let b := stride p j
           let C := b*(p-1)
           let q := p^(2*C+b)
           LensRectFrame36.ScalarFrame p (size p j) (p^b) →
           Nonempty (Local p b (2*C) (2*C-2) q)

theorem onFaces (hp : p.Prime) (h : Charts p) : OnFaces p := by
  intro j b c q frame
  obtain ⟨L⟩ := h j frame
  exact ⟨L.calculation (LensBorsuk39.rank_lt hp (b := b) (by unfold b stride; omega))⟩

theorem unbounded (hp : p.Prime) (ho : Odd p) (h : Charts p) (N M : ℕ) :
    ∃ a : ℕ, 1 ≤ a ∧ N < p^a ∧ LensProfile31.T p (p^a-1) + M < LensProfile31.T p (p^a) :=
  LensRestriction38.unbounded hp ho (onFaces hp h) N M

#print axioms Local.calculation
#print axioms onFaces
#print axioms unbounded
end GrossCrossings.Directional.LensRealize40
