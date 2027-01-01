import GrossCrossings.Directional.LensKernel44
import GrossCrossings.Directional.LensClassPower44
import GrossCrossings.Directional.LensPiece44
import GrossCrossings.Directional.LensJoinRealize41
import GrossCrossings.Directional.LensJoinBottom41

/-! # A single chart and the scalar labels on the pair of joins -/

noncomputable section
namespace GrossCrossings.Directional.LensBridge45

open LensSphere31 LensNormalize39 LensJoinDim41 LensJoinModel41 LensJoinBottom41
open LensProductDomain43 LensBased44 LensAddition44 LensFormal40

variable {p N m n : ℕ} [NeZero p] [Fintype (C p)]

def raw (x : B p N m) : Pair p N := (x.val.1.val,x.val.2.val)

theorem mem (x : B p N m) : raw x ∈ lowSet p N m :=
  ⟨⟨x.val.1.property,x.val.2.property⟩,x.property⟩

def point (x : ↥(lowSet p N m)) : B p N m := ⟨rows x,x.property.2⟩

theorem continuous_point : Continuous (point (p := p) (N := N) (m := m)) :=
  continuous_rows.subtype_mk _

theorem point_move (a b : C p) (x y : B p N m)
    (h : MovesBy a b (raw x) (raw y)) : y = right b (a • x) :=
  Subtype.ext (rows_move a b ⟨_,mem x⟩ ⟨_,mem y⟩ h)

/-- A single pointwise change of frame. Continuity is only required
when the input takes the south value on the lower skeleton. -/
structure Chart (p N m n : ℕ) [NeZero p] [Fintype (C p)] where
  V : B p N m → E n × ℝ → E n × ℝ
  south : ∀ x, V x (0,-1) = (0,-1)
  unit : ∀ x v, (ht (raw x) ≤ 2*n-2 → v = (0,-1)) → normSq (V x v) = normSq v
  equiv : ∀ a b x y, MovesBy a b (raw x) (raw y) →
    ∀ v, (ht (raw x) ≤ 2*n-2 → v = (0,-1)) →
      V y v = (((a⁻¹*b).val : ℂ) • (V x v).1, (V x v).2)
  path : ∀ H : B p N m × unitInterval → E n × ℝ, Continuous H →
    (∀ x, ht (raw x) ≤ 2*n-2 → ∀ t, H (x,t) = (0,-1)) →
    Continuous (fun z => V z.1 (H z))

/-- A label has a representative south on the extra layer. -/
def Low (f : Rep p N m n (2*n-2)) : Prop :=
  ∀ x, ht (raw x) < 2*n → f.val x = (0,-1)

structure Labels (p N m n : ℕ) [NeZero p] [Fintype (C p)] (hd : m+1 < 4*n) where
  send : letI := addition p N m n (2*n-2) hd
         A₀ →+ Cl p N m n (2*n-2)
  low : ∀ v, ∃ f, cls f = send v ∧ Low f
  left : ∀ i, i ≤ m-2*n → ∀ a : ℤ,
    ∃ f, cls f = send (a • ((p^i : ℕ) • X)) ∧
      ∀ x, dim x.val.1.val < 2*n+i → f.val x = (0,-1)
  right : ∃ f, cls f = send Y ∧ ∀ x, dim x.val.2.val < 2*n → f.val x = (0,-1)
  extra : ∀ v : A₀, (p : ℤ) ∣ v.1 → (p : ℤ) ∣ v.2.1 →
    ∃ f, cls f = send v ∧ ∀ x, ht (raw x) ≤ 2*n → f.val x = (0,-1)

/-- The endpoint must be represented with the very same change of frame. -/
def Pole (C₀ : Chart p N m n) (z : Rep p N m n (2*n-2)) : Prop :=
  ∃ H : Pair p N × unitInterval → E n × ℝ,
    ContinuousOn H {u | Good u.1} ∧
    (∀ a b u v t, Good u → MovesBy a b u v →
      H (v,t) = (((a⁻¹*b).val : ℂ) • (H (u,t)).1, (H (u,t)).2)) ∧
    (∀ u, Good u → ∀ t, normSq (H (u,t)) = 1) ∧
    (∀ u, Good u → H (u,0) = (0,1)) ∧
    ∀ x, H (raw x,1) = C₀.V x (z.val x)

#print axioms point_move
#print axioms continuous_point

end GrossCrossings.Directional.LensBridge45
