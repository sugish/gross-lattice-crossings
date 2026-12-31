import GrossCrossings.Directional.LensCost37
import GrossCrossings.Directional.LensResidual37
import GrossCrossings.Directional.LensCellDims36
import GrossCrossings.Directional.LensPrimary37
import GrossCrossings.Directional.LensRaise37
import GrossCrossings.Directional.LensSkeleton36
import GrossCrossings.Directional.LensPowers32
import GrossCrossings.Directional.LensDiffPlan31

/-! From finite cellular data to unbounded jumps. Construction of the
data on actual skeleta is an explicit hypothesis, not an axiom. -/

namespace GrossCrossings.Directional.LensCellular37

open LensProfile31 LensSkeleton36 LensCost37

/-- The missing geometric input. A is intended to be the group of
relative scalar classes. B is the monoid of section classes on the
truncated product. R models the even-degree integral cohomology ring.
Only the component of Ψ of arity 2*p^d-1 matters (extend by zero). -/
structure Terms (p b d w : ℕ) [NeZero p] where
  A : Type
  B : Type
  R : Type
  [ag : AddCommGroup A]
  [bm : AddCommMonoid B]
  [rr : CommRing R]
  X : A
  Y : A
  Z : A
  x : R
  y : R
  hx : (p : R) * x = 0
  hy : (p : R) * y = 0
  primary : A →+ R
  hX : primary X = x ^ (p ^ b)
  hY : primary Y = y ^ (p ^ b)
  hZ : primary Z = (x+y) ^ (p ^ b)
  G : AddSubgroup A
  ker : ∀ v, primary v = 0 → v ∈ G
  F : ℕ → AddSubgroup A
  base : X ∈ F 0
  steps : LensRaise37.Steps p (2*p^b) w F
  Ψ : List A → B
  sym : ∀ l l' : List A, l.Perm l' → Ψ l = Ψ l'
  add : ∀ u v xs, Ψ ((u+v) :: xs) = Ψ (u :: xs) + Ψ (v :: xs)
  cost : A → ℕ → ℕ → ℕ → Prop
  left : ∀ i, i ≤ w+1 → ∀ v ∈ F i, cost v (2*p^b+i) 0 (2*p^b+i)
  right : cost Y 0 (2*p^b) (2*p^b)
  extra : ∀ v ∈ G, cost v 0 0 (2*p^b+1)
  support : Fits cost Ψ (p^d) (2*p^b) w

attribute [instance] Terms.ag Terms.bm Terms.rr

/-- A pole homotopy only over a closed invariant region containing
the zero set of a residual vector is sufficient. -/
structure Model (p b d w q : ℕ) [NeZero p] extends Terms p b d w where
  comparison : Ψ (List.replicate (2*p^d - 1) Z) = 0 →
    Nonempty (LensResidual37.Patch p q ((2*p^d-1)*p^b) (p^b-b*(p-1)))

variable {p b d w q : ℕ} [NeZero p]

theorem Terms.zero (D : Terms p b d w) (hp : p.Prime) (hw : w ≤ d) :
    D.Ψ (List.replicate (2*p^d - 1) D.Z) = 0 := by
  have he := LensPrimary37.raised (b := b) hp D.primary D.G D.ker D.X D.Y D.Z D.x D.y
    D.hx D.hy D.hX D.hY D.hZ
  have h₀ := D.left 0 (Nat.zero_le _) _ D.base
  have hn : 0 < 2*p^b := Nat.mul_pos (by decide) (Nat.pow_pos hp.pos)
  have h := vanish D.Ψ D.sym D.add hp hw D.X D.Y (D.Z - D.X - D.Y) h₀ D.right
    (D.extra _ he) (fun s => D.left _ (min_le_right _ _) _ (D.steps.raised hn D.base s)) D.support
  rwa [show D.X + D.Y + (D.Z - D.X - D.Y) = D.Z by abel] at h

theorem Model.zero (D : Model p b d w q) (hp : p.Prime) (hw : w ≤ d) :
    D.Ψ (List.replicate (2*p^d - 1) D.Z) = 0 := D.toTerms.zero hp hw

theorem Model.section (D : Model p b d w q) (hp : p.Prime) (hw : w ≤ d)
    (hk : q + 2 ≤ (2*p^d-1)*p^b + (p^b-b*(p-1))) :
    LensSection36.HasSection p q ((2*p^d-1)*p^b + (p^b-b*(p-1))) := by
  obtain ⟨A⟩ := D.comparison (D.zero hp hw)
  exact A.section hk

/-- Only a cofinal sequence of finite models is requested. A frame on
the small sphere is already available on this sequence. -/
def Realization (p : ℕ) [NeZero p] : Prop :=
  ∀ j : ℕ, let b := stride p j
           let C := b*(p-1)
           let q := p^(2*C+b)
           LensRectFrame36.ScalarFrame p (size p j) (p^b) →
           Nonempty (Model p b (2*C) (2*C-2) q)

theorem before (hp : p.Prime) (ho : Odd p) (h : Realization p) (j : ℕ) :
    let b := stride p j
    let C := b*(p-1)
    let q := p^(2*C+b)
    T p (q-1) ≤ ((2*(2*q-C)-1 : ℕ) : ℕ∞) := by
  intro b C q
  obtain ⟨D⟩ := h j (block hp ho j)
  have hq : 2*C+b < q := Nat.lt_pow_self hp.one_lt
  have hb : 1 ≤ b := by unfold b stride; omega
  have hsplit : (2*p^(2*C)-1)*p^b + (p^b-C) = 2*q-C := by
    have hdim := LensCellDims36.dims hp hb
    have he : 2*(2*q-C) = (2*p^(2*C)-1)*(2*p^b) + 2*(p^b-C) := by
      simpa only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] using hdim.split
    rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc] at he
    omega
  have hs : LensSection36.HasSection p q ((2*p^(2*C)-1)*p^b + (p^b-C)) :=
    D.section hp (Nat.sub_le _ _) (hsplit.symm ▸ (show q+2 ≤ 2*q-C by omega))
  rw [hsplit] at hs
  have hd := LensSection36.from_section hs
  unfold T
  rw [Nat.sub_add_cancel (show 1 ≤ q by omega)]
  exact LensDiffPlan31.from_difference hp ho (by omega) hd

/-- Conditional conclusion for actual reduced topological complexity. -/
theorem unbounded (hp : p.Prime) (ho : Odd p) (h : Realization p) (N M : ℕ) :
    ∃ a : ℕ, 1 ≤ a ∧ N < p ^ a ∧ T p (p ^ a - 1) + M < T p (p ^ a) := by
  let j := N + M + 1
  let b := stride p j
  let C := b*(p-1)
  let a := 2*C+b
  have hb : j ≤ b := (Nat.le_mul_of_pos_left j (Nat.pow_pos hp.pos (n := 2))).trans
    (Nat.le_add_left _ _)
  have hc : b ≤ C := Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.one_lt)
  have hq : a < p^a := Nat.lt_pow_self hp.one_lt
  have hcut : N + M < j := Nat.lt_succ_self _
  have ha : a = 2*C+b := rfl
  refine ⟨a, by omega, by omega, ?_⟩
  have hz : T p (p^a-1) ≤ ((2*(2*p^a-C)-1 : ℕ) : ℕ∞) := before hp ho h j
  refine lt_of_le_of_lt (add_le_add hz le_rfl) ?_
  rw [← Nat.cast_add, LensPowers32.at_powers hp ho]
  exact_mod_cast (show 2*(2*p^a-C)-1 + M < 4*p^a+1 by omega)

#print axioms Model.zero
#print axioms Model.section
#print axioms unbounded

end GrossCrossings.Directional.LensCellular37
