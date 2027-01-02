import GrossCrossings.Directional.LensPrimary46Pole
import GrossCrossings.Directional.LensPrimary46Split
import GrossCrossings.Directional.LensPrimary46Pure
import GrossCrossings.Directional.LensPrimary46Phases
import GrossCrossings.Directional.LensRay46Generic

/-! # The primary comparison and unbounded jumps at every fixed odd prime

The product pole, both pure terms, and all intermediate representatives
are constructed from the same two lists. The mixed frames are needed on
just two ranks. A local, germ-preserving separation realizes the subset
expansion before the p-torsion argument is applied.
-/

namespace GrossCrossings.Directional.LensPrimary46

open LensSphere31 LensSkeleton36 LensCriterion45 LensProfile31

variable {p N n m c e : ℕ}

section
variable [NeZero p]

/-- One band frame is enough for the primary comparison. -/
theorem comparison [Fintype (C p)] (hp : p.Prime) (ho : Odd p) (hn : n = p^e)
    (hd : 2*n+3 < 4*n) (hk : 2*n < m) (hN : 1 < N) (hm : m ≤ 2*n+2*c-1)
    (hF : LensChart37.Frame (LensJoinBand41.bandAct p N n c) n) :
    Comparison p N m n := by
  have h : 0 < n := by omega
  obtain ⟨a⟩ := generic p N n true
  obtain ⟨b⟩ := generic p N n false
  obtain ⟨D⟩ := bandChart h hm hF
  obtain ⟨z,hl,hp₀,hz⟩ := D.pole a b h hk.le
  obtain ⟨f,g,hf,hg,hX,hY⟩ := pure p N n m c a b h hk hN hm hF hz
  exact ⟨h,hk,D.coordinates,z,hl,hp₀,f,g,hf,hg,
    split a b hp hn hd (phases p N n hp ho h) hz hX hY⟩

theorem comparisons (hp : p.Prime) (ho : Odd p) : Comparisons p := by
  intro j b c q
  let _ : Fintype (C p) := Fintype.ofFinite _
  have hp' : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨k,hk⟩ := ho
    omega
  have hb : 1 ≤ b := by unfold b stride; omega
  have hc : 2 ≤ c := le_trans (by omega : 2 ≤ p-1) (Nat.le_mul_of_pos_left _ hb)
  obtain ⟨_,hd,hN⟩ := LensStrideTransfer44.bounds hp' hb
  change 2*p^b+2*c-1 < 2*q at hN
  exact comparison hp ho (e := b) rfl hd (by omega) (by omega) (c := c)
    (by omega) (LensJoinBand41.frame (q*2) hp ho j)

theorem onFaces (hp : p.Prime) (ho : Odd p) : LensRestriction38.OnFaces p :=
  LensCriterion45.onFaces hp ho (comparisons hp ho)

end

/-- Unbounded jumps in actual reduced topological complexity, at a fixed
odd prime, arbitrarily far out. No geometric data are supplied as input. -/
theorem unbounded (hp : p.Prime) (ho : Odd p) (L M : ℕ) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    ∃ a : ℕ, 1 ≤ a ∧ L < p^a ∧ M < (T p (p^a)).toNat - (T p (p^a-1)).toNat := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  exact LensCriterion45.unbounded hp ho (comparisons hp ho) L M

#print axioms comparison
#print axioms comparisons
#print axioms onFaces
#print axioms unbounded

end GrossCrossings.Directional.LensPrimary46
