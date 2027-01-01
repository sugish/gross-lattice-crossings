import GrossCrossings.Directional.LensFamily45
import GrossCrossings.Directional.LensLabels45
import GrossCrossings.Directional.LensJoinAudit41
import GrossCrossings.Directional.LensUntwist45
import GrossCrossings.Directional.LensBand45

/-! # One primary comparison suffices for all residual faces

The geometric datum on the primary skeleton is existential. In particular,
the pole and the pure representatives can be chosen together. There is no
hypothesis about multiplication, homotopy extension or the output slots.
-/

namespace GrossCrossings.Directional.LensCriterion45

open LensSphere31 LensBridge45 LensBased44 LensAddition44 LensJoinRealize41
open LensLiftSteps44 LensRestrictClass44 LensPowerSteps43 LensSkeleton36

variable {p N n m c : ℕ} [NeZero p]

section
variable [Fintype (C p)]

/-- This part alone does not identify the class of the pole. -/
theorem pole (hn : 0 < n) (hm : m ≤ 2*n+2*c-1)
    (hF : LensChart37.Frame (LensJoinBand41.bandAct p N n c) n) :
    ∃ C₀ : Chart p N m n, ∃ z, Low z ∧ Pole C₀ z := by
  obtain ⟨U,hU,hu,he,hI⟩ := LensBand45.band_frame hn hm hF
  exact ⟨LensChart45.chart U hU hu he, LensUntwist45.untwist U hU hu he hI hn⟩

def Comparison (p N m n : ℕ) [NeZero p] [Fintype (C p)] : Prop :=
  ∃ hn : 0 < n, ∃ hk : 2*n < m,
  ∃ C₀ : Chart p N m n, ∃ z : Rep p N m n (2*n-2), Low z ∧ Pole C₀ z ∧
  ∃ f g : LensFactorLift42.X p N m → E n × ℝ,
  ∃ hf : Good (2*n) f, ∃ hg : Good (2*n) g,
    letI := addition p N (2*n) n (2*n-2) (by omega)
    cls (restrict hk.le z) =
      cls (restrict hk.le (pull true f (weaken (show 2*n-2 < 2*n by omega) hf))) +
      cls (restrict hk.le (pull false g (weaken (show 2*n-2 < 2*n by omega) hg)))

theorem family {w : ℕ} (hN : 2*n+w+1 < N) (hd : 2*n+w+1+1 < 4*n)
    (h : Comparison p N (2*n+w+1) n) : Nonempty (Family p N n w) := by
  obtain ⟨hn,hk,C₀,z,hz,hp,f,g,hf,hg,he⟩ := h
  obtain ⟨L,hZ⟩ := LensLabels45.labels hn hk hN hd hf hg z hz he
  exact ⟨LensFamily45.family C₀ L z hz hZ hp⟩

end

def Comparisons (p : ℕ) [NeZero p] : Prop :=
  ∀ j : ℕ, let b := stride p j
           let c := b*(p-1)
           let q := p^(2*c+b)
           letI : Fintype (C p) := Fintype.ofFinite _
           Comparison p (q*2) (2*p^b+(2*c-2)+1) (p^b)

theorem families (hp : p.Prime) (ho : Odd p) (h : Comparisons p) : Families p := by
  apply (LensJoinAudit41.families_iff hp ho).mpr
  intro j b c q
  let _ : Fintype (C p) := Fintype.ofFinite _
  have hp' : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨k,hk⟩ := ho
    omega
  have hb : 1 ≤ b := by unfold b stride; omega
  have hc : 2 ≤ c := le_trans (by omega : 2 ≤ p-1) (Nat.le_mul_of_pos_left _ hb)
  obtain ⟨hd,_,hN⟩ := LensStrideTransfer44.bounds hp' hb
  change 2*p^b+2*c-1+1 < 4*p^b at hd
  change 2*p^b+2*c-1 < 2*q at hN
  exact family (by omega) (by omega) (h j)

theorem onFaces (hp : p.Prime) (ho : Odd p) (h : Comparisons p) :
    LensRestriction38.OnFaces p :=
  LensJoinRealize41.onFaces hp ho (families hp ho h)

theorem unbounded (hp : p.Prime) (ho : Odd p) (h : Comparisons p) (L M : ℕ) :
    ∃ a : ℕ, 1 ≤ a ∧ L < p^a ∧
      M < (LensProfile31.T p (p^a)).toNat - (LensProfile31.T p (p^a-1)).toNat :=
  LensJoinAudit41.unbounded_nat hp ho (families hp ho h) L M

#print axioms pole
#print axioms family
#print axioms onFaces
#print axioms unbounded

end GrossCrossings.Directional.LensCriterion45
