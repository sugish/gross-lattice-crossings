import GrossCrossings.Directional.LensDual46Shift
import GrossCrossings.Directional.LensDual46Reverse
import GrossCrossings.Directional.LensVandermonde49
import GrossCrossings.Directional.LensDirect46LevelSpan

/-! # A direct arithmetic comparison without auxiliary exponents

The full mixed test is invariant under the Pascal transform. This
is an equivalence of detection, not equality of individual coordinates.
Only the algebra of the presentation enters here.
-/

namespace GrossCrossings.Directional.LensDirect46

open LensDual46 LensTail46 LensData46 LensOpt46 Submodule Polynomial

variable {p A d Q : ℕ}

theorem levels_T (hp : p.Prime) (f : Vec d) : levels p (T f) ↔ levels p f := by
  apply levels_translate_iff hp 1
  intro P hP
  rw [map_one]
  exact pairing_T f P hP

theorem detected_T (hp : p.Prime) (f : Vec d) : detected hp (T f) ↔ detected hp f := by
  rw [detected,detected,local_iff_integral hp,local_iff_integral hp,
    span_iff_levels hp.one_lt,span_iff_levels hp.one_lt,levels_T hp]

/-- Direct index and negative binomial vectors have the same vanishing
test, for arbitrary Q, before assuming a prime-power source. -/
theorem direct_iff_revVec (hp : p.Prime) (hd : d < Q) :
    detected hp (F d Q (2*Q-2-d)) ↔ detected hp (revVec d Q) := by
  rw [← detected_T hp (F d Q (2*Q-2-d)),T_F hd]

theorem direct_iff_full (hp : p.Prime) (hd : d < p^A) :
    detected hp (F d (p^A) (2*p^A-2-d)) ↔ full p A d :=
  (direct_iff_revVec hp hd).trans (detected_revVec_iff hp A d)

theorem direct_iff_cut (hp : p.Prime) (hp3 : 3 ≤ p) (hA : 7 ≤ A) (hd : d < p^A) :
    detected hp (F d (p^A) (2*p^A-2-d)) ↔ cut p A ≤ d :=
  (direct_iff_revVec hp hd).trans (detected_revVec_cut hp hp3 hA d)

/-- The largest direct exponent in the range of the finite presentation. -/
theorem direct_last (hp : p.Prime) (hp3 : 3 ≤ p) (hA : 7 ≤ A) :
    IsGreatest {N : ℕ | ∃ d : ℕ, d < p^A - 1 ∧ N+d+2 = 2*p^A ∧
      detected hp (F d (p^A) N)} (2*p^A-2-cut p A) := by
  obtain ⟨⟨d,hd,hn,hdet⟩,hmax⟩ := revVec_last hp hp3 hA
  constructor
  · refine ⟨d,hd,hn,?_⟩
    rw [show 2*p^A-2-cut p A = 2*p^A-2-d by omega]
    exact (direct_iff_revVec hp (show d < p^A by omega)).mpr hdet
  · rintro N ⟨d,hd,hn,hdet⟩
    rw [show N = 2*p^A-2-d by omega] at hdet
    exact hmax ⟨d,hd,hn,(direct_iff_revVec hp (show d < p^A by omega)).mp hdet⟩

#print axioms detected_T
#print axioms direct_iff_revVec
#print axioms direct_iff_full
#print axioms direct_iff_cut
#print axioms direct_last

end GrossCrossings.Directional.LensDirect46
