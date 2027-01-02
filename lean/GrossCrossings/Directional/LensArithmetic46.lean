import GrossCrossings.Directional.LensThreshold46
import GrossCrossings.Directional.LensBounds46
import GrossCrossings.Directional.LensSpecial46Range
import GrossCrossings.Directional.LensOldBound46

/-! Exact arithmetic thresholds. No comparison with a topological invariant
is used as a hypothesis or asserted as a conclusion. -/

namespace GrossCrossings.Directional.LensArithmetic46

open LensSpecial46 LensData46 LensOldBound46

/-- Uniform from exponent seven, without a size hypothesis on a log cutoff. -/
theorem eventually_iff {p A : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hA : 7 ≤ A) (d : ℕ) :
    (initial p A d ↔ LensOpt46.cut p A ≤ d) ∧ (full p A d ↔ LensOpt46.cut p A ≤ d) := by
  obtain ⟨L,hL,hB,_⟩ := LensBounds46.bounds hp3 hA
  rw [initial_iff_head hp.pos]
  exact LensThreshold46.thresholds hp hp3 hB hL d

/-- The two tests agree, including at the cutoff itself. Even twice the
detected exponent beats every admissible score on this family. -/
theorem family {p h H s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hh : 2 ≤ h)
    (hH : H = p^(h-1)) (h3 : 3 < H) (hs : (p-1)*s+1 = H) :
    (∀ d, (initial p (s+h) d ↔ (p+1)*H-2 ≤ d) ∧ (full p (s+h) d ↔ (p+1)*H-2 ≤ d)) ∧
    ∀ k u, admissible p (p^(s+h)) k u →
      score p k u < (↑(4*p^(s+h)) : ℤ) - ↑(2*(p+1)*H) := by
  exact ⟨fun _ => ⟨initial_iff hp hh hH hs, LensSpecial46.full_iff hp hh hH hs⟩,
    fun _ _ hadm => strict hp hp3 hh hH h3 hs rfl hadm⟩

end GrossCrossings.Directional.LensArithmetic46
