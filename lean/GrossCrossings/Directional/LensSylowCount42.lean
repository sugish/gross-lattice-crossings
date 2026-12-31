import GrossCrossings.Directional.LensSylowPeriod42
import Mathlib.Data.Nat.Factorization.Basic

/-! # Exact count of first shifts above a threshold -/

namespace GrossCrossings.Directional.LensSylow39

/-- Count positive multiples of the common period in the interval from
one through M, indexed by their predecessors. -/
theorem tail_count {N k : ℕ} (hN : 1 < N) (hk : 1 < k) (M : ℕ) :
    ((Finset.range M).filter fun m => k ≤ firstShift hN m).card = M / period N k := by
  rw [← Nat.card_multiples M (period N k)]
  apply congrArg Finset.card
  exact Finset.filter_congr fun m _ => (tail_iff hN hk m).trans period_dvd.symm

#print axioms tail_count

end GrossCrossings.Directional.LensSylow39
