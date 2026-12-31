import GrossCrossings.Directional.LensSylowShift39
import Mathlib.Data.Nat.Log

/-! # Tail events for the first nonzero binomial shift

For any order greater than one and any cutoff greater than one, a shift
at least as large as the cutoff is equivalent to simultaneous divisibility
conditions on the next index, one for each prime dividing the order.
-/

namespace GrossCrossings.Directional.LensSylow39

/-- The local modulus for the tail starting at k. -/
def threshold (N k p : ℕ) : ℕ :=
  p ^ (N.factorization p - 1 + Nat.clog p k)

/-- For k > 1 the ceiling logarithm is positive, so truncation at zero in
the exponent of localShift does not introduce a spurious solution. -/
theorem tail_iff {N k : ℕ} (hN : 1 < N) (hk : 1 < k) (m : ℕ) :
    k ≤ firstShift hN m ↔ ∀ p ∈ N.primeFactors, threshold N k p ∣ m + 1 := by
  unfold firstShift
  rw [Finset.le_inf'_iff]
  refine forall_congr' fun p => forall_congr' fun hmem => ?_
  obtain ⟨hp, hd, h0⟩ := Nat.mem_primeFactors.mp hmem
  have ha : 0 < N.factorization p := (hp.dvd_iff_one_le_factorization h0).mp hd
  let : Fact p.Prime := ⟨hp⟩
  have hlog : 0 < Nat.clog p k := by
    by_contra! hz
    have h := (Nat.clog_le_iff_le_pow hp.one_lt).mp hz
    rw [pow_zero] at h
    exact hk.not_ge h
  unfold localShift threshold
  rw [← Nat.clog_le_iff_le_pow hp.one_lt, padicValNat_dvd_iff_le (show m + 1 ≠ 0 by omega)]
  omega

#print axioms tail_iff

end GrossCrossings.Directional.LensSylow39
