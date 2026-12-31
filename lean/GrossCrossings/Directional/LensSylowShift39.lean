import GrossCrossings.Directional.LensSylow39

/-!
# First nonzero coefficient at arbitrary cyclic order

The minimum of the prime-power thresholds is the first positive shift
detected at the full order. All statements allow a factor of two.
-/

namespace GrossCrossings.Directional.LensSylow39

variable {N p m b : ℕ}

/-- First shift at the full `p`-primary component of `N`, for `p ∣ N`. -/
noncomputable def localShift (N m p : ℕ) : ℕ :=
  p ^ (padicValNat p (m + 1) + 1 - N.factorization p)

/-- The minimum over the prime divisors, well-defined also at prime orders. -/
noncomputable def firstShift (hN : 1 < N) (m : ℕ) : ℕ :=
  N.primeFactors.inf' (Nat.nonempty_primeFactors.mpr hN) (localShift N m)

/-- A minimizing prime simultaneously detects the full coefficient and
certifies that the first shift divides `m + 1`. -/
theorem minimizing_prime (hN : 1 < N) (m : ℕ) :
    ∃ p ∈ N.primeFactors, firstShift hN m = localShift N m p ∧
      firstShift hN m ∣ m + 1 ∧ 0 < firstShift hN m ∧
      ¬p ^ N.factorization p ∣ (m + firstShift hN m).choose m := by
  obtain ⟨p, hmem, he⟩ := Finset.exists_mem_eq_inf'
    (Nat.nonempty_primeFactors.mpr hN) (localShift N m)
  obtain ⟨hp, hd, h0⟩ := Nat.mem_primeFactors.mp hmem
  have ha : 0 < N.factorization p := (hp.dvd_iff_one_le_factorization h0).mp hd
  refine ⟨p, hmem, he, ?_⟩
  unfold firstShift
  rw [he]
  exact ⟨first_dvd hp ha m, (least_prime_power hp ha m).1⟩

/-- Exact first positive shift for which the binomial is nonzero modulo `N`.
The minimum is taken among all positive shifts, before truncation at `m`. -/
theorem firstShift_spec (hN : 1 < N) (m : ℕ) :
    IsLeast {ℓ : ℕ | 0 < ℓ ∧ ¬N ∣ (m + ℓ).choose m} (firstShift hN m) := by
  constructor
  · obtain ⟨p, hmem, -, -, hpos, hnd⟩ := minimizing_prime hN m
    obtain ⟨hp, -, -⟩ := Nat.mem_primeFactors.mp hmem
    let : Fact p.Prime := ⟨hp⟩
    have hd : p ^ N.factorization p ∣ N := by
      rw [Nat.factorization_def N hp]
      exact pow_padicValNat_dvd
    exact ⟨hpos, fun h => hnd (hd.trans h)⟩
  · intro ℓ hℓ
    obtain ⟨hpos, hnd⟩ := hℓ
    rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hnd
    push Not at hnd
    obtain ⟨p, k, hp, hd, hfail⟩ := hnd
    have hk : k ≠ 0 := by
      intro hz
      rw [hz, pow_zero] at hfail
      exact hfail (one_dvd _)
    have hpN : p ∣ N := (dvd_pow_self p hk).trans hd
    have h0 : N ≠ 0 := by omega
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpN, h0⟩
    have ha : 0 < N.factorization p := (hp.dvd_iff_one_le_factorization h0).mp hpN
    let : Fact p.Prime := ⟨hp⟩
    have hle : k ≤ N.factorization p := by
      rw [Nat.factorization_def N hp]
      exact (padicValNat_dvd_iff_le h0).mp hd
    apply Finset.inf'_le_of_le (localShift N m) hmem
    exact (least_prime_power hp ha m).2
      ⟨hpos, fun h => hfail ((pow_dvd_pow p hle).trans h)⟩

/-- Every positive shift up to and including `m` fails exactly when
the unrestricted first shift is `m + 1`. -/
theorem firstShift_eq_iff (hN : 1 < N) (hm : 0 < m) :
    firstShift hN m = m + 1 ↔
      N.Prime ∧ ∃ u : ℕ, 0 < u ∧ m + 1 = N ^ u := by
  rw [← all_dvd_iff hN hm]
  constructor
  · intro he ℓ hpos hle
    by_contra hnd
    have h := (firstShift_spec hN m).2 (show ℓ ∈
      {i : ℕ | 0 < i ∧ ¬N ∣ (m + i).choose m} from ⟨hpos, hnd⟩)
    omega
  · intro hall
    obtain ⟨_, -, -, hd, hpos, -⟩ := minimizing_prime hN m
    have hu := Nat.le_of_dvd (Nat.succ_pos m) hd
    have hl : ¬firstShift hN m ≤ m :=
      fun h => (firstShift_spec hN m).1.2 (hall _ hpos h)
    omega

/-- A computable witness size in the comparison range. As in
`LensSylow39.CoefficientBound`, the cohomological test is an explicit input. -/
theorem firstShift_bound (hN : 1 < N) (hm : 0 < m) {D : ℕ∞}
    (hcoeff : CoefficientBound N m b D)
    (hgood : ¬(N.Prime ∧ ∃ u : ℕ, 0 < u ∧ m + 1 = N ^ u)) :
    firstShift hN m ≤ m ∧ ((b + 2 * firstShift hN m : ℕ) : ℕ∞) ≤ D := by
  obtain ⟨ℓ, hpos, hle, hnd⟩ := (witness_iff hN hm).mpr hgood
  have hmin : firstShift hN m ≤ ℓ := (firstShift_spec hN m).2 ⟨hpos, hnd⟩
  exact ⟨hmin.trans hle, hcoeff _ (hmin.trans hle) (firstShift_spec hN m).1.2⟩

#print axioms minimizing_prime
#print axioms firstShift_spec
#print axioms firstShift_eq_iff
#print axioms firstShift_bound

end GrossCrossings.Directional.LensSylow39
