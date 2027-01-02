import GrossCrossings.Directional.LensDual46Direct
import Mathlib.Data.Nat.Choose.Factorization

/-! # Independent endpoint and direct-coordinate checks

The finite presentation at d = Q−1 has an automatic pivot. At (3,6,32)
the first failing direct pivot is 18, whereas the reflected coordinate at
18 is divisible by the required modulus. Kummer's formula avoids expansion
of the large binomial coefficients and the proof uses no threshold theorem.
-/

namespace GrossCrossings.Directional.LensLowCheck52

open Finset LensData46 LensDual46 LensDirect46

/-- This pivot belongs to the formal presentation only. The geometric
range requires d < Q−1. -/
theorem endpoint {p Q : ℕ} (hp : p.Prime) (hQ : 0 < Q) :
    detected hp (F (Q-1) Q (2*Q-2-(Q-1))) := by
  rw [detected, not_local_span_iff]
  refine ⟨⟨0, by omega⟩, ?_⟩
  have hN : 2*Q-2-(Q-1) = Q-1 := by omega
  rw [phi_apply hp.one_lt, hN]
  simpa [t, prev, F] using (Nat.prime_iff_prime_int.mp hp).not_dvd_one

private theorem prime : Nat.Prime 3 := by decide

private def carries (N k b : ℕ) :=
  ((Ico 1 b).filter (fun i => 3^i ≤ k % 3^i + (N-k) % 3^i)).card

private theorem carry_dvd {N k b e : ℕ} (hk : k ≤ N) (hb : b ≠ 0) (hN : N < 3^b) :
    (3 : ℤ)^e ∣ (N.choose k : ℤ) ↔ e ≤ carries N k b := by
  change ((↑(3:ℕ) : ℤ)^e ∣ (N.choose k : ℤ)) ↔ _
  unfold carries
  rw [← Nat.cast_pow, Int.natCast_dvd_natCast,
    prime.pow_dvd_iff_le_factorization (Nat.choose_pos hk).ne',
    Nat.factorization_choose prime hk (Nat.log_lt_of_lt_pow' hb hN)]

/-- All direct coordinates before 18 have precision at most three.
Every individual binomial in them is already divisible by 27. -/
theorem earlier (i : Fin (32+1)) (hi : i.val < 18) :
    (3 : ℤ)^(min (i.val/(3*(3-1))) ((32-i.val)/(3-1))+1) ∣
      phi 3 i (F 32 729 1424) := by
  have htab : ∀ j : Fin 18, 3 ≤ carries 1424 (728-j.val) 7 := by decide
  rw [phi_apply prime.one_lt]
  apply dvd_sum
  intro j _
  apply dvd_mul_of_dvd_right
  let r := prev i ((3-1)*j)
  have hr : r.val < 18 := by
    change i.val - (3-1)*j < 18
    omega
  exact (carry_dvd (by omega : 728-r.val ≤ 1424) (by decide : 7 ≠ 0) (by decide)).mpr
    ((show min (i.val/(3*(3-1))) ((32-i.val)/(3-1))+1 ≤ 3 by omega).trans (htab ⟨r.val,hr⟩))

private def directTerm (j : ℕ) : ℤ :=
  (-1 : ℤ)^j * ((6:ℕ).choose j : ℤ) * ((1424:ℕ).choose (710+2*j) : ℤ)

private theorem order {j e : ℕ} (hj : j ≤ 6) :
    (3 : ℤ)^e ∣ directTerm j ↔ e ≤ carries 6 j 2 + carries 1424 (710+2*j) 7 := by
  have hk : 710+2*j ≤ 1424 := by omega
  have hunit : IsUnit ((-1 : ℤ)^j) := isUnit_neg_one.pow _
  change ((↑(3:ℕ) : ℤ)^e ∣ directTerm j) ↔ _
  unfold carries
  rw [directTerm, mul_assoc, hunit.dvd_mul_left, ← Nat.cast_mul, ← Nat.cast_pow,
    Int.natCast_dvd_natCast, prime.pow_dvd_iff_le_factorization
      (mul_ne_zero (Nat.choose_pos hj).ne' (Nat.choose_pos hk).ne'),
    Nat.factorization_mul (Nat.choose_pos hj).ne' (Nat.choose_pos hk).ne',
    Finsupp.add_apply, Nat.factorization_choose prime hj
      (Nat.log_lt_of_lt_pow' (by decide : 2 ≠ 0) (by decide : 6 < 3^2)),
    Nat.factorization_choose prime hk
      (Nat.log_lt_of_lt_pow' (by decide : 7 ≠ 0) (by decide : 1424 < 3^7))]

private def pivot : Fin (32+1) := ⟨18,by decide⟩

private theorem expand : phi 3 pivot (F 32 729 1424) = ∑ j ∈ range 7, directTerm j := by
  rw [phi_apply prime.one_lt, show t 3 pivot.val = 6 by decide]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < 7 := mem_range.mp hj
  have he : 729-1-(prev pivot ((3-1)*j)).val = 710+2*j := by
    change 729-1-(18-(3-1)*j) = _
    omega
  unfold F directTerm
  rw [he]

/-- Only the last term has order three. -/
theorem direct_pivot : ¬ (3 : ℤ)^4 ∣ phi 3 ⟨18,by decide⟩ (F 32 729 1424) := by
  have table : ∀ j : Fin 6, 4 ≤ carries 6 j.val 2 + carries 1424 (710+2*j.val) 7 := by
    decide
  have ht : (3 : ℤ)^4 ∣ ∑ j ∈ range 6, directTerm j := by
    apply dvd_sum
    intro j hj
    exact (order (mem_range.mp hj).le).mpr (table ⟨j,mem_range.mp hj⟩)
  change ¬ (3 : ℤ)^4 ∣ phi 3 pivot _
  rw [expand, sum_range_succ, dvd_add_right ht, order le_rfl]
  decide

theorem reflected_pivot : (3 : ℤ)^4 ∣ phi 3 ⟨18,by decide⟩ (revVec 32 729) := by
  rw [show 729 = 3^6 by decide, phi_revVec_dvd prime.one_lt]
  exact LensSpecial46.C_dvd prime (by decide : 18+1 < 3^3) (by decide) (by decide)

theorem direct_hit (hp : Nat.Prime 3) : detected hp (F 32 729 1424) := by
  rw [detected, not_local_span_iff]
  refine ⟨pivot, ?_⟩
  rw [show min (pivot.val/(3*(3-1))) ((32-pivot.val)/(3-1))+1 = 4 by decide,
    show ((3:ℕ) : ℤ) = 3 by decide]
  exact direct_pivot

#print axioms endpoint
#print axioms earlier
#print axioms direct_pivot
#print axioms reflected_pivot
#print axioms direct_hit

end GrossCrossings.Directional.LensLowCheck52
