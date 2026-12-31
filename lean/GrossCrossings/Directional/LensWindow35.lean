import GrossCrossings.Directional.LensMixed34
import GrossCrossings.Directional.LensLate35
import GrossCrossings.Directional.LensShift35
import GrossCrossings.Directional.LensRemainder35
import GrossCrossings.Directional.LensNoCarry35

/-!
# Different blocks at the same dimension

One prime supplies a carry-free central coefficient. Other primes use
one early digit for the remainder and many late digits for the carries.
The existence of a digit word and the geometric patches are separate inputs.
-/

namespace GrossCrossings.Directional.LensWindow35

open LensMixed34 LensProfile31
open scoped ENNReal

variable {N C q p e : ℕ} [NeZero N]

/-- The early position is b, so the block length is p^(b+1). -/
structure Window (p e C q : ℕ) where
  b : ℕ
  H : ℕ
  S : Finset ℕ
  room : e + C ≤ b + 1
  early : (p+1)/2 ≤ (q / p^b) % p
  small : C ≤ p^b
  before : b+1 ≤ H
  large : e*((2*C-2)+1) < p^H
  count : e*((2*C-2)+1) ≤ S.card
  late : ∀ i ∈ S, 2*H ≤ i ∧ (p+1)/2 ≤ (q / p^i)%p

/-- The available orientations, transfer and section comparisons, independent
of the digit witnesses. Block exponents are chosen with some slack. -/
structure Geometry (N C q : ℕ) [NeZero N] where
  D : Descent N C q
  blocks : ∀ p ∈ N.primeFactors, ∀ b Q : ℕ, N.factorization p - 1 + C ≤ b →
    0 < Q → q ≤ p^b * Q → p^b * (2*Q-1) ≤ 2*q-C →
    Nonempty (Patch p (N.factorization p) C Q (D.Kill p))

theorem at_window (G : Geometry N C q) (hm : p ∈ N.primeFactors) (ho : Odd p)
    (W : Window p (N.factorization p) C q) : G.D.Kill p := by
  obtain ⟨hp, hpd, hne⟩ := Nat.mem_primeFactors.mp hm
  have he : 1 ≤ N.factorization p := hp.factorization_pos_of_dvd hne hpd
  obtain ⟨_, hq, hk⟩ := LensRemainder35.remainder hp ho W.small W.early
  obtain ⟨P⟩ := G.blocks p hm (W.b+1) (q/p^(W.b+1)+1)
    (by have := W.room; omega) (Nat.succ_pos _) hq.le hk
  obtain ⟨S, hcard, hdigit⟩ := LensShift35.shift hp W.before W.large W.late
  let := P.rr
  let := P.ra
  apply P.restrict
  exact LensLate35.euler_power (w := 2*C-2) (S := S) P.φ hp ho he
    (hcard.symm ▸ W.count) hdigit P.descending P.multiply P.cutoff P.linear P.error P.first P.second

theorem divisible (G : Geometry N C q) (hc : 2 ≤ C) (hqc : C < q)
    (hm : p ∈ N.primeFactors) (hd : p^(N.factorization p * (3*C)) ∣ q) :
    G.D.Kill p := by
  obtain ⟨hp, hpd, hne⟩ := Nat.mem_primeFactors.mp hm
  have he : 1 ≤ N.factorization p := hp.factorization_pos_of_dvd hne hpd
  rw [pow_mul] at hd
  obtain ⟨Q,hQ,heq,hdiv⟩ := LensDivisor34.blocks hp he
    (dvd_refl (p^N.factorization p)) hc hd (by omega)
  have hs := LensDivisor34.split_block
    (LensDivisor34.block_size (e := N.factorization p) (C := C) hp) hQ heq
  obtain ⟨P⟩ := G.blocks p hm _ Q le_rfl hQ heq.le (by rw [hs]; exact Nat.le_add_right _ _)
  exact P.by_multiple hp he hc hdiv hQ

/-- A finite certificate giving an actual TC inequality, conditional on
geometric comparison data and with no counting estimate in its hypotheses. -/
theorem gap (hn : 1 < N) (ho : Odd N) (hc : 2 ≤ C) (hqc : C < q)
    (G : Geometry N C q) (hm : p ∈ N.primeFactors)
    (hsmall : ∀ i : ℕ, (q / p^i) % p ≤ (p-1)/2)
    (hd : p^(N.factorization p * (3*C)) ∣ q)
    (hw : ∀ l ∈ N.primeFactors, l ≠ p → Nonempty (Window l (N.factorization l) C q)) :
    T N (q - 1) + ((2*C+2 : ℕ) : ℕ∞) ≤ T N q := by
  have odd : ∀ l ∈ N.primeFactors, Odd l := by
    intro l hl
    obtain ⟨r, hr⟩ := (Nat.mem_primeFactors.mp hl).2.1
    rw [hr] at ho
    exact (Nat.odd_mul.mp ho).1
  have hbin := LensNoCarry35.not_dvd_choose (Nat.mem_primeFactors.mp hm).1 (odd p hm) hsmall
  apply LensArbitrary34.gap hn ho (fun h => hbin ((Nat.mem_primeFactors.mp hm).2.1.trans h)) hqc
  apply G.D.descend hn
  intro l hl
  by_cases heq : l = p
  · subst l
    exact divisible G hc hqc hl hd
  obtain ⟨W⟩ := hw l hl heq
  exact at_window G hl (odd l hl) W

end GrossCrossings.Directional.LensWindow35
