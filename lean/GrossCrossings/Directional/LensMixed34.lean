import GrossCrossings.Directional.LensMulti34
import GrossCrossings.Directional.LensDivisor34
import GrossCrossings.Directional.LensCovers34
import GrossCrossings.Directional.LensArbitrary34

/-!
# Assembling different cyclic prime powers

The input is local filtered cohomology, the projection formula for the
product covers and the passage from a zero stable obstruction to a section.
No vanishing of that obstruction or TC bound is included in the input.
-/

namespace GrossCrossings.Directional.LensMixed34

open LensProfile31
open LensData31 (Difference)

/-- A single block on a cover. The last field includes multiplication
by the remaining twisted Euler factor and transfer back to the base. -/
structure Patch (p e C Q : ℕ) (kill : Prop) where
  R : Type
  A : Type
  [rr : CommRing R]
  [ra : CommRing A]
  φ : R →+* A
  F : ℕ → Ideal R
  X : R
  Y : R
  E : R
  descending : Antitone F
  multiply : ∀ i j : ℕ, ∀ x y : R, x ∈ F i → y ∈ F j → x * y ∈ F (i + j)
  cutoff : F ((2*C-2)+1) = ⊥
  linear : ∀ s : ℕ, (p : R)^s * X ∈ F (s / e)
  error : E^e ∈ F 1
  first : φ X ^ Q = 0
  second : φ Y ^ Q = 0
  restrict : φ (X+Y+E) ^ (2*Q-1) = 0 → kill

/-- The descent datum on the base does not assert that transfer of one
equals the degree. Only their ranks have to agree. -/
structure Descent (N C q : ℕ) [NeZero N] where
  R : Type
  M : Type
  [rr : Ring R]
  [ma : AddCommGroup M]
  [mr : Module R M]
  rank : R →+* ℤ
  T : ℕ → R
  x : M
  hdeg : ∀ p ∈ N.primeFactors, rank (T p) = (((N / p ^ N.factorization p)^2 : ℕ) : ℤ)
  hnil : ∀ y : R, rank y = 0 → IsNilpotent y
  section_of_zero : x = 0 → Difference N q (2*q-C)

variable {N C q : ℕ} [NeZero N]

def Descent.Kill (D : Descent N C q) (p : ℕ) : Prop :=
  let := D.rr
  let := D.ma
  let := D.mr
  D.T p • D.x = 0

theorem Descent.descend (D : Descent N C q) (hn : 1 < N)
    (h : ∀ p ∈ N.primeFactors, D.Kill p) : Difference N q (2*q-C) := by
  let := D.rr
  let := D.ma
  let := D.mr
  exact D.section_of_zero (LensCovers34.eq_zero_of_transfers hn D.rank D.T D.x D.hdeg D.hnil h)

/-- Local data where the block size divides the source dimension parameter. -/
structure Model (N C q : ℕ) [NeZero N] where
  D : Descent N C q
  patches : ∀ p ∈ N.primeFactors, ∀ Q : ℕ, 0 < Q →
    q = p^(N.factorization p-1+C)*Q →
    2*q-C = p^(N.factorization p-1+C)*(2*Q-1)+(p^(N.factorization p-1+C)-C) →
    Nonempty (Patch p (N.factorization p) C Q (D.Kill p))

theorem Patch.by_multiple {p e Q : ℕ} {kill : Prop} (P : Patch p e C Q kill)
    (hp : p.Prime) (he : 1 ≤ e) (hc : 2 ≤ C)
    (hdiv : p^(e*(2*C)) ∣ Q) (hQ : 0 < Q) : kill := by
  let := P.rr
  let := P.ra
  apply P.restrict
  exact LensMulti34.euler_power (w := 2*C-2) P.φ hp he
    (by rw [show 2*C-2+2=2*C by omega]) hdiv hQ P.descending P.multiply
    P.cutoff P.linear P.error P.first P.second

theorem difference (hn : 1 < N) (hc : 2 ≤ C) (hq : N^(3*C) ∣ q) (hqc : C < q)
    (Z : Model N C q) : Difference N q (2*q-C) := by
  apply Z.D.descend hn
  intro p hm
  obtain ⟨hp, hpd, hne⟩ := Nat.mem_primeFactors.mp hm
  have he : 1 ≤ N.factorization p := hp.factorization_pos_of_dvd hne hpd
  obtain ⟨Q,hQ,heq,hdiv⟩ := LensDivisor34.blocks hp he (Nat.ordProj_dvd N p) hc hq (by omega)
  have hs := LensDivisor34.split_block
    (LensDivisor34.block_size (e := N.factorization p) (C := C) hp) hQ heq
  obtain ⟨P⟩ := Z.patches p hm Q hQ heq hs
  exact P.by_multiple hp he hc hdiv hQ

def Models (N : ℕ) [NeZero N] : Prop :=
  ∀ C : ℕ, 2 ≤ C → ∀ q : ℕ, N^(3*C) ∣ q → C < q → Nonempty (Model N C q)

theorem unbounded (hn : 1 < N) (ho : Odd N) (models : Models N) (L M : ℕ) :
    ∃ q : ℕ, L < q ∧ T N (q-1)+M < T N q := by
  apply LensArbitrary34.unbounded hn ho _ L M
  intro C hc
  refine ⟨N^(3*C), pow_pos (by omega) _, ?_⟩
  intro q hq hqc
  obtain ⟨Z⟩ := models C hc q hq hqc
  exact difference hn hc hq hqc Z

end GrossCrossings.Directional.LensMixed34
