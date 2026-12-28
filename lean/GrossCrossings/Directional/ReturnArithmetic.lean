import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer arithmetic for the cubic return window

The rank-one congruence, its dual phase, and the parity correction in
`paper/gross-minima/return-haar-v19.md`. The Fourier estimates and the
identification with Gross shapes are external to these statements.
-/

namespace GrossCrossings.Directional.ReturnArithmetic

def minor (a b u : ℤ) : ℤ := a * b - u ^ 2

def form (a b u x y : ℤ) : ℤ := b * x ^ 2 - 2 * u * x * y + a * y ^ 2

def pairing (a b u i j x y : ℤ) : ℤ :=
  (b * i - u * j) * x + (a * j - u * i) * y

def det3 (a b u x y l : ℤ) : ℤ :=
  a * b * l + 2 * u * x * y - a * y ^ 2 - b * x ^ 2 - l * u ^ 2

variable {a b u i j x y n d k : ℤ}

theorem gram (a b u i j x y : ℤ) :
    form a b u i j * form a b u x y =
      pairing a b u i j x y ^ 2 + minor a b u * (i * y - j * x) ^ 2 := by
  unfold form pairing minor
  ring

theorem expansion (a b u x y l : ℤ) :
    det3 a b u x y l = minor a b u * l - form a b u x y := by
  unfold det3 minor form
  ring

/-- The even last diagonal is automatic when the first mixed entry is odd. -/
theorem even_last {l : ℤ} (ha : 2 ∣ a) (hb : 2 ∣ b) (hu : u % 2 = 1)
    (hdet : det3 a b u x y l = 2 * n) : 2 ∣ l := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  obtain ⟨u', rfl⟩ : ∃ t : ℤ, u = 2 * t + 1 := ⟨u / 2, by omega⟩
  refine ⟨2 * a' * b' * l + (2 * u' + 1) * x * y - a' * y ^ 2 -
    b' * x ^ 2 - 2 * l * u' ^ 2 - 2 * l * u' - n, ?_⟩
  unfold det3 at hdet
  linarith only [hdet]

/-- Any unit value of the binary adjugate form gives a linear coordinate
whose square tests completion of the ternary matrix. -/
theorem completion_iff (ha : 2 ∣ a) (hb : 2 ∣ b) (hu : u % 2 = 1)
    (hunit : IsCoprime (minor a b u) (form a b u i j)) :
    (∃ l : ℤ, 2 ∣ l ∧ det3 a b u x y l = 2 * n) ↔
      minor a b u ∣ 2 * n * form a b u i j + pairing a b u i j x y ^ 2 := by
  have h := gram a b u i j x y
  constructor
  · rintro ⟨l, _, hl⟩
    rw [expansion] at hl
    refine ⟨l * form a b u i j - (i * y - j * x) ^ 2, ?_⟩
    linarith only [h, congrArg (fun z => z * form a b u i j) hl]
  · rintro ⟨q, hq⟩
    have hd : minor a b u ∣ 2 * n + form a b u x y := by
      apply hunit.dvd_of_dvd_mul_right
      refine ⟨q + (i * y - j * x) ^ 2, ?_⟩
      linarith only [h, hq]
    obtain ⟨l, hl⟩ := hd
    have he : det3 a b u x y l = 2 * n := by rw [expansion]; omega
    exact ⟨l, even_last ha hb hu he, he⟩

/-- The dual residue map in the parity-restricted Poisson formula.
Here the original frequency is k * r modulo k * d. -/
theorem dual_phase {r : ℤ} (hD : minor a b u = k * d)
    (hunit : IsCoprime (k * d) (form a b u i j))
    (hs : pairing a b u i j x y ≡ 2 * k * r * form a b u i j [ZMOD k * d]) :
    form a b u x y ≡ 4 * k ^ 2 * (form a b u i j * r ^ 2) [ZMOD k * d] := by
  rw [Int.modEq_iff_dvd]
  apply hunit.dvd_of_dvd_mul_right
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp (hs.pow 2)
  have h := gram a b u i j x y
  rw [hD] at h
  refine ⟨z - (i * y - j * x) ^ 2, ?_⟩
  linarith only [hz, h]

/-- Equal grouped phases give equal small norms even for non-squarefree
determinants. There is no coprimality hypothesis on k and d. -/
theorem common_norm {m m' t t' : ℤ}
    (hm : 0 ≤ m) (hu : m < k * d) (hm' : 0 ≤ m') (hu' : m' < k * d)
    (h : m ≡ 4 * k ^ 2 * t [ZMOD k * d])
    (h' : m' ≡ 4 * k ^ 2 * t' [ZMOD k * d])
    (he : t ≡ t' [ZMOD d]) : m = m' := by
  have hs : 4 * k ^ 2 * t ≡ 4 * k ^ 2 * t' [ZMOD k * d] := by
    obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp he
    rw [Int.modEq_iff_dvd]
    refine ⟨4 * k * w, ?_⟩
    linarith only [congrArg (fun z => 4 * k ^ 2 * z) hw]
  have hres := h.trans (hs.trans h'.symm)
  unfold Int.ModEq at hres
  rwa [Int.emod_eq_of_lt hm hu, Int.emod_eq_of_lt hm' hu'] at hres

/-- Twice the parity weight when the first mixed entry is chosen. -/
def parityWeight (x y z : Bool) : ℤ :=
  if x then (if y then (if z then 2 else 3) else (if z then 3 else 6)) else 0

private theorem parity_entry : ∀ x y z : Bool, (x || y || z) = true →
    parityWeight x y z + parityWeight y z x + parityWeight z x y = 6 := by
  decide

open Finset in
/-- For any finite matrix family whose three weighted sums agree by
permutation symmetry, the odd-first count with doubled weights is twice
the full count. -/
theorem parity_total {ι : Type*} (S : Finset ι) (x y z : ι → Bool)
    (hodd : ∀ i ∈ S, (x i || y i || z i) = true)
    (hy : ∑ i ∈ S, parityWeight (y i) (z i) (x i) =
      ∑ i ∈ S, parityWeight (x i) (y i) (z i))
    (hz : ∑ i ∈ S, parityWeight (z i) (x i) (y i) =
      ∑ i ∈ S, parityWeight (x i) (y i) (z i)) :
    ∑ i ∈ S, parityWeight (x i) (y i) (z i) = 2 * (S.card : ℤ) := by
  have h : ∑ i ∈ S, (parityWeight (x i) (y i) (z i) + parityWeight (y i) (z i) (x i) +
      parityWeight (z i) (x i) (y i)) = ∑ _i ∈ S, (6 : ℤ) :=
    sum_congr rfl (fun i hi => parity_entry _ _ _ (hodd i hi))
  rw [sum_add_distrib, sum_add_distrib, hy, hz, sum_const, nsmul_eq_mul] at h
  linarith only [h]

end GrossCrossings.Directional.ReturnArithmetic
