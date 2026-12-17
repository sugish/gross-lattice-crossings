import GrossCrossings.Directional.CrossRough
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Data.Nat.Prime.Basic

/-!
# From an explicit cofactor inequality at arbitrarily small fixed widths to a prime liminf

The first moment, bad pairs, and the geometric conversion are paper inputs.
The hypothesis named remaining is open. No hypothesis on prime values of
polynomials or on independence of different rows occurs here.
-/

open Filter Finset
open GrossCrossings.Directional.CrossRough

namespace GrossCrossings.Directional.CrossWidth

variable {ι α : Type*}

/-- Leave room for both error terms. The condition on the good pairs
is slightly weaker than an asymptotic upper bound of 14.93². -/
theorem fixed_margin (S : Finset ι) (F : ι → Finset α) (w : α → ℝ)
    (q n : α → ℕ) {D : ℝ}
    (lower : 14.93045 ≤ D + ∑ i ∈ S, mass F w i)
    (discard : (S.card : ℝ) * (∑ i ∈ S, bad F w (coprimePair q n) i) ≤ 0.00005)
    (pairs : (S.card : ℝ) * (∑ i ∈ S, good F w (coprimePair q n) i) ≤ 222.905) :
    0.0004 < D := by
  have h := rough_test F w (coprimePair q n) S
    (B := 14.9305) (D := D) (η := 14.9305 ^ 2 - 222.905)
    (ε := 0.00005) (by norm_num) (by linarith only [lower]) (by linarith only [pairs]) discard
  linarith only [h]

/-- A lower bound on the total in the composite bins from two separate
sieve inputs, followed by the cost of removing the bad pairs. -/
theorem occupied_lower (S : Finset ι) (F : ι → Finset α) (w : α → ℝ)
    (q n : α → ℕ) {D : ℝ}
    (lower : 14.93045 ≤ D + ∑ i ∈ S, mass F w i) (upper : D ≤ 10.64)
    (discard : (S.card : ℝ) * (∑ i ∈ S, bad F w (coprimePair q n) i) ≤ 0.001) :
    4.29 < (∑ i ∈ S, mass F w i) ∧
    18.4 < (S.card : ℝ) * (∑ i ∈ S, good F w (coprimePair q n) i) := by
  have ht : 4.29 < ∑ i ∈ S, mass F w i := by linarith
  refine ⟨ht, ?_⟩
  have hs := bin_cauchy S (mass F w)
  simp only [bin_square F w (coprimePair q n), sum_add_distrib, mul_add] at hs
  linarith only [ht, hs, discard, sq_nonneg ((∑ i ∈ S, mass F w i) - 4.29)]

/-- At least 4ωN/K bins have mass exceeding 2/N. -/
theorem many_bins (S : Finset ι) (x : ι → ℝ) {ω K : ℝ}
    (hN : 0 < (S.card : ℝ)) (hω : 0 < ω) (hK : 0 < K)
    (ht : 4.29 < ∑ i ∈ S, x i)
    (he : (S.card : ℝ) * (∑ i ∈ S, (x i)^2) ≤ K / ω) :
    4 * ω * S.card / K ≤ ((S.filter fun i => 2 / (S.card : ℝ) < x i).card : ℝ) := by
  let A := S.filter fun i => 2 / (S.card : ℝ) < x i
  let B := S.filter fun i => ¬ 2 / (S.card : ℝ) < x i
  have hb : ∑ i ∈ B, x i ≤ 2 := by
    calc
      _ ≤ ∑ _i ∈ B, 2 / (S.card : ℝ) :=
        sum_le_sum fun i hi => le_of_not_gt (mem_filter.mp hi).2
      _ ≤ ∑ _i ∈ S, 2 / (S.card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = 2 := by rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hN.ne']
  have hh : 2 ≤ ∑ i ∈ A, x i := by
    have split : (∑ i ∈ A, x i) + (∑ i ∈ B, x i) = ∑ i ∈ S, x i :=
      sum_filter_add_sum_filter_not S _ x
    linarith only [split, ht, hb]
  have hs : 4 ≤ (A.card : ℝ) * ∑ i ∈ S, (x i)^2 := by
    refine le_trans ?_ (le_trans (bin_cauchy A x) ?_)
    · linarith only [hh, sq_nonneg ((∑ i ∈ A, x i) - 2)]
    · exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => sq_nonneg (x i))
        (Nat.cast_nonneg _)
  rw [div_le_iff₀ hK]
  have h₁ := mul_le_mul_of_nonneg_right hs (mul_pos hω hN).le
  have h₂ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hω).mp he) (Nat.cast_nonneg (α := ℝ) A.card)
  change 4 * ω * S.card ≤ (A.card : ℝ) * K
  linarith only [h₁,h₂]

def primesAbove : Filter ℕ := (atTop : Filter ℕ) ⊓ 𝓟 {p | Nat.Prime p}

/-- The cutoff may depend on the width: choose the width first and
only then take a large block. The functions of two arguments use
the width first, then the real scale P. -/
theorem prime_liminf (S : ℝ → Finset ι) (F : ℝ → ℝ → ι → Finset α)
    (w : ℝ → ℝ → α → ℝ) (q n : α → ℕ) (D : ℝ → ℝ → ℝ)
    (f : ℕ → ℝ) (D₀ K : ℝ) (hK : 0 < K)
    (hbounded : primesAbove.IsBoundedUnder (· ≥ ·) f)
    (hgeom : D₀ ≤ liminf f primesAbove)
    (inputs : ∀ ω : ℝ, 0 < ω → ω ≤ 0.1 → ∀ᶠ P : ℝ in atTop,
      14.93045 ≤ D ω P + (∑ i ∈ S P, mass (F ω P) (w ω P) i) ∧
      ((S P).card : ℝ) * (∑ i ∈ S P, bad (F ω P) (w ω P) (coprimePair q n) i) ≤ 0.00005 ∧
      (0 < D ω P → ∃ p : ℕ, p.Prime ∧ P < (p : ℝ) ∧ f p ≤ D₀ + K * ω))
    (remaining : ∀ ε : ℝ, 0 < ε → ∃ ω : ℝ, 0 < ω ∧ ω ≤ 0.1 ∧ ω < ε ∧
      ∃ᶠ P : ℝ in atTop, ((S P).card : ℝ) *
        (∑ i ∈ S P, good (F ω P) (w ω P) (coprimePair q n) i) ≤ 222.905) :
    liminf f primesAbove = D₀ := by
  refine le_antisymm (liminf_le_of_le hbounded ?_) hgeom
  intro b hb
  by_contra! h
  obtain ⟨ω,hω,hsmall,hcut,hfreq⟩ :=
    remaining ((b - D₀) / K) (div_pos (sub_pos.mpr h) hK)
  unfold primesAbove at hb
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_inf_principal.1 hb)
  obtain ⟨P,hpairs,⟨hl,hdiscard,hprime⟩,hP⟩ :=
    (hfreq.and_eventually ((inputs ω hω hsmall).and (eventually_ge_atTop (N : ℝ)))).exists
  have hm := fixed_margin (S P) (F ω P) (w ω P) q n hl hdiscard hpairs
  obtain ⟨p,hp,hlarge,hvalue⟩ := hprime (by linarith)
  have hNp : N ≤ p := by exact_mod_cast hP.trans hlarge.le
  linarith only [hvalue, hN p hNp hp, (lt_div_iff₀ hK).mp hcut]

end GrossCrossings.Directional.CrossWidth
