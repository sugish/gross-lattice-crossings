import GrossCrossings.Directional.SignFiberCRT
import GrossCrossings.Directional.SignFiberFormula
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# From finite local counts to the signed-fiber product

The local sample spaces need not be identical. Counting every tuple once
gives the exact product law of the set of invisible coordinates. Only the
atom on which all signs are invisible requires a correction when counting
sign rows modulo simultaneous reversal.
-/

namespace GrossCrossings.Directional.SignFiberIndependence

open Finset SignFiberTilt
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]

/-- Indices at which the local event occurs. -/
def pattern (E : ∀ i, Finset (Ω i)) (x : ∀ i, Ω i) : Finset ι :=
  univ.filter fun i => x i ∈ E i

/-- Local probability computed by counting points, without independence assumptions. -/
def alpha (E : ∀ i, Finset (Ω i)) (i : ι) : ℝ :=
  ((E i).card : ℝ) / Fintype.card (Ω i)

/-- The uniform average on the Cartesian product, with all tuples counted once. -/
def uniform (f : (∀ i, Ω i) → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card (∀ i, Ω i)

/-- The product generating the moments of the pattern size. -/
def normalizer (a : ι → ℝ) (w : ℝ) : ℝ :=
  ∏ i, (1 + (w - 1) * a i)

/-- Counting the atom as the product of the indicated sets and their complements. -/
theorem pattern_count (E : ∀ i, Finset (Ω i)) (J : Finset ι) :
    (univ.filter fun x => pattern E x = J).card =
      ∏ i, (if i ∈ J then E i else (E i)ᶜ).card := by
  let s (i : ι) := if i ∈ J then E i else (E i)ᶜ
  have h : (univ.filter fun x => pattern E x = J) = Fintype.piFinset s := by
    ext x
    rw [mem_filter, Fintype.mem_piFinset, and_iff_right (mem_univ _)]
    constructor
    · intro hx i
      have he : x i ∈ E i ↔ i ∈ J := by simp [← hx, pattern]
      by_cases hi : i ∈ J
      · simpa only [s, if_pos hi] using he.mpr hi
      · simpa only [s, if_neg hi, mem_compl] using mt he.mp hi
    · intro hx
      ext i
      by_cases hi : i ∈ J <;> simpa [pattern, s, hi] using hx i
  rw [h]
  exact Fintype.card_piFinset s

variable [∀ i, Nonempty (Ω i)]

/-- Each pattern probability is exactly the product of its local probabilities. -/
theorem pattern_probability (E : ∀ i, Finset (Ω i)) (J : Finset ι) :
    ((univ.filter fun x => pattern E x = J).card : ℝ) /
      Fintype.card (∀ i, Ω i) = mass univ (alpha E) J := by
  rw [pattern_count, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ J
  · simp only [hi, if_true, alpha]
  · have hc : (Fintype.card (Ω i) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_pos.ne'
    rw [if_neg hi, if_neg hi, card_compl, Nat.cast_sub (card_le_univ _),
      sub_div, div_self hc]
    rfl

/-- Push the uniform average forward to the finite space of all patterns. -/
theorem pattern_mean (E : ∀ i, Finset (Ω i)) (g : Finset ι → ℝ) :
    uniform (fun x => g (pattern E x)) =
      ∑ J ∈ univ.powerset, mass univ (alpha E) J * g J := by
  have h : ∀ x ∈ univ, pattern E x ∈ univ.powerset :=
    fun x _ => mem_powerset.mpr (subset_univ _)
  rw [uniform, ← sum_fiberwise_of_maps_to' h g, sum_div]
  refine sum_congr rfl fun J _ => ?_
  rw [sum_const, nsmul_eq_mul, ← pattern_probability E J]
  ring

/-- Uniform expectation of the unrestricted weight, for any real base. -/
theorem mean_pow (E : ∀ i, Finset (Ω i)) (w : ℝ) :
    uniform (fun x => w ^ (pattern E x).card) = normalizer (alpha E) w := by
  rw [pattern_mean E (fun J => w ^ J.card)]
  have hid (a : ℝ) : 1 - a + w * a = 1 + (w - 1) * a := by ring
  simpa only [one_pow, mul_one, one_mul, hid, normalizer] using
    SignFiberTruncate.mixed_product univ (alpha E) w 1

/-- Replace the weight at the all-invisible pattern by any prescribed value.
In particular setting c = 0 gives the unnormalized sum off that pattern. -/
theorem mean_replace_full (E : ∀ i, Finset (Ω i)) (w c : ℝ) :
    uniform (fun x => if pattern E x = univ then c else w ^ (pattern E x).card) =
      normalizer (alpha E) w - (w ^ Fintype.card ι - c) * ∏ i, alpha E i := by
  have hfull : mass univ (alpha E) univ = ∏ i, alpha E i := by simp [mass]
  have hp := mean_pow E w
  rw [pattern_mean E (fun J => w ^ J.card)] at hp
  rw [pattern_mean E (fun J => if J = univ then c else w ^ J.card), ← hp]
  have hstep (J : Finset ι) :
      mass univ (alpha E) J * (if J = univ then c else w ^ J.card) =
        mass univ (alpha E) J * w ^ J.card -
        (if J = univ then (w ^ Fintype.card ι - c) * mass univ (alpha E) J else 0) := by
    by_cases hi : J = univ
    · rw [if_pos hi, if_pos hi, hi, card_univ]
      ring
    · rw [if_neg hi, if_neg hi, sub_zero]
  simp_rw [hstep]
  rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_powerset.mpr (subset_refl _)), hfull]

/-- The original tilt normalizer when the local probabilities equal 1 / (N + 1). -/
theorem mean_pow_horizontal (E : ∀ i, Finset (Ω i)) (N : ι → ℝ)
    (hN : ∀ i, 0 ≤ N i) (ha : ∀ i, alpha E i = 1 / (N i + 1)) {w : ℝ} (hw : 0 < w) :
    uniform (fun x => w ^ (pattern E x).card) = factor univ N w := by
  have h : alpha E = prob N 1 := funext ha
  rw [pattern_mean E (fun J => w ^ J.card), h]
  exact tilt_total (fun i _ => hN i) hw

open SignFiberCRT
variable {G : Type*} [AddCommGroup G]

/-- The local event that twice the vertical projection vanishes. -/
def freeSigns (b : ∀ i, Ω i → G) (i : ι) : Finset (Ω i) := by
  classical
  exact univ.filter fun u => (2 : ℕ) • b i u = 0

omit [DecidableEq ι] [∀ i, Nonempty (Ω i)] in
theorem invisible_eq_pattern (b : ∀ i, Ω i → G) (x : ∀ i, Ω i) :
    invisible (fun i => b i (x i)) = (pattern (freeSigns b) x).card := by
  classical
  rw [invisible, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext i
  simp [pattern, freeSigns]

/-- Count the normalized labels that have the same projected sum up to sign as τ. -/
def fiberSize (t : G) (b : ∀ i, Ω i → G) (τ : ι → Bool) (i : ι)
    (x : ∀ i, Ω i) : ℕ :=
  Nat.card {σ // SameFiber t (fun j => b j (x j)) σ τ ∧ σ i = true}

omit [∀ i, Nonempty (Ω i)] in
theorem fiberSize_eq (t : G) (ht : (2 : ℕ) • t = 0) (b : ∀ i, Ω i → G)
    (N : ι → ℕ) (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (hb : ∀ i u, N i • b i u = 0) (τ : ι → Bool) (i : ι) (x : ∀ i, Ω i) :
    fiberSize t b τ i x = if pattern (freeSigns b) x = univ then
      2 ^ (Fintype.card ι - 1) else 2 ^ (pattern (freeSigns b) x).card := by
  classical
  have hall : pattern (freeSigns b) x = univ ↔ ∀ j, (2 : ℕ) • b j (x j) = 0 := by
    simp [pattern, filter_eq_self, freeSigns]
  unfold fiberSize
  split
  · rename_i he
    exact normalized_card_of_invisible t ht _ (hall.mp he) τ i
  · rename_i he
    have hex := not_forall.mp (mt hall.mpr he)
    rw [← invisible_eq_pattern]
    exact normalized_card_of_visible t ht _ N hc (fun j => hb j (x j)) hex τ i

/-- Exact mean of powers of actual normalized fiber sizes. For the r-th
arrival statistic take n = r - 1. The subtraction records the single
all-invisible pattern and does not rely on an estimate for its size. -/
theorem mean_fiber_pow (t : G) (ht : (2 : ℕ) • t = 0) (b : ∀ i, Ω i → G)
    (N : ι → ℕ) (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (hb : ∀ i u, N i • b i u = 0) (τ : ι → Bool) (i : ι) (n : ℕ) :
    uniform (fun x => (fiberSize t b τ i x : ℝ) ^ n) =
      normalizer (alpha (freeSigns b)) (2 ^ n) -
        (((2 : ℝ) ^ n) ^ Fintype.card ι - ((2 : ℝ) ^ n) ^ (Fintype.card ι - 1)) *
          ∏ j, alpha (freeSigns b) j := by
  refine Eq.trans ?_ (mean_replace_full (freeSigns b) (2 ^ n) ((2 ^ n) ^ (Fintype.card ι - 1)))
  apply congrArg uniform
  funext x
  rw [fiberSize_eq t ht b N hc hb τ i x]
  split <;> rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm, pow_mul]

/-- Adding back the all-invisible correction and dividing by the number
of normalized labels gives exactly the score in the integral formula. -/
theorem corrected_score (t : G) (ht : (2 : ℕ) • t = 0) (b : ∀ i, Ω i → G)
    (N : ι → ℕ) (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (hb : ∀ i u, N i • b i u = 0) (τ : ι → Bool) (i : ι) (r : ℕ) :
    let w := (2 : ℝ) ^ (r - 1)
    let a := alpha (freeSigns b)
    (uniform (fun x => (fiberSize t b τ i x : ℝ) ^ (r - 1)) +
      (w ^ Fintype.card ι - w ^ (Fintype.card ι - 1)) * ∏ j, a j) /
        2 ^ (Fintype.card ι - 1) = SignFiberFormula.score univ a r := by
  dsimp only
  rw [mean_fiber_pow t ht b N hc hb τ i, sub_add_cancel]
  simp only [SignFiberFormula.score, card_univ, normalizer]

end
end GrossCrossings.Directional.SignFiberIndependence
