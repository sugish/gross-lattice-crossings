import GrossCrossings.Directional.SignFiberPrime

/-!
# Exact cardinality tilt at a dyadic threshold

Group the Bernoulli atoms by their cardinality. The untreated coefficients
come from the uniform primitive grid and the tilted coefficients are
probabilities with the new independent parameters. The change of measure,
including its effect on adjacent bins, is exact. No local limit theorem is
used in this file.
-/

namespace GrossCrossings.Directional.SignFiberDyadicTilt

open Finset SignFiberTilt SignFiberIndependence SignFiberGrid
noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- Probability of exactly j successes in the product with parameters a. -/
def law (I : Finset ι) (a : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ J ∈ I.powerset with J.card = j, mass I a J

/-- Original count probabilities, with success parameters 1 / (N i + 1). -/
def b (I : Finset ι) (N : ι → ℝ) := law I (prob N 1)

/-- Tilted count probabilities, with success parameters w / (N i + w). -/
def q (I : Finset ι) (N : ι → ℝ) (w : ℝ) := law I (prob N w)

variable {I : Finset ι} {a N : ι → ℝ} {w : ℝ} {k : ℕ}

theorem law_expectation (I : Finset ι) (a : ι → ℝ) (g : ℕ → ℝ) :
    ∑ j ∈ range (I.card + 1), law I a j * g j =
      ∑ J ∈ I.powerset, mass I a J * g J.card := by
  have h : ∀ J ∈ I.powerset, J.card ∈ range (I.card + 1) :=
    fun _ hJ => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hJ)))
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun j _ => ?_
  rw [law, sum_mul]
  exact sum_congr rfl fun J hJ => by rw [(mem_filter.mp hJ).2]

theorem law_total (I : Finset ι) (a : ι → ℝ) :
    ∑ j ∈ range (I.card + 1), law I a j = 1 := by
  simpa only [mul_one, total] using law_expectation I a (fun _ => 1)

theorem law_mean (I : Finset ι) (a : ι → ℝ) :
    ∑ j ∈ range (I.card + 1), law I a j * (j : ℝ) = ∑ i ∈ I, a i :=
  (law_expectation I a (fun j => j)).trans (mean I a)

theorem law_variance (I : Finset ι) (a : ι → ℝ) :
    ∑ j ∈ range (I.card + 1), law I a j * ((j : ℝ) - ∑ i ∈ I, a i)^2 =
      ∑ i ∈ I, a i * (1 - a i) :=
  (law_expectation I a (fun j => ((j : ℝ) - ∑ i ∈ I, a i)^2)).trans (variance I a)

theorem generating (I : Finset ι) (a : ι → ℝ) (t : ℝ) :
    ∑ j ∈ range (I.card + 1), law I a j * t ^ j =
      ∏ i ∈ I, (1 - a i + t * a i) := by
  rw [law_expectation I a (fun j => t ^ j)]
  simpa only [one_pow, mul_one, one_mul] using SignFiberTruncate.mixed_product I a t 1

theorem law_nonneg (ha : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ 1) (j : ℕ) :
    0 ≤ law I a j :=
  sum_nonneg fun J _ => mass_nonneg a ha J

theorem law_pos (ha : ∀ i ∈ I, 0 < a i ∧ a i < 1) (hk : k ≤ I.card) :
    0 < law I a k := by
  obtain ⟨J, hJ, hcard⟩ := le_card_iff_exists_subset_card.mp hk
  refine sum_pos (fun S _ => prod_pos fun i hi => ?_)
    ⟨J, mem_filter.mpr ⟨mem_powerset.mpr hJ, hcard⟩⟩
  split
  · exact (ha i hi).1
  · exact sub_pos.mpr (ha i hi).2

theorem law_zero (a : ι → ℝ) (hk : I.card < k) : law I a k = 0 := by
  apply sum_eq_zero
  intro J hJ
  obtain ⟨hs, he⟩ := mem_filter.mp hJ
  exact False.elim (hk.not_ge (he ▸ card_le_card (mem_powerset.mp hs)))

theorem q_pos (hN : ∀ i ∈ I, 0 < N i) (hw : 0 < w) (hk : k ≤ I.card) :
    0 < q I N w k := by
  refine law_pos (fun i hi => ?_) hk
  have hn := hN i hi
  unfold prob
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (lt_add_of_pos_left w hn)⟩

omit [DecidableEq ι] in
theorem factor_pos (hN : ∀ i ∈ I, 0 ≤ N i) (hw : 0 < w) : 0 < factor I N w := by
  refine prod_pos fun i hi => ?_
  have := hN i hi
  positivity

/-- The original generating function, valid even for nonpositive t. -/
theorem generating_b (hN : ∀ i ∈ I, 0 ≤ N i) (t : ℝ) :
    ∑ j ∈ range (I.card + 1), b I N j * t ^ j = factor I N t := by
  rw [b, generating]
  refine prod_congr rfl fun i hi => ?_
  have := hN i hi
  unfold prob
  field_simp
  ring

theorem tilt (hN : ∀ i ∈ I, 0 ≤ N i) (hw : 0 < w) (j : ℕ) :
    b I N j * w ^ j = factor I N w * q I N w j := by
  rw [b, q, law, law, ← tilt_event (filter_subset _ _) hN hw, sum_mul]
  exact sum_congr rfl fun J hJ => by rw [(mem_filter.mp hJ).2]

theorem q_eq (hN : ∀ i ∈ I, 0 ≤ N i) (hw : 0 < w) (j : ℕ) :
    q I N w j = w ^ j * b I N j / factor I N w := by
  rw [mul_comm, tilt hN hw, mul_div_cancel_left₀ _ (factor_pos hN hw).ne']

theorem b_eq (hN : ∀ i ∈ I, 0 ≤ N i) (hw : 0 < w) (j : ℕ) :
    b I N j = factor I N w * q I N w j / w ^ j :=
  (eq_div_iff (pow_pos hw j).ne').mpr (tilt hN hw j)

/-- Exact ratio at an arbitrary gap. The denominator is positive on the support. -/
theorem ratio (hN : ∀ i ∈ I, 0 < N i) (hw : 0 < w) (hk : k ≤ I.card) (d : ℕ) :
    b I N (k + d) / b I N k = q I N w (k + d) / q I N w k / w ^ d := by
  have h : ∀ i ∈ I, 0 ≤ N i := fun i hi => (hN i hi).le
  have hp := factor_pos h hw
  have hq := q_pos hN hw hk
  rw [b_eq h hw (k + d), b_eq h hw k, pow_add]
  field_simp

theorem adjacent (hN : ∀ i ∈ I, 0 < N i) (hw : 0 < w) (hk : k ≤ I.card) :
    b I N (k + 1) / b I N k = q I N w (k + 1) / q I N w k / w := by
  simpa only [pow_one] using ratio hN hw hk 1

/-- The factor 8 at a dyadic jump, before applying any Gaussian estimate. -/
theorem adjacent_dyadic (hN : ∀ i ∈ I, 0 < N i) (hk : k ≤ I.card)
    {r : ℕ} (hr : 0 < r) :
    4 * (b I N (k + 1) / b I N k) =
      8 / 2 ^ r * (q I N (2 ^ (r - 1)) (k + 1) / q I N (2 ^ (r - 1)) k) := by
  rw [adjacent hN (by positivity : (0 : ℝ) < 2 ^ (r - 1)) hk]
  have e : (2 : ℝ) ^ r = 2 ^ (r - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hr]
  rw [e]
  ring

/-- Exact free-sign count law under a uniform product of finite input grids. -/
theorem uniform_count [Fintype ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] [∀ i, Nonempty (Ω i)] (E : ∀ i, Finset (Ω i)) (j : ℕ) :
    uniform (fun x => if (pattern E x).card = j then 1 else 0) =
      law univ (alpha E) j := by
  rw [pattern_mean E (fun J => if J.card = j then 1 else 0), law, sum_filter]
  simp only [mul_ite, mul_one, mul_zero]

/-- In particular a=1 gives the original count probability for the first m odd primes. -/
theorem grid_b (a m j : ℕ) :
    uniform (fun x => if (pattern (freeSigns (vertical (SignFiberPrime.orders a m))) x).card = j
      then 1 else 0) =
      b univ (fun i : Fin m => (SignFiberPrime.q a i.val : ℝ)) j := by
  let inst : ∀ i, Nonempty (Point (SignFiberPrime.orders a m i)) :=
    fun i => point_nonempty (lt_of_lt_of_le (by decide : 0 < 3) (SignFiberPrime.orders_ge_three a i))
  rw [uniform_count]
  have h : alpha (freeSigns (vertical (SignFiberPrime.orders a m))) =
      prob (fun i : Fin m => (SignFiberPrime.q a i.val : ℝ)) 1 :=
    funext (SignFiberPrime.free_probability_eq a)
  rw [h, b]

/-- Rewriting b_k / (M 2^k) with exactly the normalization of the crossing. -/
theorem grid_scale (a : ℕ) {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (k : ℕ) :
    let N := fun i : Fin m => (SignFiberPrime.q a i.val : ℝ)
    let w := (2 : ℝ) ^ (r - 1)
    b univ N k / (2 ^ (m - 1) * 2 ^ k) =
      SignFiberCrossing.T (SignFiberPrime.q a) w m * q univ N w k / 2 ^ (r * k) := by
  dsimp only
  have h : ∀ i ∈ (univ : Finset (Fin m)), 0 ≤ (SignFiberPrime.q a i.val : ℝ) :=
    fun _ _ => Nat.cast_nonneg _
  have e : (2 : ℝ) ^ (r * k) = ((2 : ℝ) ^ (r - 1)) ^ k * 2 ^ k := by
    rw [← mul_pow, ← pow_succ, Nat.sub_add_cancel hr, pow_mul]
  rw [e, b_eq h (by positivity : (0 : ℝ) < 2 ^ (r - 1)), SignFiberCrossing.T_eq _ _ hm,
    SignFiberCrossing.P, prod_range, factor]
  ring

end
end GrossCrossings.Directional.SignFiberDyadicTilt
