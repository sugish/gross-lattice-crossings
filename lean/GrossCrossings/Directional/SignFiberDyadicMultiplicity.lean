import GrossCrossings.Directional.SignFiberMultiplicity

/-!
# Tuples crossing fibers below a dyadic threshold

A first hit determines its fiber. If each fiber has at most a 1/B
fraction of all hits, the fraction of ordered distinct r-tuples
staying in it is at most B^(-(r-1)). The proof counts without
replacement and does not divide by the possibly zero factorial.

In the dyadic band 2^(k-1) < n ≤ 2^k, at most k-2 free signs suffice
for B = 2 on the event Y ≥ n. Integrating gives a bound using only
the moment of tuples crossing fibers on the region in question.
-/

namespace GrossCrossings.Directional.SignFiberDyadicMultiplicity

open Finset MeasureTheory SignFiberExperiment SignFiberMultiplicity SignFiberGridMoment

noncomputable section

section Counts

variable {ι : Type*} {S : Finset ι} {a : ι → ℕ} {y B : ℕ}

/-- No assumption on the number of fibers, or on the total y. -/
theorem single_scaled (hs : ∑ i ∈ S, a i = y) (hB : 0 < B)
    (ha : ∀ i ∈ S, B * a i ≤ y) (d : ℕ) :
    B ^ d * (∑ i ∈ S, (a i).descFactorial (d + 1)) ≤ y.descFactorial (d + 1) := by
  induction d with
  | zero => simp [hs]
  | succ d ih =>
    have h (i : ι) (hi : i ∈ S) : B * (a i - (d + 1)) ≤ y - (d + 1) := by
      rw [Nat.mul_sub]
      have h₁ := ha i hi
      have h₂ := Nat.le_mul_of_pos_left (d + 1) hB
      omega
    calc
      _ = B ^ d * ∑ i ∈ S, (B * (a i - (d + 1))) * (a i).descFactorial (d + 1) := by
        rw [pow_succ, mul_assoc, Finset.mul_sum]
        refine congrArg (B ^ d * ·) (Finset.sum_congr rfl fun i _ => ?_)
        rw [Nat.descFactorial_succ (a i) (d + 1), mul_assoc]
      _ ≤ B ^ d * ∑ i ∈ S, (y - (d + 1)) * (a i).descFactorial (d + 1) :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (h i hi))
      _ = (y - (d + 1)) * (B ^ d * ∑ i ∈ S, (a i).descFactorial (d + 1)) := by
        rw [← Finset.mul_sum, mul_left_comm]
      _ ≤ _ := by
        rw [Nat.descFactorial_succ y (d + 1)]
        exact Nat.mul_le_mul_left _ ih

private theorem falling_mono {n y : ℕ} (hy : n ≤ y) (r : ℕ) :
    n.descFactorial r ≤ y.descFactorial r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact Nat.mul_le_mul (Nat.sub_le_sub_right hy r) ih

end Counts

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] {m k n r : ℕ}
  (E : Sample Ω m) (x : Ω) {t : G} {b : Fin (m+1) → G} {N : Fin (m+1) → ℕ}

/-- The actual ordered distinct tuple count outside the single-fiber sum. -/
def mixed (t : G) (b : Fin (m+1) → G) (r : ℕ) : ℝ :=
  weight (Y E) r x - single E x t b r

theorem mixed_nonneg (t : G) (b : Fin (m+1) → G) (hr : 0 < r) :
    0 ≤ mixed E x t b r := by
  have ha (i : Finset G) (hi : i ∈ representatives t b) :
      1 * hits E x t b i ≤ Y E x := by
    rw [one_mul, ← hits_sum E x t b]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  have h := single_scaled (hits_sum E x t b) zero_lt_one ha (r - 1)
  rw [one_pow, one_mul, Nat.sub_add_cancel hr] at h
  unfold mixed weight single
  rw [sub_nonneg]
  exact_mod_cast h

open SignFiberCRT

theorem single_dyadic (ht : (2 : ℕ) • t = 0)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (hb : ∀ i, N i • b i = 0)
    (hj : invisible b + 2 ≤ k) (hn : 2 ^ (k - 1) < n) (hy : n ≤ Y E x)
    (hr : 0 < r) :
    (2 : ℝ) ^ (r - 1) * single E x t b r ≤ weight (Y E) r x := by
  have ha (i : Finset G) (hi : i ∈ representatives t b) :
      2 * hits E x t b i ≤ Y E x := by
    refine (Nat.mul_le_mul_left 2 (hits_bound E x ht hc hb hi)).trans ?_
    rw [← pow_succ']
    have hw : SignFiberMultiplicity.width b ≤ invisible b := min_le_right _ _
    exact (Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ))
      (show SignFiberMultiplicity.width b + 1 ≤ k - 1 by omega)).trans (hn.le.trans hy)
  have h := single_scaled (hits_sum E x t b) (by norm_num : 0 < (2 : ℕ)) ha (r - 1)
  rw [Nat.sub_add_cancel hr] at h
  unfold single weight
  exact_mod_cast h

/-- At least half of the tuples visit two or more fibers. The upper
bound n ≤ 2^k is unnecessary. -/
theorem half (ht : (2 : ℕ) • t = 0)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (hb : ∀ i, N i • b i = 0)
    (hj : invisible b + 2 ≤ k) (hn : 2 ^ (k - 1) < n) (hy : n ≤ Y E x)
    (hr : 2 ≤ r) :
    weight (Y E) r x ≤ 2 * mixed E x t b r := by
  have hs := single_dyadic E x ht hc hb hj hn hy (by omega : 0 < r)
  have hp : (2 : ℝ) ≤ 2 ^ (r - 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by omega : 1 ≤ r - 1)
  have h₀ : 0 ≤ single E x t b r := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold mixed
  linarith [mul_le_mul_of_nonneg_right hp h₀]

section Integrals

variable {μ : Measure Ω} [IsFiniteMeasure μ] {S R : Set Ω}

/-- Local Markov bound without division, including the case n < r. -/
theorem markov {f : Ω → ℝ} {b : ℝ} (hs : MeasurableSet S) (hi : S ⊆ R)
    (hf : IntegrableOn f R μ) (hp : ∀ x, 0 ≤ f x) (hb : ∀ x ∈ S, b ≤ f x) :
    μ.real S * b ≤ ∫ x in R, f x ∂μ := by
  have h := setIntegral_mono_on (show IntegrableOn (fun _ => b) S μ from integrable_const _) (hf.mono_set hi) hs hb
  rw [setIntegral_const, smul_eq_mul] at h
  exact h.trans (integral_mono_measure (Measure.restrict_mono hi le_rfl)
    (ae_of_all _ hp) hf)

/-- Applies at order r+1 in the ordinary region, or order r in the far cusp. -/
theorem factorial_markov (hs : MeasurableSet S) (hi : S ⊆ R)
    (hy : ∀ x ∈ S, n ≤ Y E x) (r : ℕ) :
    μ.real S * (n.descFactorial r : ℝ) ≤ ∫ x in R, weight (Y E) r x ∂μ := by
  apply markov hs hi (SignFiberExperiment.weight_integrable E μ r).integrableOn
    (weight_nonneg _ _)
  exact fun x hx => Nat.cast_le.mpr (falling_mono (hy x hx) r)

/-- A mixed moment on a region R controls every measurable subevent S
satisfying the small-fiber condition and the count threshold. -/
theorem mixed_markov {T : Ω → G} {V : Ω → Fin (m+1) → G}
    (hs : MeasurableSet S) (hi : S ⊆ R)
    (hf : IntegrableOn (fun x => mixed E x (T x) (V x) r) R μ)
    (ht : ∀ x ∈ S, (2 : ℕ) • T x = 0)
    (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (hb : ∀ x ∈ S, ∀ i, N i • V x i = 0)
    (hj : ∀ x ∈ S, invisible (V x) + 2 ≤ k)
    (hn : 2 ^ (k - 1) < n) (hy : ∀ x ∈ S, n ≤ Y E x) (hr : 2 ≤ r) :
    μ.real S * (n.descFactorial r : ℝ) ≤ 2 * ∫ x in R, mixed E x (T x) (V x) r ∂μ := by
  rw [← integral_const_mul]
  apply markov hs hi (hf.const_mul 2)
  · exact fun x => mul_nonneg (by norm_num) (mixed_nonneg E x _ _ (by omega))
  · intro x hx
    exact (Nat.cast_le.mpr (falling_mono (hy x hx) r)).trans
      (half E x (ht x hx) hc (hb x hx) (hj x hx) hn (hy x hx) hr)

end Integrals
end
end GrossCrossings.Directional.SignFiberDyadicMultiplicity
