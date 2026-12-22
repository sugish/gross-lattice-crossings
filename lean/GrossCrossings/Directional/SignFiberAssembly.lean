import GrossCrossings.Directional.SignFiberFormula
import GrossCrossings.Directional.SignFiberShape

/-!
# Averaging the single-fiber estimates

In §§3–5 of poisson-fiber-law.md each set J of free signs has its own
single-fiber contribution after integration. The middle estimate and the
two distinct endpoint bounds are inputs. At the nearly full end one loses
the entire denominator M because one can drop the vertical test.

The finite bound keeps the ordinary region and the residual contribution
(including multiple fibers) separate. Its specialization to the two moments
gives the hypotheses used to normalize the distribution of the shape.
-/

namespace GrossCrossings.Directional.SignFiberAssembly

open Finset Filter Topology SignFiberTilt SignFiberTruncate SignFiberFormula
  SignFiberClipped SignFiberShape
noncomputable section

def w (r : ℕ) : ℝ := 2 ^ (r - 1)
def M {ι : Type*} (I : Finset ι) : ℝ := 2 ^ (I.card - 1)

/-- The three contributions to one moment, and the three coefficients in
the bounds on the single-fiber term. -/
structure Data (ι : Type*) where
  single : Finset ι → ℝ
  ordinary : ℝ
  residual : ℝ
  central : ℝ
  few : ℝ
  many : ℝ

section Finite

variable {ι : Type*} {I : Finset ι} {α : ι → ℝ} {r d : ℕ} {G v a : ℝ} {X : Data ι}

/-- Local estimates after conditioning on J and integrating. The middle
coefficient can absorb the omitted tail of the section integral. -/
structure Conditional (I : Finset ι) (r d : ℕ) (G : ℝ) (X : Data ι) : Prop where
  central_nonneg : 0 ≤ X.central
  few_nonneg : 0 ≤ X.few
  many_nonneg : 0 ≤ X.many
  middle : ∀ J ∈ I.powerset, d < J.card → d < I.card - J.card →
    |X.single J - G / M I * w r ^ J.card| ≤ X.central / M I * w r ^ J.card
  left : ∀ J ∈ I.powerset, J.card ≤ d →
    |X.single J| ≤ X.few / M I * w r ^ J.card
  right : ∀ J ∈ I.powerset, I.card - J.card ≤ d →
    |X.single J| ≤ X.many * w r ^ J.card

def leftBound (I : Finset ι) (α : ι → ℝ) (r d : ℕ) (v : ℝ) : ℝ :=
  (∏ i ∈ I, (1 - α i + v * w r * α i)) / v ^ d

def rightBound (I : Finset ι) (α : ι → ℝ) (r d : ℕ) (v : ℝ) : ℝ :=
  (∏ i ∈ I, (v * (1 - α i) + w r * α i)) / v ^ d

/-- The endpoint costs include restoring the main term on the discarded sets. -/
def singleError (I : Finset ι) (α : ι → ℝ) (r d : ℕ) (v G : ℝ) (X : Data ι) : ℝ :=
  X.central * score I α r +
  (X.few + |G|) / M I * leftBound I α r d v +
  (X.many + |G| / M I) * rightBound I α r d v

def error (I : Finset ι) (α : ι → ℝ) (r d : ℕ) (v base G : ℝ) (X : Data ι) : ℝ :=
  |X.ordinary - base| + singleError I α r d v G X + |X.residual|

private theorem w_pos (r : ℕ) : 0 < w r := by unfold w; positivity
private theorem M_pos (I : Finset ι) : 0 < M I := by unfold M; positivity

theorem score_nonneg (hα : ∀ i ∈ I, 0 ≤ α i ∧ α i ≤ 1) (r : ℕ) :
    0 ≤ score I α r := by
  unfold score
  refine div_nonneg (prod_nonneg ?_) (by positivity)
  intro i hi
  exact add_nonneg zero_le_one (mul_nonneg
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (hα i hi).1)

private theorem local_bound (h : Conditional I r d G X) {J : Finset ι}
    (hJ : J ∈ I.powerset) :
    |X.single J - G / M I * w r ^ J.card| ≤
      X.central / M I * w r ^ J.card +
      (if J.card ≤ d then (X.few + |G|) / M I * w r ^ J.card else 0) +
      (if I.card - J.card ≤ d then (X.many + |G| / M I) * w r ^ J.card else 0) := by
  have hm := M_pos I
  have hp := pow_pos (w_pos r) J.card
  have hc := mul_nonneg (div_nonneg h.central_nonneg hm.le) hp.le
  have hs : |X.single J - G / M I * w r ^ J.card| ≤
      |X.single J| + |G| / M I * w r ^ J.card := by
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_neg, abs_mul, abs_div, abs_of_pos hm, abs_of_pos hp]
  by_cases hl : J.card ≤ d
  · rw [if_pos hl, add_div, add_mul]
    refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le hc
      (hs.trans (add_le_add (h.left J hJ hl) le_rfl))) ?_
    split
    · exact mul_nonneg (add_nonneg h.many_nonneg (div_nonneg (abs_nonneg _) hm.le)) hp.le
    · exact le_rfl
  · rw [if_neg hl, add_zero]
    by_cases hr : I.card - J.card ≤ d
    · rw [if_pos hr, add_mul]
      exact le_add_of_nonneg_of_le hc (hs.trans (add_le_add (h.right J hJ hr) le_rfl))
    · rw [if_neg hr, add_zero]
      exact h.middle J hJ (lt_of_not_ge hl) (lt_of_not_ge hr)

variable [DecidableEq ι]

def value (I : Finset ι) (α : ι → ℝ) (X : Data ι) : ℝ :=
  X.ordinary + (∑ J ∈ I.powerset, mass I α J * X.single J) + X.residual

private def weight (I : Finset ι) (α : ι → ℝ) (r : ℕ) (J : Finset ι) : ℝ :=
  mass I α J * w r ^ J.card

private theorem main_sum (I : Finset ι) (α : ι → ℝ) (r : ℕ) (c : ℝ) :
    (∑ J ∈ I.powerset, c / M I * weight I α r J) = c * score I α r := by
  have h := mixed_product I α (w r) 1
  simp only [one_pow, mul_one, one_mul] at h
  have he (a : ℝ) : 1 - a + w r * a = 1 + (w r - 1) * a := by ring
  simp_rw [he] at h
  unfold weight
  rw [← mul_sum, h]
  unfold score M w
  ring

private theorem weighted_bound (hα : ∀ i ∈ I, 0 ≤ α i ∧ α i ≤ 1)
    (h : Conditional I r d G X) {J : Finset ι} (hJ : J ∈ I.powerset) :
    |mass I α J * X.single J - G / M I * weight I α r J| ≤
      X.central / M I * weight I α r J +
      (if J.card ≤ d then (X.few + |G|) / M I * weight I α r J else 0) +
      (if I.card - J.card ≤ d then (X.many + |G| / M I) * weight I α r J else 0) := by
  have hp := mass_nonneg α hα J
  unfold weight
  rw [mul_left_comm (G / M I), ← mul_sub, abs_mul, abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left (local_bound h hJ) hp).trans_eq ?_
  split_ifs <;> ring

/-- Average over all free-sign sets, including the exceptional full set. -/
theorem single_bound (hα : ∀ i ∈ I, 0 ≤ α i ∧ α i ≤ 1) (hv : 0 < v) (hv' : v ≤ 1)
    (h : Conditional I r d G X) :
    |(∑ J ∈ I.powerset, mass I α J * X.single J) - G * score I α r| ≤
      singleError I α r d v G X := by
  have hl : (∑ J ∈ I.powerset with J.card ≤ d, weight I α r J) ≤
      leftBound I α r d v := by
    apply (le_div_iff₀ (pow_pos hv d)).2
    rw [mul_comm]
    exact few_successes d hα (w_pos r).le hv.le hv'
  have hr : (∑ J ∈ I.powerset with I.card - J.card ≤ d, weight I α r J) ≤
      rightBound I α r d v := by
    apply (le_div_iff₀ (pow_pos hv d)).2
    rw [mul_comm]
    exact few_failures d hα (w_pos r).le hv.le hv'
  rw [← main_sum I α r G, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (s := I.powerset) fun J hJ => weighted_bound hα h hJ).trans ?_
  rw [sum_add_distrib, sum_add_distrib, main_sum, ← sum_filter, ← sum_filter,
    ← mul_sum, ← mul_sum]
  have hm := (M_pos I).le
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hl (div_nonneg (add_nonneg h.few_nonneg (abs_nonneg _)) hm)))
    (mul_le_mul_of_nonneg_left hr (add_nonneg h.many_nonneg (div_nonneg (abs_nonneg _) hm)))

/-- A finite estimate with no growth assumptions on the score. -/
theorem bound (base : ℝ) (hα : ∀ i ∈ I, 0 ≤ α i ∧ α i ≤ 1)
    (hv : 0 < v) (hv' : v ≤ 1) (h : Conditional I r d G X) :
    |value I α X - (base + G * score I α r)| ≤ error I α r d v base G X := by
  rw [show value I α X - (base + G * score I α r) = X.ordinary - base +
    ((∑ J ∈ I.powerset, mass I α J * X.single J) - G * score I α r) +
    X.residual by unfold value; ring]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add le_rfl (single_bound hα hv hv' h))) le_rfl)

/-- At the unit threshold the ordinary region contributes a main term of one. -/
theorem total (hr : 3 < r) (hα : ∀ i ∈ I, 0 ≤ α i ∧ α i ≤ 1)
    (hv : 0 < v) (hv' : v ≤ 1) (h : Conditional I r d (geometry r) X) :
    |value I α X - (1 + A * score I α r * (r / ((r : ℝ) - 3)))| ≤
      error I α r d v 1 (geometry r) X := by
  have hg : geometry r * score I α r = A * score I α r * (r / ((r : ℝ) - 3)) := by
    rw [geometry, SignFiberSection.normalized_integral hr, A]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [← hg]
  exact bound 1 hα hv hv' h

/-- For a finite cutoff the entire ordinary contribution is charged to the error. -/
theorem restricted (hα : ∀ i ∈ I, 0 ≤ α i ∧ α i ≤ 1)
    (hv : 0 < v) (hv' : v ≤ 1) (h : Conditional I r d (A * K r a) X) :
    |value I α X - A * score I α r * K r a| ≤ error I α r d v 0 (A * K r a) X := by
  rw [show A * score I α r * K r a = 0 + A * K r a * score I α r by ring]
  exact bound 0 hα hv hv' h

def pairError (I : Finset ι) (α : ι → ℝ) (r d : ℕ) (v a : ℝ) (cut full : Data ι) : ℝ :=
  max (error I α r d v 0 (A * K r a) cut) (error I α r d v 1 (geometry r) full)

end Finite

/-- With growing index sets it suffices to check the individual conditional
estimates eventually and show that the two explicit error budgets vanish.
No upper bound on the score itself is needed here. -/
theorem estimates {ι : ℕ → Type*} [∀ n, DecidableEq (ι n)]
    {I : ∀ n, Finset (ι n)} {α : ∀ n, ι n → ℝ} {r d : ℕ → ℕ} {v : ℕ → ℝ}
    {a : ℝ} {cut full : ∀ n, Data (ι n)} (hr : Tendsto r atTop atTop)
    (h : ∀ᶠ n in atTop, (∀ i ∈ I n, 0 ≤ α n i ∧ α n i ≤ 1) ∧ 0 < v n ∧ v n ≤ 1 ∧
      Conditional (I n) (r n) (d n) (A * K (r n) a) (cut n) ∧
      Conditional (I n) (r n) (d n) (geometry (r n)) (full n))
    (hε : Tendsto (fun n => pairError (I n) (α n) (r n) (d n) (v n) a (cut n) (full n))
      atTop (𝓝 0)) :
    SignFiberShape.Estimates a r (fun n => score (I n) (α n) (r n))
      (fun n => value (I n) (α n) (cut n)) (fun n => value (I n) (α n) (full n))
      (fun n => pairError (I n) (α n) (r n) (d n) (v n) a (cut n) (full n)) := by
  refine ⟨hr, hε, ?_, ?_, ?_⟩
  · filter_upwards [h] with n hn
    exact score_nonneg hn.1 (r n)
  · filter_upwards [h] with n hn
    obtain ⟨hα, hv, hv', hc, _⟩ := hn
    exact (restricted hα hv hv' hc).trans (le_max_left _ _)
  · filter_upwards [h, hr.eventually (eventually_gt_atTop 3)] with n hn hn'
    obtain ⟨hα, hv, hv', _, hf⟩ := hn
    exact (total hn' hα hv hv' hf).trans (le_max_right _ _)


end
end GrossCrossings.Directional.SignFiberAssembly
