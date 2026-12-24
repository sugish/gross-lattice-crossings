import GrossCrossings.Directional.WindowAngle
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Conditional length and ordinary angle limits

This uses the explicit density from the angular change of variables.
The limiting domain uses the first n-1 log length deficits. The last
one is restored in the output of both tests.
-/

namespace GrossCrossings.Directional.WindowAngle

open Real Filter Topology MeasureTheory Set

noncomputable section

abbrev Input (n : ℕ) := (Fin (n-1) → ℝ) × (Pair n → ℝ)
abbrev Output (n : ℕ) := ((Fin (n-1) → ℝ) × ℝ) × (Pair n → ℝ)

variable {n : ℕ}

def energy (u : Input n) : ℝ := (∑ i, u.1 i) + ∑ p, u.2 p ^ 2

def domain (n : ℕ) : Set (Input n) := {u | (∀ i, 0 ≤ u.1 i) ∧ energy u ≤ 1}

/-- Squared mass before step i of column j. -/
def prior (w : Pair n → ℝ) (i j : Fin n) : ℝ :=
  ∑ p : Pair n with p.val.2 = j ∧ p.val.1 < i, w p ^ 2

/-- Off-diagonal entry after removing the common square root. -/
def entry (h : ℝ) (w : Pair n → ℝ) (p : Pair n) : ℝ :=
  exp (-(h * prior w p.val.1 p.val.2)) * psi (h * w p ^ 2) * w p

/-- Pairs of entries in the same row strictly above the first index. -/
def cross (p : Pair n) : Finset (Pair n × Pair n) :=
  Finset.univ.filter fun q =>
    q.1.val.1 = q.2.val.1 ∧ q.1.val.2 = p.val.1 ∧ q.2.val.2 = p.val.2

/-- The ordinary signed cosines divided by √(2h), written continuously
from the right at h = 0. -/
def cosine (h : ℝ) (w : Pair n → ℝ) (p : Pair n) : ℝ :=
  exp (-(h * prior w p.val.1 p.val.1)) * entry h w p +
    √(2*h) * ∑ q ∈ cross p, entry h w q.1 * entry h w q.2

def observation (h : ℝ) (u : Input n) : Output n :=
  ((u.1, 1 - energy u), cosine h u.2)

theorem observation_zero (u : Input n) :
    observation 0 u = ((u.1, 1 - energy u), u.2) := by
  have h : cosine 0 u.2 = u.2 := by
    funext p
    simp [cosine, entry, psi]
  exact congrArg (Prod.mk (u.1, 1 - energy u)) h

theorem observation_measurable (h : ℝ) :
    Measurable (observation (n := n) h) := by
  have hp (i j : Fin n) : Measurable (fun u : Input n => prior u.2 i j) := by
    unfold prior
    fun_prop
  have he (p : Pair n) : Measurable (fun u : Input n => entry h u.2 p) := by
    unfold entry
    have := psi_measurable
    fun_prop
  unfold observation cosine energy
  fun_prop

theorem weight_measurable (h : ℝ) :
    Measurable (fun u : Input n => weight h u.2) := by
  have := psi_measurable
  unfold weight factor
  fun_prop

private theorem to_zero : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem entry_tendsto (w : Pair n → ℝ) (p : Pair n) :
    Tendsto (fun h => entry h w p) (𝓝[>] 0) (𝓝 (w p)) := by
  have hp : Tendsto (fun h : ℝ => exp (-(h * w p ^ 2))) (𝓝[>] 0) (𝓝 1) := by
    simpa using (to_zero.mul_const (w p ^ 2)).neg.rexp
  have ha : Tendsto (fun h => psi (h * w p ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hp tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact (psi_bounds (mul_nonneg (le_of_lt hh) (sq_nonneg _))).1
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact (psi_bounds (mul_nonneg (le_of_lt hh) (sq_nonneg _))).2
  simpa [entry] using
    (((to_zero.mul_const (prior w p.val.1 p.val.2)).neg.rexp.mul ha).mul_const (w p))

theorem observation_tendsto (u : Input n) :
    Tendsto (fun h => observation h u) (𝓝[>] 0) (𝓝 (observation 0 u)) := by
  rw [observation_zero]
  refine tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun p => ?_)
  have hc := tendsto_finsetSum (cross p)
    (fun q _ => (entry_tendsto u.2 q.1).mul (entry_tendsto u.2 q.2))
  have hl := (to_zero.mul_const (prior u.2 p.val.1 p.val.1)).neg.rexp.mul
    (entry_tendsto u.2 p)
  simpa [cosine] using hl.add ((to_zero.const_mul 2).sqrt.mul hc)

/-- Test integrals for the unnormalized law. The angular formula
allows an arbitrary finite reference measure on the fixed domain. -/
theorem tests {μ : Measure (Input n)} [IsFiniteMeasure μ]
    (hu : ∀ᵐ u ∂μ, u ∈ domain n) (f : Output n → ℝ) (hf : Continuous f)
    {K : ℝ} (hk : ∀ x, |f x| ≤ K) :
    Tendsto (fun h => ∫ u, weight h u.2 * f (observation h u) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ u, f (observation 0 u) ∂μ)) := by
  have hs : ∀ᵐ u ∂μ, ∑ p, u.2 p ^ 2 ≤ 1 := by
    filter_upwards [hu] with u hu
    exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => hu.1 i))) hu.2
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => exp n * K)
  · exact Eventually.of_forall fun h => ((weight_measurable h).mul
      (hf.measurable.comp (observation_measurable h))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, to_zero.eventually (gt_mem_nhds zero_lt_one)]
      with h hh h1
    filter_upwards [hs] with u hu
    obtain ⟨hw, hw'⟩ := weight_bounds (le_of_lt hh) hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zero_le_one.trans hw)]
    exact mul_le_mul (hw'.trans (exp_le_exp.mpr
      (mul_le_of_le_one_right (Nat.cast_nonneg n) h1.le))) (hk _)
      (abs_nonneg _) (exp_pos _).le
  · exact integrable_const _
  · filter_upwards [hs] with u hu
    simpa using (weight_tendsto hu).mul (hf.continuousAt.tendsto.comp (observation_tendsto u))

/-- Convergence of the normalized test integrals, i.e. weak convergence
for bounded continuous tests. -/
theorem normalized {μ : Measure (Input n)} [IsFiniteMeasure μ] [NeZero μ]
    (hu : ∀ᵐ u ∂μ, u ∈ domain n) (f : Output n → ℝ) (hf : Continuous f)
    {K : ℝ} (hk : ∀ x, |f x| ≤ K) :
    Tendsto (fun h => (∫ u, weight h u.2 * f (observation h u) ∂μ) /
      (∫ u, weight h u.2 ∂μ)) (𝓝[>] 0)
      (𝓝 ((∫ u, f (observation 0 u) ∂μ) / μ.real univ)) := by
  have hd : Tendsto (fun h => ∫ u, weight h u.2 ∂μ) (𝓝[>] 0) (𝓝 (μ.real univ)) := by
    simpa using tests hu (fun _ => 1) continuous_const (K := 1) (by simp)
  exact (tests hu f hf hk).div hd (measureReal_univ_pos.ne')

theorem energy_continuous : Continuous (energy (n := n)) := by
  unfold energy
  fun_prop

theorem domain_closed (n : ℕ) : IsClosed (domain n) := by
  have h : IsClosed {u : Input n | ∀ i, 0 ≤ u.1 i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_le continuous_const (by fun_prop))
  exact h.inter (isClosed_le energy_continuous continuous_const)

theorem domain_compact (n : ℕ) : IsCompact (domain n) := by
  refine (isCompact_Icc (a := (-1 : Input n)) (b := 1)).of_isClosed_subset
    (domain_closed n) ?_
  intro u hu
  have h1 : ∑ i, u.1 i ≤ 1 := le_trans
    (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))) hu.2
  have h2 : ∑ p, u.2 p ^ 2 ≤ 1 := le_trans
    (le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => hu.1 i))) hu.2
  have hx (i : Fin (n-1)) : u.1 i ≤ 1 :=
    (Finset.single_le_sum (f := u.1) (fun j _ => hu.1 j) (Finset.mem_univ i)).trans h1
  have hw (p : Pair n) : |u.2 p| ≤ 1 := by
    have ht : u.2 p ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun i => u.2 i ^ 2)
      (fun j _ => sq_nonneg (u.2 j)) (Finset.mem_univ p)).trans h2
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  exact ⟨⟨fun i => (neg_nonpos.mpr zero_le_one).trans (hu.1 i), fun p => (abs_le.mp (hw p)).1⟩,
    ⟨hx, fun p => (abs_le.mp (hw p)).2⟩⟩

theorem domain_pos (n : ℕ) : 0 < volume (domain n) := by
  let D := {u : Input n | (∀ i, 0 < u.1 i) ∧ energy u < 1}
  have ho : IsOpen D := by
    have h : IsOpen {u : Input n | ∀ i, 0 < u.1 i} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite (fun _ => isOpen_lt continuous_const (by fun_prop))
    exact h.inter (isOpen_lt energy_continuous continuous_const)
  have hn : D.Nonempty := by
    refine ⟨((fun _ => 1/((↑(n-1 : ℕ) : ℝ) + 1)), fun _ => 0), fun _ => by
      dsimp
      positivity, ?_⟩
    simp only [energy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sq, mul_zero, add_zero, ← mul_div_assoc, mul_one]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hs : D ⊆ domain n := fun _ hu => ⟨fun i => (hu.1 i).le, hu.2.le⟩
  exact (ho.measure_pos volume hn).trans_le (measure_mono hs)

/-- The ordinary cosine and length law from the fixed-domain density.
The normalization on the right is by the full volume of the domain. -/
theorem joint (n : ℕ) (f : Output n → ℝ) (hf : Continuous f)
    {K : ℝ} (hk : ∀ x, |f x| ≤ K) :
    Tendsto (fun h => (∫ u in domain n, weight h u.2 * f (observation h u)) /
      (∫ u in domain n, weight h u.2)) (𝓝[>] 0)
      (𝓝 ((∫ u in domain n, f ((u.1, 1 - energy u), u.2)) / volume.real (domain n))) := by
  have : IsFiniteMeasure (volume.restrict (domain n)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (domain_compact n).measure_lt_top⟩
  have : NeZero (volume.restrict (domain n)) := by
    constructor
    intro he
    have hh := Measure.restrict_apply_univ (μ := volume) (s := domain n)
    rw [he, Measure.coe_zero, Pi.zero_apply] at hh
    exact (domain_pos n).ne hh
  simpa only [observation_zero, Measure.real, Measure.restrict_apply_univ] using
    normalized (ae_restrict_mem (μ := volume) (domain_closed n).measurableSet) f hf hk

end

end GrossCrossings.Directional.WindowAngle
