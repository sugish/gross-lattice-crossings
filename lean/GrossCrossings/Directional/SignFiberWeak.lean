import GrossCrossings.Directional.SignFiberCDF
import GrossCrossings.Directional.SignFiberShape
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UniformSpace.Compact

/-!
# Weak convergence of the biased shortest length, including escape of mass

Use the continuous-test formulation on [0,∞]. A test has a finite limit
at infinity, and the limiting functional evaluates that limit with weight
1 - q. Every finite cutoff has weight q times the geometric profile.
-/

namespace GrossCrossings.Directional.SignFiberWeak

open MeasureTheory Real Set Topology Filter SignFiberClipped SignFiberProfile SignFiberCDF
noncomputable section

variable {μ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μ n)] {q : ℝ}

/-- Convergence at every finite cutoff in the nonnegative half-line. -/
def FiniteCDF (μ : ℕ → Measure ℝ) (q : ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → Tendsto (fun n => (μ n).real (Iic a)) atTop (𝓝 (q * F a))

private def part (f : ℝ → ℝ) : ℝ :=
  ∫ z in Ioc (0 : ℝ) 2, f z * density z

private structure Good (μ : ℕ → Measure ℝ) (q : ℝ) (f : ℝ → ℝ) (b : ℝ) : Prop where
  integrable : ∀ n, Integrable f (μ n)
  weighted : IntegrableOn (fun z => f z * density z) (Ioc (0 : ℝ) 2)
  limit : Tendsto (fun n => ∫ z, f z ∂μ n) atTop (𝓝 ((1 - q) * b + q * part f))

private theorem density_int :
    IntegrableOn density (Ioc (0 : ℝ) 2) :=
  ((show Continuous density by unfold density; fun_prop).continuousOn.integrableOn_Icc).mono_set
    Ioc_subset_Icc_self

private theorem density_mass :
    (∫ z in Ioc (0 : ℝ) 2, density z) = 1 := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), integral_density]

private theorem good_const (b : ℝ) : Good μ q (fun _ => b) b := by
  refine ⟨fun _ => integrable_const b, density_int.const_mul b, ?_⟩
  have he : (1 - q) * b + q * part (fun _ => b) = b := by
    unfold part
    rw [MeasureTheory.integral_const_mul, density_mass]
    ring
  simp only [he, integral_const, probReal_univ, one_smul]
  exact tendsto_const_nhds

omit [∀ n, IsProbabilityMeasure (μ n)] in
private theorem good_add {f g : ℝ → ℝ} {b d : ℝ}
    (hf : Good μ q f b) (hg : Good μ q g d) : Good μ q (fun z => f z + g z) (b + d) := by
  refine ⟨fun n => (hf.integrable n).add (hg.integrable n), ?_, ?_⟩
  · simp only [add_mul]
    exact hf.weighted.add hg.weighted
  · have h (n : ℕ) : (∫ z, f z + g z ∂μ n) = (∫ z, f z ∂μ n) + ∫ z, g z ∂μ n :=
      integral_add (hf.integrable n) (hg.integrable n)
    have e : part (fun z => f z + g z) = part f + part g := by
      unfold part
      simp only [add_mul]
      exact integral_add hf.weighted hg.weighted
    simp only [h, e, mul_add]
    rw [show (1 - q) * b + (1 - q) * d + (q * part f + q * part g) =
      (1 - q) * b + q * part f + ((1 - q) * d + q * part g) by ring]
    exact hf.limit.add hg.limit

private theorem good_cut (hc : FiniteCDF μ q) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Good μ q ((Iic a).indicator (fun _ => b)) 0 := by
  have hmul : (fun z => (Iic a).indicator (fun _ => b) z * density z) =
      (Iic a).indicator (fun z => b * density z) := by
    funext z
    by_cases hz : z ∈ Iic a <;> simp [hz]
  refine ⟨fun _ => (integrable_const b).indicator measurableSet_Iic, ?_, ?_⟩
  · rw [hmul]
    exact Integrable.indicator (density_int.const_mul b) measurableSet_Iic
  · have hF : F (min 2 a) = F a := by
      rcases le_total a 2 with h | h
      · rw [min_eq_right h]
      · rw [min_eq_left h, F_of_two_le h, F_of_two_le le_rfl]
    have hp : part ((Iic a).indicator (fun _ => b)) = b * F a := by
      unfold part
      rw [hmul, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
        MeasureTheory.integral_const_mul,
        ← intervalIntegral.integral_of_le (le_min (by norm_num : (0 : ℝ) ≤ 2) ha),
        ← F_eq_integral (le_min (by norm_num : (0 : ℝ) ≤ 2) ha), hF]
    simp only [hp, integral_indicator_const b measurableSet_Iic, smul_eq_mul, mul_zero, zero_add]
    rw [show q * (b * F a) = q * F a * b by ring]
    exact (hc a ha).mul_const b

/-- Right-endpoint values on each interval, then a constant tail. -/
private def grid (f : ℝ → ℝ) (h : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => f 0
  | n + 1 => fun x =>
    let b := f (((n : ℝ) + 1) * h) - f (n * h)
    grid f h n x + b + (Iic (n * h)).indicator (fun _ => -b) x

private theorem good_grid (hc : FiniteCDF μ q) (f : ℝ → ℝ) {h : ℝ} (hh : 0 ≤ h)
    (n : ℕ) : Good μ q (grid f h n) (f (n * h)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, grid]
    exact good_const (f 0)
  | succ n ih =>
    let b := f (((n : ℝ) + 1) * h) - f (n * h)
    have hstep := good_add (good_add ih (good_const b))
      (good_cut hc (a := n * h) (by positivity) (-b))
    have e : f (n * h) + b + 0 = f (((n : ℝ) + 1) * h) := by unfold b; ring
    rw [e] at hstep
    rw [Nat.cast_succ]
    exact hstep

private theorem grid_tail (f : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ)
    {x : ℝ} (hx : n * h ≤ x) : grid f h n x = f (n * h) := by
  induction n with
  | zero => simp [grid]
  | succ n ih =>
    rw [Nat.cast_succ] at hx
    have he : x ∉ Iic (n * h) := by change ¬ x ≤ n * h; linarith
    simp only [grid, Nat.cast_succ, indicator_of_notMem he, ih (by linarith)]
    ring

private theorem grid_value (f : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ n * h) :
    ∃ y, x ≤ y ∧ y ≤ n * h ∧ y - x ≤ h ∧ grid f h n x = f y := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hx' ⊢
    exact ⟨0, hx', le_rfl, by linarith, rfl⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hx' ⊢
    by_cases hle : x ≤ n * h
    · obtain ⟨y, hxy, hy, hd, hv⟩ := ih hle
      refine ⟨y, hxy, by linarith, hd, ?_⟩
      simp only [grid, indicator_of_mem (show x ∈ Iic (n * h) from hle), hv]
      ring
    · refine ⟨((n : ℝ) + 1) * h, hx', le_rfl, by linarith, ?_⟩
      simp only [grid, indicator_of_notMem (show x ∉ Iic (n * h) from hle),
        grid_tail f hh n (le_of_not_ge hle)]
      ring

private theorem approx (hc : FiniteCDF μ q) {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {b : ℝ} (hb : Tendsto f atTop (𝓝 b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g d, Good μ q g d ∧ (∀ x : ℝ, 0 ≤ x → |f x - g x| ≤ ε) ∧ |d - b| ≤ ε := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hb (ε / 2) (half_pos hε))
  let A := max 1 R
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hf.mono (show Icc 0 A ⊆ Ici 0 from Icc_subset_Ici_self))) ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (A / δ)
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
  let h := A / n
  have hh : 0 < h := by unfold h; positivity
  have hsmall : h < δ := (div_lt_iff₀ hn').mpr (by linarith [(div_lt_iff₀ hδ).mp hn])
  have he : (n : ℝ) * h = A := by unfold h; field_simp
  have htail : dist (f (n * h)) b < ε / 2 := hR _ (he.symm ▸ le_max_right 1 R)
  refine ⟨grid f h n, f (n * h), good_grid hc f hh.le n, ?_, ?_⟩
  · intro x hx
    rcases le_total x (n * h) with hle | hge
    · obtain ⟨y, hxy, hy, hy', hv⟩ := grid_value f hh n hx hle
      have hya : y ≤ A := hy.trans_eq he
      have hdist : dist x y < δ := by
        rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)]
        exact hy'.trans_lt hsmall
      rw [hv, ← Real.dist_eq]
      exact (hd x ⟨hx, hxy.trans hya⟩ y ⟨hx.trans hxy, hya⟩ hdist).le
    · have hxe : R ≤ x := (le_max_right (1 : ℝ) R).trans (he.ge.trans hge)
      rw [grid_tail f hh n hge, ← Real.dist_eq]
      have ht := dist_triangle (f x) b (f (n * h))
      rw [dist_comm b] at ht
      linarith [hR x hxe]
  · rw [← Real.dist_eq]
    linarith

private theorem part_close {f g : ℝ → ℝ} {ε : ℝ}
    (hf : ContinuousOn f (Ici 0))
    (hg : IntegrableOn (fun z => g z * density z) (Ioc (0 : ℝ) 2))
    (hfg : ∀ x : ℝ, 0 ≤ x → |f x - g x| ≤ ε) :
    |part f - part g| ≤ ε := by
  have hi : IntegrableOn (fun z => f z * density z) (Ioc (0 : ℝ) 2) :=
    ((hf.mul ((show Continuous density by unfold density; fun_prop).continuousOn)).mono
      (show Icc (0 : ℝ) 2 ⊆ Ici 0 from Icc_subset_Ici_self)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  unfold part
  rw [← integral_sub hi hg, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (density_int.const_mul ε) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 2))]
      with x hx
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (density_nonneg x)]
    exact mul_le_mul_of_nonneg_right (hfg x hx.1.le) (density_nonneg x)
  · rw [MeasureTheory.integral_const_mul, density_mass, mul_one]

private theorem integral_close {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hs : ∀ᵐ x ∂ν, 0 ≤ x) {f g : ℝ → ℝ} {ε : ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : Integrable g ν)
    (hfg : ∀ x : ℝ, 0 ≤ x → |f x - g x| ≤ ε) :
    |(∫ x, f x ∂ν) - ∫ x, g x ∂ν| ≤ ε := by
  have hm : AEStronglyMeasurable f ν := by
    have hf' := hf.aestronglyMeasurable (μ := ν) measurableSet_Ici
    rwa [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂ν, x ∈ Ici 0 from hs)] at hf'
  have hi : Integrable f ν := by
    refine ((integrable_const ε).add hg.norm).mono' hm ?_
    filter_upwards [hs] with x hx
    exact (norm_le_norm_sub_add (f x) (g x)).trans
      (add_le_add_left (by simpa [Real.norm_eq_abs] using hfg x hx) _)
  rw [← integral_sub hi hg, ← Real.norm_eq_abs]
  have hb : ∀ᵐ x ∂ν, ‖f x - g x‖ ≤ ε := by
    filter_upwards [hs] with x hx
    simpa [Real.norm_eq_abs] using hfg x hx
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hb

/-- Weak convergence on the compactified half-line in continuous-test form.
The mass at infinity is exactly the missing weight of the finite profile. -/
theorem weak_of_cdf (hs : ∀ n, ∀ᵐ x ∂μ n, 0 ≤ x) (hq : q ∈ Icc (0 : ℝ) 1)
    (hc : FiniteCDF μ q) {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {b : ℝ} (hb : Tendsto f atTop (𝓝 b)) :
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop
      (𝓝 ((1 - q) * b + q * ∫ z in (0 : ℝ)..2, f z * density z)) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  change Tendsto _ _ (𝓝 ((1 - q) * b + q * part f))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g, d, hg, hfg, hdb⟩ := approx hc hf hb (by positivity : 0 < ε / 4)
  have hp := part_close hf hg.weighted hfg
  have hl : |(1 - q) * d + q * part g - ((1 - q) * b + q * part f)| ≤ ε / 4 := by
    rw [abs_le] at hdb hp ⊢
    have h₁ := sub_nonneg.mpr hq.2
    constructor
    · linarith [mul_le_mul_of_nonneg_left hdb.1 h₁, mul_le_mul_of_nonneg_left hp.2 hq.1]
    · linarith [mul_le_mul_of_nonneg_left hdb.2 h₁, mul_le_mul_of_nonneg_left hp.1 hq.1]
  filter_upwards [Metric.tendsto_nhds.mp hg.limit (ε / 4) (by positivity)] with n hn
  have h₁ := integral_close (hs n) hf (hg.integrable n) hfg
  refine lt_of_le_of_lt (dist_triangle4 _ (∫ x, g x ∂μ n)
    ((1 - q) * d + q * part g) _) ?_
  simp only [Real.dist_eq] at hn ⊢
  linarith

/-- Equivalently, compactify z by z/(1+z). The atom is then at t = 1. -/
theorem compactified (hs : ∀ n, ∀ᵐ x ∂μ n, 0 ≤ x) (hq : q ∈ Icc (0 : ℝ) 1)
    (hc : FiniteCDF μ q) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun n => ∫ x, g (x / (1 + x)) ∂μ n) atTop
      (𝓝 ((1 - q) * g 1 + q * ∫ z in (0 : ℝ)..2, g (z / (1 + z)) * density z)) := by
  let u := fun x : ℝ => x / (1 + x)
  have hu : MapsTo u (Ici 0) (Icc 0 1) := by
    intro x hx
    have h : 0 ≤ x := hx
    exact ⟨div_nonneg h (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
  have hcont : ContinuousOn u (Ici 0) :=
    continuousOn_id.div (continuous_const.add continuous_id).continuousOn (by
      intro x hx
      have h : 0 ≤ x := hx
      exact ne_of_gt (by positivity))
  have ht : Tendsto u atTop (𝓝[Icc 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, (eventually_ge_atTop (0 : ℝ)).mono fun _ h => hu h⟩
    have hinv := (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id).const_div_atTop 1
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    simp only [id_eq, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    unfold u
    field_simp
    ring
  exact weak_of_cdf hs hq hc (hg.comp hcont hu)
    ((hg 1 (by norm_num : (1 : ℝ) ∈ Icc 0 1)).tendsto.comp ht)

open SignFiberShape

/-- The actual cutoff probabilities agree eventually with the normalized
restricted moments. Their error sequence can depend on the cutoff. -/
def MomentInput (μ : ℕ → Measure ℝ) (r : ℕ → ℕ) (T : ℕ → ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → ∃ B D ε : ℕ → ℝ, Estimates a r T B D ε ∧
    ∀ᶠ n in atTop, (μ n).real (Iic a) = B n / D n

variable {r : ℕ → ℕ} {T : ℕ → ℝ}

/-- Finite score, including zero. -/
theorem finite_score (hs : ∀ n, ∀ᵐ x ∂μ n, 0 ≤ x) (hm : MomentInput μ r T)
    {τ : ℝ} (ht : Tendsto T atTop (𝓝 τ)) {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {b : ℝ} (hb : Tendsto f atTop (𝓝 b)) :
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop
      (𝓝 ((1 - A * τ / (1 + A * τ)) * b +
        A * τ / (1 + A * τ) * ∫ z in (0 : ℝ)..2, f z * density z)) := by
  obtain ⟨_, _, _, h₀, _⟩ := hm 0 le_rfl
  have hτ := ge_of_tendsto ht h₀.nonneg
  have hA : 0 ≤ A * τ := mul_nonneg A_pos.le hτ
  refine weak_of_cdf hs (q := A * τ / (1 + A * τ))
    ⟨div_nonneg hA (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩ ?_ hf hb
  intro a ha
  obtain ⟨_, _, _, he, heq⟩ := hm a ha
  exact (finite_cdf ha he ht).congr' (heq.mono fun _ h => h.symm)

/-- Diverging score. All of the mass is in the continuous profile. -/
theorem infinite_score (hs : ∀ n, ∀ᵐ x ∂μ n, 0 ≤ x) (hm : MomentInput μ r T)
    (ht : Tendsto T atTop atTop) {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {b : ℝ} (hb : Tendsto f atTop (𝓝 b)) :
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop
      (𝓝 (∫ z in (0 : ℝ)..2, f z * density z)) := by
  have hc : FiniteCDF μ 1 := by
    intro a ha
    obtain ⟨_, _, _, he, heq⟩ := hm a ha
    rw [one_mul]
    exact (infinite_cdf ha he ht).congr' (heq.mono fun _ h => h.symm)
  simpa only [sub_self, zero_mul, zero_add, one_mul] using
    weak_of_cdf hs (show (1 : ℝ) ∈ Icc 0 1 by norm_num) hc hf hb

end
end GrossCrossings.Directional.SignFiberWeak
