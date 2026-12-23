import GrossCrossings.Directional.SignFiberDyadicTransfer

/-!
# A relative Haar cutoff for the signed disk tail

In the cusp the measure in shortest-length coordinates is 6s/π ds.
Keep the shear, translation and all signed input coordinates fixed and
replace s by Ls, where L ≥ 2 and Ls ≤ u. A hit still hits after
rerounding the horizontal coordinate. This transports the whole event
into the disk tail at lengths at most u, with a factor L² in mass.

The only probabilistic hypothesis is a product disintegration in the
cusp, for arbitrary measurable subsets of length and marks. The law of
the marks may include dependencies among all labels. No independence
of the hits, nor any asymptotic for a rare event, enters this estimate.
-/

namespace GrossCrossings.Directional.SignFiberDyadicCut

open MeasureTheory Set Filter Topology Real SignFiberExperiment SignFiberMetric
  SignFiberDyadicTransfer SignFiberStationary
open scoped Classical

noncomputable section

variable {s u L β a b : ℝ} {m n : ℕ}

/-- Keep the vertical translate and reround horizontally. This argument
uses only the old hit and works also on a closed disk boundary. -/
theorem stretch_hit (hs : 0 < s) (hL : 2 ≤ L) (h : L * s ≤ u)
    (hp : Hit s β a b u) : Hit (L * s) β a b u := by
  obtain ⟨i, j, hij⟩ := hp
  have hL₀ : 0 < L := by linarith
  have hp₀ := mul_pos hL₀ hs
  have hu := hp₀.trans_le h
  rw [length, sqrt_le_iff] at hij
  have hv : |(b - j) / s| ≤ u := by
    rw [← sq_le_sq₀ (abs_nonneg _) hu.le, sq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hij.2
  have hv' : |(b - j) / (L * s)| ≤ u / 2 := by
    rw [show (b - j) / (L * s) = (b - j) / s / L by field_simp, abs_div, abs_of_pos hL₀]
    exact (div_le_div_of_nonneg_right hv hL₀.le).trans
      (div_le_div_of_nonneg_left hu.le (by norm_num) hL)
  let k : ℤ := round (a + β * (b - j))
  refine ⟨k, j, ?_⟩
  have hx : |L * s * (a - k + β * (b - j))| ≤ u / 2 := by
    rw [abs_mul, abs_of_pos hp₀, sub_add_eq_add_sub]
    exact (mul_le_mul_of_nonneg_left (abs_sub_round _) hp₀.le).trans (by linarith)
  rw [length, sqrt_le_iff]
  have h1 := (sq_le_sq₀ (abs_nonneg _) (half_pos hu).le).mpr hv'
  have h2 := (sq_le_sq₀ (abs_nonneg _) (half_pos hu).le).mpr hx
  rw [sq_abs] at h1 h2
  exact ⟨hu.le, by nlinarith [sq_nonneg u]⟩

/-- All the coordinates except s. They are held fixed in the comparison. -/
abbrev Marks (m : ℕ) := ℝ × ℝ × ℝ × (Fin (m+1) → ℝ) × (Fin (m+1) → ℝ)

def mark {Ω : Type*} [MeasurableSpace Ω] (E : Sample Ω m) (ω : Ω) : Marks m :=
  (E.β ω, E.t₁ ω, E.t₂ ω, (fun i => E.a i ω), (fun i => E.b i ω))

def first (σ : Row m) (z : Marks m) : ℝ :=
  z.2.1 + signed σ (fun i y => y.2.2.2.1 i) z

def second (σ : Row m) (z : Marks m) : ℝ :=
  z.2.2.1 + signed σ (fun i y => y.2.2.2.2 i) z

def count (u : ℝ) (w : ℝ × Marks m) : ℕ :=
  ((labels m).filter (fun σ => Hit w.1 w.2.1 (first σ w.2) (second σ w.2) u)).card

theorem count_eq {Ω : Type*} [MeasurableSpace Ω] (E : Sample Ω m) (ω : Ω) :
    count E.u (E.s ω, mark E ω) = Y E ω := rfl

theorem count_stretch (hs : 0 < s) (hL : 2 ≤ L) (h : L * s ≤ u) (z : Marks m) :
    count u (s, z) ≤ count u (L * s, z) := by
  apply Finset.card_le_card
  intro σ hσ
  obtain ⟨hl, hp⟩ := Finset.mem_filter.mp hσ
  exact Finset.mem_filter.mpr ⟨hl, stretch_hit hs hL h hp⟩

theorem count_measurable (m : ℕ) (u : ℝ) :
    Measurable (count (m := m) u) := by
  unfold count
  simp only [Finset.card_filter]
  apply Finset.measurable_fun_sum
  intro σ _
  refine Measurable.ite ?_ measurable_const measurable_const
  have ha : Measurable (first σ) :=
    measurable_snd.fst.add (signed_measurable σ
      (fun i => (measurable_pi_apply i).comp measurable_snd.snd.snd.fst))
  have hb : Measurable (second σ) :=
    measurable_snd.snd.fst.add (signed_measurable σ
      (fun i => (measurable_pi_apply i).comp measurable_snd.snd.snd.snd))
  unfold Hit
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  have hx : Measurable (fun w : ℝ × Marks m => first σ w.2 - (i : ℝ)) :=
    (ha.comp measurable_snd).sub measurable_const
  have hy : Measurable (fun w : ℝ × Marks m => second σ w.2 - (j : ℝ)) :=
    (hb.comp measurable_snd).sub measurable_const
  have h1 := (measurable_fst.mul (hx.add (measurable_snd.fst.mul hy))).pow_const 2
  have h2 := (hy.div measurable_fst).pow_const 2
  exact measurableSet_le (h1.add h2).sqrt measurable_const

variable {η : Measure (Marks m)} [IsProbabilityMeasure η]

/-- Measure of a slice in fixed coordinates. -/
def slice (η : Measure (Marks m)) (A : Set (ℝ × Marks m)) (s : ℝ) : ℝ :=
  η.real {z | (s, z) ∈ A}

theorem slice_measurable {A : Set (ℝ × Marks m)} (hA : MeasurableSet A) :
    Measurable (slice η A) := by
  let f : ℝ × Marks m → ℝ := A.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hA
  have he : slice η A = (fun s => ∫ z, f (s, z) ∂η) := by
    funext s
    have hs : MeasurableSet {z | (s, z) ∈ A} :=
      (measurable_const.prodMk measurable_id) hA
    change η.real {z | (s, z) ∈ A} = ∫ z, ({z | (s, z) ∈ A} : Set (Marks m)).indicator
      (fun _ => (1 : ℝ)) z ∂η
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  rw [he]
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := η)).measurable

def density (η : Measure (Marks m)) (A : Set (ℝ × Marks m)) (s : ℝ) : ℝ :=
  6 * s / π * slice η A s

theorem interval_density {A : Set (ℝ × Marks m)} (hA : MeasurableSet A)
    {r k : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k) :
    IntervalIntegrable (fun s => density η A (k * s)) volume 0 r := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
  have hm : Measurable (density η A) :=
    ((measurable_const.mul measurable_id).div_const π).mul (slice_measurable hA)
  have hi : IntegrableOn (fun _ => 6 * (k * r) / π) (Ioc (0 : ℝ) r) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  refine Integrable.mono' hi
    (hm.comp (measurable_const.mul measurable_id)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hp : 0 ≤ 6 * (k * x) / π := by
    have := hx.1
    positivity
  have hn : 0 ≤ slice η A (k * x) := measureReal_nonneg
  rw [Real.norm_eq_abs, density, abs_of_nonneg (mul_nonneg hp hn)]
  exact (mul_le_of_le_one_right hp measureReal_le_one).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hx.2 hk) (by norm_num)) pi_pos.le)

/-- The gain L² combines the linear density and the Jacobian. -/
theorem expand_mass {A : Set (ℝ × Marks m)} (hA : MeasurableSet A)
    (hu : 0 < u) (hL : 0 < L)
    (h : ∀ s ∈ Ioc (0 : ℝ) (u / L), ∀ z, (s, z) ∈ A → (L * s, z) ∈ A) :
    L ^ 2 * (∫ s in (0 : ℝ)..(u / L), density η A s) ≤
      ∫ s in (0 : ℝ)..u, density η A s := by
  have hq := (div_pos hu hL).le
  have hbase : IntervalIntegrable (density η A) volume 0 (u / L) := by
    simpa using interval_density (η := η) hA hq (show (0 : ℝ) ≤ 1 by norm_num)
  have hi := interval_density (η := η) hA hq hL.le
  have hcomp : (∫ s in (0 : ℝ)..(u / L), L * density η A s) ≤
      ∫ s in (0 : ℝ)..(u / L), density η A (L * s) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hq (hbase.const_mul L) hi ?_
    intro x hx
    have hh : slice η A x ≤ slice η A (L * x) :=
      measureReal_mono (fun z hz => h x ⟨hx.1, hx.2.le⟩ z hz)
    have hx' := hx.1
    unfold density
    rw [← mul_assoc, show L * (6 * x / π) = 6 * (L * x) / π by ring]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (density η A) hL.ne',
    mul_zero, mul_div_cancel₀ _ hL.ne', smul_eq_mul,
    inv_mul_eq_div, le_div_iff₀ hL] at hcomp
  calc
    _ = L * (∫ s in (0 : ℝ)..(u / L), density η A s) * L := by ring
    _ ≤ _ := hcomp

variable {Ω : Type*} [MeasurableSpace Ω] {E : Sample Ω m} {ν : Measure Ω}
  [IsProbabilityMeasure ν] {S : Set ℝ} {c : ℝ}

/-- Product disintegration restricted to the width-one cusp. No assumptions
are made on the mark law at lengths greater than one. -/
def Cusp (ν : Measure Ω) (E : Sample Ω m) (η : Measure (Marks m)) : Prop :=
  ∀ (A : Set (ℝ × Marks m)), MeasurableSet A → ∀ r ∈ Ioc (0 : ℝ) 1,
    ν.real {ω | (E.s ω, mark E ω) ∈ A ∧ E.s ω ≤ r} =
      ∫ s in (0 : ℝ)..r, density η A s

omit [IsProbabilityMeasure ν] in
/-- A finite, threshold-uniform comparison between the very short part
of the event and its part in the full cusp up to the disk radius. -/
theorem cusp_gain (h : Cusp ν E η) (n : ℕ) (hu : E.u ≤ 1) (hL : 2 ≤ L) :
    L ^ 2 * ν.real (hits E n univ ∩ {x | E.s x ≤ E.u / L}) ≤
      ν.real (hits E n univ ∩ {x | E.s x ≤ E.u}) := by
  let A : Set (ℝ × Marks m) := {w | n ≤ count E.u w}
  have hA : MeasurableSet A := count_measurable m E.u measurableSet_Ici
  have he (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      ν.real (hits E n univ ∩ {x | E.s x ≤ r}) = ∫ s in (0 : ℝ)..r, density η A s := by
    rw [← h A hA r hr]
    simp only [hits, A, mem_univ, and_true]
    rfl
  have hp : 0 < L := by linarith
  rw [he (E.u / L) ⟨div_pos E.hu hp, (div_le_one hp).mpr (by linarith)⟩, he E.u ⟨E.hu, hu⟩]
  refine expand_mass hA E.hu hp ?_
  intro s hs z hz
  exact le_trans hz (count_stretch hs.1 hL ((le_div_iff₀' hp).mp hs.2) z)

/-- A lower test with any additional shortest-length cut loses at most
L⁻² times the full tail. It need not be compared to the unconditional
mass of the excluded cusp. -/
theorem lost_bound (h : Cusp ν E η) (hu : E.u ≤ 1) (hL : 2 ≤ L)
    (hc : c ≤ E.u / L) (n : ℕ) (S : Set ℝ) :
    lost ν (cut E c) E n S ≤ ν.real (hits E n univ) / L ^ 2 := by
  have hp : 0 < L := by linarith
  rw [le_div_iff₀' (pow_pos hp 2)]
  have hsub : hits E n S ∩ (cut E c)ᶜ ⊆ hits E n univ ∩ {x | E.s x ≤ E.u / L} := by
    rintro x ⟨hx, hc'⟩
    have hxc : ¬c ≤ E.s x := hc'
    exact ⟨⟨hx.1, mem_univ _⟩, (lt_of_not_ge hxc).le.trans hc⟩
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg L)).trans
    ((cusp_gain h n hu hL).trans (measureReal_mono inter_subset_left))

open SignFiberSmooth

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure η] in
/-- The radius is independent of the product decomposition. -/
theorem Cusp.scaled (h : Cusp ν E η) (J : Sample Ω m) (v : ℝ) :
    Cusp ν (SignFiberSmooth.scaled J E v) η := h

section Levels

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
  {H : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (H i)]
  {k N : ℕ → ℕ} {S' : ℕ → Set ℝ}
  {J F : ∀ i, Sample (X i) (k i)} {W : ∀ i, Measure (Marks (k i))}
  [∀ i, IsProbabilityMeasure (W i)]
  {B t c' e D : ℕ → ℝ} {v : ℝ}

/-- The cost input of `SignFiberDyadicTransfer.simultaneous`. The full
contracted Haar tail divided by the prediction need only tend to a finite
limit. D can be the label count, independently of how small B is. -/
theorem cost_of_stretch
    (hB : ∀ᶠ i in atTop, 0 < B i)
    (hD : Tendsto D atTop atTop)
    (h : ∀ᶠ i in atTop, Cusp (H i) (F i) (W i))
    (hu : ∀ᶠ i in atTop, (scaled (J i) (F i) (-t i)).u ≤ 1)
    (hc : ∀ᶠ i in atTop, c' i ≤ (scaled (J i) (F i) (-t i)).u / D i)
    (hp : Tendsto (fun i => reference H J F N (fun _ => univ) i (-t i) / B i)
      atTop (𝓝 v))
    (he : Tendsto (fun i => e i / B i) atTop (𝓝 0)) :
    Tendsto (fun i =>
      (lost (H i) (cut (F i) (c' i)) (scaled (J i) (F i) (-t i)) (N i) (S' i) +
        e i) / B i) atTop (𝓝 0) := by
  have hs : Tendsto (fun i =>
      lost (H i) (cut (F i) (c' i)) (scaled (J i) (F i) (-t i)) (N i) (S' i) /
        B i) atTop (𝓝 0) := by
    have hpow : Tendsto (fun i => D i ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hD
    refine squeeze_zero' ?_ ?_ (hp.div_atTop hpow)
    · filter_upwards [hB] with i hi
      exact div_nonneg measureReal_nonneg hi.le
    · filter_upwards [h, hu, hc, hB, hD.eventually (eventually_ge_atTop 2)]
        with i hi hui hci hBi hDi
      have Hb := lost_bound (hi.scaled (J i) (-t i)) hui hDi hci (N i) (S' i)
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right Hb hBi.le
  simpa only [add_div, zero_add] using hs.add he

end Levels

/-- Thus the height cutoff M⁴ is enough throughout the moving window:
choose L = M, so the relative loss is at most M⁻². -/
theorem fourth_window {M x : ℝ} (hM : 8 ≤ M) (hx : x ∈ Icc (1/2 : ℝ) 2)
    (hu : 0 < u) (hu₂ : u ^ 2 = x / (π * M)) :
    u ≤ 1 ∧ 1 / M ^ 2 ≤ u / M := by
  have hm : 0 < M := by linarith
  have hp : 0 < π * M := mul_pos pi_pos hm
  have hmin : 1 / M ≤ u := by
    rw [← sq_le_sq₀ (by positivity) hu.le, hu₂, div_pow, one_pow, div_le_div_iff₀
      (by positivity) hp]
    have h : π ≤ x * M := by nlinarith [pi_lt_four, hx.1]
    simpa only [one_mul, mul_assoc, sq] using mul_le_mul_of_nonneg_right h hm.le
  constructor
  · rw [← sq_le_sq₀ hu.le zero_le_one, hu₂, one_pow, div_le_one hp]
    nlinarith [pi_gt_three, hx.2]
  · calc
      _ = 1 / M / M := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hmin hm.le

theorem fourth_lost {M x : ℝ} (h : Cusp ν E η)
    (hM : 8 ≤ M) (hx : x ∈ Icc (1/2 : ℝ) 2)
    (hu₂ : E.u ^ 2 = x / (π * M)) (n : ℕ) (S : Set ℝ) :
    lost ν (cut E (1 / M ^ 2)) E n S ≤ ν.real (hits E n univ) / M ^ 2 := by
  obtain ⟨hu, hc⟩ := fourth_window hM hx E.hu hu₂
  exact lost_bound h hu (by linarith : 2 ≤ M) hc n S

section Final

variable {X G : ℕ → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (G i)]
    {P H : ∀ i, Measure (X i)} {T : ∀ i, Measure (G i)}
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (H i)]
    [∀ i, IsProbabilityMeasure (T i)]
    {A : ∀ i, Family (H i) (T i)} {k N : ℕ → ℕ}
    {J F : ∀ i, Sample (X i) (k i)} {R : ∀ i, Set (X i)}
    {W : ∀ i, Measure (Marks (k i))} [∀ i, IsProbabilityMeasure (W i)]
    {M t d e e₀ δ B ε : ℕ → ℝ}

/-- In the total-tail transfer, the height cutoff M⁴ works even when
M⁻⁴ is much larger than B. Only the smoothed hit-test discrepancy e
needs to be small compared with B. The mass error δ merely tends to zero. -/
theorem simultaneous_fourth
    (h : ∀ᶠ i in atTop, Certificate (P i) (H i) (A i) (J i) (F i) (R i) univ
      (N i) (t i) (1 / M i ^ 2) (d i) (e i) (e₀ i) (δ i))
    (hC : ∀ᶠ i in atTop, Cusp (H i) (F i) (W i))
    (hM : Tendsto M atTop atTop)
    (hr : ∀ᶠ i in atTop, (J i).u ^ 2 = 1 / (π * M i))
    (hB : ∀ᶠ i in atTop, 0 < B i) (ht : Tendsto t atTop (𝓝 0))
    (hm : Tendsto δ atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hw : ∀ᶠ i in atTop, ∀ x ∈ Icc (1/2 : ℝ) 2,
      |reference H J F N (fun _ => univ) i (log x / 2) / B i - x ^ 2| ≤ ε i)
    (he : Tendsto (fun i => e i / B i) atTop (𝓝 0)) :
    Tendsto (fun i => (SignFiberTransfer.retained (P i) (R i)).real (hits (J i) (N i) univ) / B i)
      atTop (𝓝 1) := by
  have ht' : Tendsto (fun i => -t i) atTop (𝓝 0) := by simpa using ht.neg
  have hw' : ∀ᶠ i in atTop, ∀ x ∈ Icc (1/2 : ℝ) 2,
      |reference H J F N (fun _ => univ) i (log x / 2) / B i - x ^ 2 * 1| ≤ ε i := by
    simpa using hw
  have hlo := apply_window hε ht' hw'
  have hcut : ∀ᶠ i in atTop, (scaled (J i) (F i) (-t i)).u ≤ 1 ∧
      1 / M i ^ 2 ≤ (scaled (J i) (F i) (-t i)).u / M i := by
    filter_upwards [moved_window ht', hM.eventually (eventually_ge_atTop 8), hr]
      with i hx hMi hri
    apply fourth_window hMi hx (scaled (J i) (F i) (-t i)).hu
    change (exp (-t i) * (J i).u) ^ 2 = _
    rw [mul_pow, hri, two_mul, exp_add, sq, ← mul_div_assoc, mul_one]
  refine simultaneous (S' := fun _ => univ) h (fun _ => MeasurableSet.univ)
    (fun _ => isLowerSet_univ) hB ht hm hlo (apply_window hε ht hw') ?_
  exact cost_of_stretch hB hM hC (hcut.mono (fun _ hi => hi.1))
    (hcut.mono (fun _ hi => hi.2)) (moved_limit ht' hlo) he

end Final

end
end GrossCrossings.Directional.SignFiberDyadicCut
