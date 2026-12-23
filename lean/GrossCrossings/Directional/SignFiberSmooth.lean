import GrossCrossings.Directional.SignFiberExperiment

/-!
# Smoothing a signed disk experiment and its shortest-length cutoff

Sections 6 and 7 of `poisson-fiber-law.md`. Work in basis coordinates.
A change of coordinates can reindex the integer translates. It must
carry the nonzero lattice and each labelled coset to their counterparts.
The only metric input is a two-sided distortion bound on lengths.

Both comparisons are pointwise. The last result integrates them on a
common sample space, which can include a random smoothing parameter.
The level estimate comparing arithmetic and Haar averages is separate.
-/

namespace GrossCrossings.Directional.SignFiberSmooth

open SignFiberExperiment SignFiberGridMoment Real MeasureTheory
open scoped Classical

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
variable {E F : Sample Ω m} {ω : Ω} {τ : ℝ}

/-- Length of a vector written in the sample's basis. -/
def len (E : Sample Ω m) (ω : Ω) (v : ℝ × ℝ) : ℝ :=
  SignFiberMetric.length (E.s ω) (E.β ω) v.1 v.2

def lattice (v : ℝ × ℝ) : Prop :=
  ∃ i j : ℤ, (i ≠ 0 ∨ j ≠ 0) ∧ ((i : ℝ), (j : ℝ)) = v

/-- The entire coset for a fixed sign label, with the common translation. -/
def coset (E : Sample Ω m) (ω : Ω) (σ : Row m) (v : ℝ × ℝ) : Prop :=
  ∃ i j : ℤ, (E.t₁ ω + signed σ E.a ω - i, E.t₂ ω + signed σ E.b ω - j) = v

/-- A single change of coordinates, allowing a different reduced basis.
Only the labels counted by the experiment need to be transported. -/
structure Distortion (E F : Sample Ω m) (ω : Ω) (τ : ℝ)
    (f : (ℝ × ℝ) ≃ (ℝ × ℝ)) : Prop where
  vectors : ∀ v, lattice v ↔ lattice (f v)
  labels : ∀ σ ∈ SignFiberExperiment.labels m, ∀ v, coset E ω σ v ↔ coset F ω σ (f v)
  lower : ∀ v, exp (-τ) * len E ω v ≤ len F ω (f v)
  upper : ∀ v, len F ω (f v) ≤ exp τ * len E ω v

variable {f : (ℝ × ℝ) ≃ (ℝ × ℝ)}

/-- Retest the second sample at the first sample's radius times exp(t). -/
def scaled (E F : Sample Ω m) (t : ℝ) : Sample Ω m :=
  { F with u := exp t * E.u, hu := mul_pos (exp_pos _) E.hu }

/-- In the paper's threshold convention the multiplier is exp(2t). -/
theorem scaled_radius (F : Sample Ω m) (t : ℝ) {x : ℝ}
    (hx : E.u ^ 2 = x / (π * 2 ^ m)) :
    (scaled E F t).u = √(exp (2 * t) * x / (π * 2 ^ m)) := by
  rw [← Real.sqrt_sq (scaled E F t).hu.le]
  change √((exp t * E.u) ^ 2) = _
  rw [mul_pow, hx, two_mul, exp_add, sq, mul_div_assoc]

theorem inverse_distortion (h : Distortion E F ω τ f) :
    Distortion F E ω τ f.symm := by
  constructor
  · intro v
    simpa using (h.vectors (f.symm v)).symm
  · intro σ hσ v
    simpa using (h.labels σ hσ (f.symm v)).symm
  · intro v
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    simpa using h.upper (f.symm v)
  · intro v
    have hp := h.lower (f.symm v)
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), Equiv.apply_symm_apply] at hp
    exact hp

/-- The shortest length comparison uses a genuine nonzero vector, even
when the new basis has a different choice of shortest direction. -/
theorem shortest_le (h : Distortion E F ω τ f) :
    F.s ω ≤ exp τ * E.s ω := by
  obtain ⟨i, j, hij, hlen⟩ := (shortest E ω).1
  let v : ℝ × ℝ := (i, j)
  have he : len E ω v = E.s ω := hlen
  have hf := (h.vectors v).mp ⟨i, j, hij, rfl⟩
  obtain ⟨k, l, hkl, hvec⟩ := hf
  refine le_trans ((shortest F ω).2 (show len F ω (f v) ∈
    SignFiberMetric.lengths (F.s ω) (F.β ω) from ⟨k, l, hkl, ?_⟩)) ?_
  · rw [← hvec]
    rfl
  · simpa only [he] using h.upper v

theorem pass_le (h : Distortion E F ω τ f) (hu : exp τ * E.u ≤ F.u)
    {σ : Row m} (hσ : σ ∈ labels m) (hp : pass E σ ω) : pass F σ ω := by
  obtain ⟨i, j, hij⟩ := hp
  let v : ℝ × ℝ := (E.t₁ ω + signed σ E.a ω - i, E.t₂ ω + signed σ E.b ω - j)
  have he : len E ω v ≤ E.u := hij
  obtain ⟨k, l, hkl⟩ := (h.labels σ hσ v).mp ⟨i, j, rfl⟩
  have ht := (h.upper v).trans ((mul_le_mul_of_nonneg_left he (exp_pos τ).le).trans hu)
  rw [← hkl] at ht
  exact ⟨k, l, ht⟩

/-- A finite-set inclusion counts labels without identifying equal distances. -/
theorem Y_le_of_distortion (h : Distortion E F ω τ f) (hu : exp τ * E.u ≤ F.u) :
    Y E ω ≤ Y F ω := by
  apply Finset.card_le_card
  intro σ hσ
  obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hσ
  exact Finset.mem_filter.mpr ⟨hm, pass_le h hu hm hp⟩

/-- Moving the disk and the upper bound on the shortest length together
preserves the dimensionless cutoff a, including its closed endpoint. -/
theorem Z_le_of_distortion (h : Distortion E F ω τ f) (hu : exp τ * E.u ≤ F.u) :
    Z F ω ≤ Z E ω := by
  calc
    Z F ω ≤ (exp τ * E.s ω) / F.u := div_le_div_of_nonneg_right (shortest_le h) F.hu.le
    _ ≤ (exp τ * E.s ω) / (exp τ * E.u) :=
      div_le_div_of_nonneg_left (mul_pos (exp_pos _) (E.hs ω)).le
        (mul_pos (exp_pos _) E.hu) hu
    _ = Z E ω := mul_div_mul_left _ _ (exp_ne_zero _)

private theorem falling_mono {n k : ℕ} (h : n ≤ k) (r : ℕ) :
    n.descFactorial r ≤ k.descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right h r) ih

/-- Ordered distinct tuples of passing labels, restricted by the normalized
shortest length. The indicator also matters when r is zero. -/
def restricted (E : Sample Ω m) (r : ℕ) (a : ℝ) : Ω → ℝ :=
  (Z E ⁻¹' Set.Iic a).indicator (weight (Y E) r)

theorem weight_le (h : Distortion E F ω τ f) (hu : exp τ * E.u ≤ F.u) (r : ℕ) :
    weight (Y E) r ω ≤ weight (Y F) r ω :=
  Nat.cast_le.mpr (falling_mono (Y_le_of_distortion h hu) r)

theorem restricted_le (h : Distortion E F ω τ f) (hu : exp τ * E.u ≤ F.u)
    (r : ℕ) (a : ℝ) : restricted E r a ω ≤ restricted F r a ω := by
  unfold restricted
  by_cases hm : ω ∈ Z E ⁻¹' Set.Iic a
  · have hm' : ω ∈ Z F ⁻¹' Set.Iic a := (Z_le_of_distortion h hu).trans hm
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm']
    exact weight_le h hu r
  · rw [Set.indicator_of_notMem hm]
    exact Set.indicator_nonneg (fun _ _ ↦ weight_nonneg _ _ _) _

/-- Both sides compare E to the *same* perturbed sample F. The disk
thresholds change by exp(±2τ) and the same a is used in all three tests. -/
theorem sandwich (h : Distortion E F ω τ f) (r : ℕ) (a : ℝ) :
    (weight (Y (scaled E F (-τ))) r ω ≤ weight (Y E) r ω ∧
      weight (Y E) r ω ≤ weight (Y (scaled E F τ)) r ω) ∧
    (restricted (scaled E F (-τ)) r a ω ≤ restricted E r a ω ∧
      restricted E r a ω ≤ restricted (scaled E F τ) r a ω) := by
  have hi := inverse_distortion h
  have hl : Distortion (scaled E F (-τ)) E ω τ f.symm :=
    ⟨hi.vectors, hi.labels, hi.lower, hi.upper⟩
  have hu : Distortion E (scaled E F τ) ω τ f :=
    ⟨h.vectors, h.labels, h.lower, h.upper⟩
  have hrad : exp τ * (scaled E F (-τ)).u ≤ E.u := by
    change exp τ * (exp (-τ) * E.u) ≤ E.u
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  exact ⟨⟨weight_le hl hrad r, weight_le hu le_rfl r⟩,
    ⟨restricted_le hl hrad r a, restricted_le hu le_rfl r a⟩⟩

variable {μ : Measure Ω} [IsFiniteMeasure μ]

private theorem integral_pair (E F : Sample Ω m) (r : ℕ) (a : ℝ)
    (h : ∀ᵐ ω ∂μ, weight (Y E) r ω ≤ weight (Y F) r ω ∧
      restricted E r a ω ≤ restricted F r a ω) :
    total μ (Y E) r ≤ total μ (Y F) r ∧
    truncated μ (Y E) (Z E) r a ≤ truncated μ (Y F) (Z F) r a := by
  have he := SignFiberExperiment.weight_integrable E μ r
  have hf := SignFiberExperiment.weight_integrable F μ r
  refine ⟨integral_mono_ae he hf (h.mono fun _ hw ↦ hw.1), ?_⟩
  have hs := (hz E) (measurableSet_Iic (a := a))
  have ht := (hz F) (measurableSet_Iic (a := a))
  unfold truncated
  rw [← integral_indicator hs, ← integral_indicator ht]
  exact integral_mono_ae (he.indicator hs) (hf.indicator ht) (h.mono fun _ hw ↦ hw.2)

/-- A common coupling suffices. No measurable choice of the individual
coordinate maps is needed, and no assumption on the mass at a is used. -/
theorem integral_sandwich (h : ∀ᵐ ω ∂μ, ∃ f, Distortion E F ω τ f) (r : ℕ) (a : ℝ) :
    (total μ (Y (scaled E F (-τ))) r ≤ total μ (Y E) r ∧
      total μ (Y E) r ≤ total μ (Y (scaled E F τ)) r) ∧
    (truncated μ (Y (scaled E F (-τ))) (Z (scaled E F (-τ))) r a ≤
      truncated μ (Y E) (Z E) r a ∧
      truncated μ (Y E) (Z E) r a ≤
      truncated μ (Y (scaled E F τ)) (Z (scaled E F τ)) r a) := by
  have hl := integral_pair (μ := μ) (scaled E F (-τ)) E r a (by
    filter_upwards [h] with ω hω
    obtain ⟨f, hf⟩ := hω
    have hs := sandwich hf r a
    exact ⟨hs.1.1, hs.2.1⟩)
  have hu := integral_pair (μ := μ) E (scaled E F τ) r a (by
    filter_upwards [h] with ω hω
    obtain ⟨f, hf⟩ := hω
    have hs := sandwich hf r a
    exact ⟨hs.1.2, hs.2.2⟩)
  exact ⟨⟨hl.1, hu.1⟩, ⟨hl.2, hu.2⟩⟩

end

end GrossCrossings.Directional.SignFiberSmooth
