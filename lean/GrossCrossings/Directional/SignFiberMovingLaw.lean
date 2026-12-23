import GrossCrossings.Directional.SignFiberMoving
import GrossCrossings.Directional.SignFiberShear

/-!
# Transfer to both length observables, allowing the spaces to vary

The only moment comparisons in the input are those for the Haar model
at two displaced radii. The discrepancy estimates concern smooth tests.
-/

namespace GrossCrossings.Directional.SignFiberMovingLaw

open MeasureTheory Filter Topology Set Real SignFiberGridMoment SignFiberExperiment
  SignFiberTransfer SignFiberMoving SignFiberClipped SignFiberEdgeRatio SignFiberShape

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {k r : ℕ} {ρ : Measure Ω}
  {E : Sample Ω k} {a q ε : ℝ}

/-- A finite certificate at a cutoff. The two cost terms for the radius
and for the mass of the retained sample may not be discarded. -/
def Certificate (ρ : Measure Ω) (E : Sample Ω k) (r : ℕ) (q a ε : ℝ) : Prop :=
  ∃ (μ ν : Measure Ω) (κ : Ω → Measure Ω) (L U : Sample Ω k) (R C D : Set Ω)
      (τ d e tail δ : ℝ), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ x, IsProbabilityMeasure (κ x)) ∧ ρ = retained μ R ∧
      0 ≤ τ ∧ 2 * r * τ ≤ 1 ∧ Inputs μ ν κ E L U R C D r q τ d e tail δ a ∧
      cost r q τ d e tail δ ≤ ε

theorem Certificate.bounds (h : Certificate ρ E r q a ε)
    (hr : 3 < r) (ha : 0 ≤ a) (hq : 0 ≤ q) :
    IsProbabilityMeasure ρ ∧
    |truncated ρ (Y E) (Z E) r a - q * K r a| ≤ ε ∧
    |total ρ (Y E) r - (1 + q * ((r : ℝ) / (r - 3 : ℝ)))| ≤ ε := by
  obtain ⟨μ,ν,κ,L,U,R,C,D,τ,d,e,tail,δ,hμ,hν,hκ,rfl,ht,hs,hi,hc⟩ := h
  obtain ⟨hp,h₁,h₂⟩ := SignFiberMoving.compare hr ha hq ht hs hi
  exact ⟨hp,h₁.trans hc,h₂.trans hc⟩

section Limits

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  {P : ∀ n, Measure (X n)} {m R : ℕ → ℕ} {S : ∀ n, Sample (X n) (m n)}
  {Q T : ℕ → ℝ} {t y : ℝ}

/-- Compact uniformity, with a single error for each compact interval. -/
def Uniform (P : ∀ n, Measure (X n)) (S : ∀ n, Sample (X n) (m n))
    (R : ℕ → ℕ) (Q : ℕ → ℝ) : Prop :=
  ∀ b : ℝ, 0 ≤ b → ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ a ∈ Icc (0 : ℝ) b, Certificate (P n) (S n) (R n) (Q n) a (e n)

def H (P : ∀ n, Measure (X n)) (S : ∀ n, Sample (X n) (m n)) (R : ℕ → ℕ) (n : ℕ) :=
  total (P n) (Y (S n)) (R n)

def B (P : ∀ n, Measure (X n)) (S : ∀ n, Sample (X n) (m n)) (R : ℕ → ℕ) (n : ℕ) :=
  truncated (P n) (Y (S n)) (Z (S n)) (R n)

theorem Uniform.moving (h : Uniform P S R Q) (hr : Tendsto R atTop atTop)
    (hq : ∀ᶠ n in atTop, 0 ≤ Q n) {z : ℕ → ℝ}
    (hz : ∀ᶠ n in atTop, z n ∈ Icc (0 : ℝ) 3) :
    Tendsto (fun n => H P S R n - (1 + Q n * ((R n : ℝ) / (R n - 3 : ℝ))))
      atTop (𝓝 0) ∧
    Tendsto (fun n => B P S R n (z n) - Q n * K (R n) (z n)) atTop (𝓝 0) := by
  obtain ⟨e,he,h'⟩ := h 3 (by norm_num)
  constructor
  · apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ he
    filter_upwards [hr.eventually (eventually_gt_atTop 3),hq,hz,h'] with n hn hq' hz' hi
    exact ((hi _ hz').bounds hn hz'.1 hq').2.2
  · apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ he
    filter_upwards [hr.eventually (eventually_gt_atTop 3),hq,hz,h'] with n hn hq' hz' hi
    exact ((hi _ hz').bounds hn hz'.1 hq').2.1

/-- The second transition uses an interval extending all the way to infinity. -/
theorem Uniform.outer (h : Uniform P S R Q) (hr : Tendsto R atTop atTop)
    (hq : ∀ᶠ n in atTop, 0 ≤ Q n) (ht : 0 ≤ t) (hy : 0 ≤ y)
    (hl : Tendsto (fun n => scale (R n) (Q n)) atTop (𝓝 y)) :
    Tendsto (fun n => H P S R n - B P S R n 2) atTop (𝓝 (1 + y)) ∧
    Tendsto (fun n => (B P S R n (cut (R n) t) - B P S R n 2) /
      (H P S R n - B P S R n 2)) atTop (𝓝 (y * (1 - exp (-t)) / (1 + y))) := by
  obtain ⟨hH,hB⟩ := h.moving hr hq (z := fun _ => 2)
    (Eventually.of_forall fun _ => ⟨by norm_num,by norm_num⟩)
  exact SignFiberOuter.finite_limit hr ht hH hB
    (h.moving hr hq (SignFiberShear.cut_mem hr t)).2 hy hl

/-- The same certificates give all fixed-cutoff moment estimates. -/
theorem Uniform.fixed (h : Uniform P S R (fun n => A * T n)) (hr : Tendsto R atTop atTop)
    (ht : ∀ᶠ n in atTop, 0 ≤ T n) :
    MomentEstimates P (fun n => Y (S n)) (fun n => Z (S n)) R T := by
  intro a ha
  obtain ⟨e,he,h'⟩ := h a ha
  refine ⟨e,hr,he,ht,?_,?_⟩
  · filter_upwards [hr.eventually (eventually_gt_atTop 3),ht,h'] with n hn ht' hi
    exact ((hi a ⟨ha,le_rfl⟩).bounds hn ha (mul_nonneg A_pos.le ht')).2.1
  · filter_upwards [hr.eventually (eventually_gt_atTop 3),ht,h'] with n hn ht' hi
    exact ((hi a ⟨ha,le_rfl⟩).bounds hn ha (mul_nonneg A_pos.le ht')).2.2

end Limits
end
end GrossCrossings.Directional.SignFiberMovingLaw
