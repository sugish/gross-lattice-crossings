import GrossCrossings.Directional.ThreeSobolevSum
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Transferring right-action derivatives to an integrable kernel

The test may be bounded and merely measurable. Left translation transfers
the entire difference quotient to the kernel. Its convergence in L¹
then gives the directional derivative, without differentiating the test.
-/

namespace GrossCrossings.Directional.ThreeKernelDerivative

open MeasureTheory Filter ThreeComparison ThreeSobolevSum
open scoped Topology ENNReal

noncomputable section

variable {G Y : Type*} [MeasurableSpace G]
    [MeasurableSpace Y] {μ : Measure G} {act : Y → G → Y}
    {φ ψ : G → ℝ} {V D : Y → ℝ} {B H : ℝ}

/-- The kernel may have either sign after differentiation. -/
def convolve (μ : Measure G) (act : Y → G → Y) (φ : G → ℝ)
    (V : Y → ℝ) (y : Y) : ℝ :=
  ∫ g, φ g * V (act y g) ∂μ

variable [Group G]

/-- Error of the translated kernel difference quotient in a direction γ. -/
def remainder (γ : ℝ → G) (φ ψ : G → ℝ) (t : ℝ) (g : G) : ℝ :=
  t⁻¹ * (φ ((γ t)⁻¹ * g) - φ g) - ψ g

/-- An L¹ derivative is supplied for the kernel alone. Integrability of
the quotients follows from invariance and the two endpoint hypotheses. -/
structure KernelStep (μ : Measure G) (γ : ℝ → G) (φ ψ : G → ℝ) : Prop where
  identity : γ 0 = 1
  source : Integrable φ μ
  target : Integrable ψ μ
  limit : Tendsto (fun t => ∫ g, |remainder γ φ ψ t g| ∂μ) (𝓝[≠] 0) (𝓝 0)

omit [Group G] in
theorem test_measurable (ha : Measurable (Function.uncurry act)) (hV : Test B V) (y : Y) :
    Measurable (fun g => V (act y g)) :=
  hV.meas.comp (ha.comp (measurable_const.prodMk measurable_id))

omit [Group G] in
theorem integrand (ha : Measurable (Function.uncurry act))
    (hV : Test B V) (hφ : Integrable φ μ) (y : Y) :
    Integrable (fun g => φ g * V (act y g)) μ := by
  apply (hφ.abs.mul_const B).mono'
    (hφ.aestronglyMeasurable.mul (test_measurable ha hV y).aestronglyMeasurable)
  filter_upwards with g
  change ‖φ g * V (act y g)‖ ≤ |φ g| * B
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV.bounds _).1]
  exact mul_le_mul_of_nonneg_left (hV.bounds _).2 (abs_nonneg _)

omit [Group G] in
theorem convolve_le (ha : Measurable (Function.uncurry act))
    (hV : Test B V) (hφ : Integrable φ μ) (y : Y) :
    |convolve μ act φ V y| ≤ B * (∫ g, |φ g| ∂μ) := by
  unfold convolve
  calc
    _ ≤ ∫ g, |φ g * V (act y g)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ g, |φ g| * B ∂μ := by
      refine integral_mono (integrand ha hV hφ y).abs (hφ.abs.mul_const B) (fun g => ?_)
      rw [abs_mul, abs_of_nonneg (hV.bounds _).1]
      exact mul_le_mul_of_nonneg_left (hV.bounds _).2 (abs_nonneg _)
    _ = _ := by rw [integral_mul_const, mul_comm]

omit [Group G] in
theorem measurable_convolve [SFinite μ] (ha : Measurable (Function.uncurry act))
    (hV : Test B V) (hφ : Measurable φ) : Measurable (convolve μ act φ V) := by
  have hm : StronglyMeasurable (Function.uncurry (fun y g => φ g * V (act y g))) :=
    ((hφ.comp measurable_snd).mul (hV.meas.comp ha)).stronglyMeasurable
  exact hm.integral_prod_right.measurable

variable [MeasurableMul G] [μ.IsMulLeftInvariant] {γ : ℝ → G}

omit [MeasurableSpace Y] in
/-- Substitution g ↦ a g transfers motion of the base point to the kernel. -/
theorem translate (hmul : ∀ y a g, act (act y a) g = act y (a * g))
    (y : Y) (a : G) :
    convolve μ act φ V (act y a) = convolve μ act (fun g => φ (a⁻¹ * g)) V y := by
  unfold convolve
  rw [← integral_mul_left_eq_self (μ := μ) (fun g => φ (a⁻¹ * g) * V (act y g)) a]
  simp only [inv_mul_cancel_left, hmul]

theorem KernelStep.shift (hs : KernelStep μ γ φ ψ) (t : ℝ) :
    Integrable (fun g => φ ((γ t)⁻¹ * g)) μ :=
  (measurePreserving_mul_left μ (γ t)⁻¹).integrable_comp_of_integrable hs.source

theorem KernelStep.error_integrable (hs : KernelStep μ γ φ ψ) (t : ℝ) :
    Integrable (remainder γ φ ψ t) μ :=
  (((hs.shift t).sub hs.source).const_mul t⁻¹).sub hs.target

/-- The difference quotient after convolution has exactly the convolved
kernel error as its remainder. This identity also holds at t = 0 with
the convention for inverse in a field. -/
theorem difference (ha : Measurable (Function.uncurry act))
    (hmul : ∀ y a g, act (act y a) g = act y (a * g))
    (hV : Test B V) (hs : KernelStep μ γ φ ψ) (y : Y) (t : ℝ) :
    t⁻¹ * (convolve μ act φ V (act y (γ t)) - convolve μ act φ V y) -
      convolve μ act ψ V y = convolve μ act (remainder γ φ ψ t) V y := by
  rw [translate hmul y (γ t)]
  have hi : Integrable (fun g => t⁻¹ *
      (φ ((γ t)⁻¹ * g) * V (act y g) - φ g * V (act y g))) μ :=
    ((integrand ha hV (hs.shift t) y).sub (integrand ha hV hs.source y)).const_mul t⁻¹
  unfold convolve
  rw [← integral_sub (integrand ha hV (hs.shift t) y) (integrand ha hV hs.source y),
    ← integral_const_mul, ← integral_sub hi (integrand ha hV hs.target y)]
  apply integral_congr_ae
  filter_upwards with g
  unfold remainder
  ring

/-- A genuine directional derivative for every base point, requiring
no continuity of the bounded test, even at its cutoff. -/
theorem hasDerivAt_convolve (ha : Measurable (Function.uncurry act))
    (h1 : ∀ y, act y 1 = y) (hmul : ∀ y a g, act (act y a) g = act y (a * g))
    (hV : Test B V) (hs : KernelStep μ γ φ ψ) (y : Y) :
    HasDerivAt (fun t => convolve μ act φ V (act y (γ t)))
      (convolve μ act ψ V y) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t => B * (∫ g, |remainder γ φ ψ t g| ∂μ)) (𝓝[≠] 0) (𝓝 0) :=
    by simpa only [mul_zero] using hs.limit.const_mul B
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hlim
  simp only [zero_add, hs.identity, h1, smul_eq_mul, Real.norm_eq_abs]
  rw [difference ha hmul hV hs y t]
  exact convolve_le ha hV (hs.error_integrable t) y

/-- Words are applied from right to left, so that the first direction
in a nonempty word acts on the result of its tail. -/
def iterated (act : Y → G → Y) : List (ℝ → G) → (Y → ℝ) → Y → ℝ
  | [], V => V
  | γ :: l, V => fun y => deriv (fun t => iterated act l V (act y (γ t))) 0

/-- Every occurrence of the derivative in a word exists along its path.
This is a directional regularity statement, not a manifold smoothness test. -/
def Along (act : Y → G → Y) : List (ℝ → G) → (Y → ℝ) → Prop
  | [], _ => True
  | γ :: l, V => Along act l V ∧ ∀ y, DifferentiableAt ℝ
      (fun t => iterated act l V (act y (γ t))) 0

/-- Successive L¹ difference quotient limits of the initial kernel. -/
def Chain (μ : Measure G) : List (ℝ → G) → (G → ℝ) → (G → ℝ) → Prop
  | [], φ, ψ => φ = ψ ∧ Integrable φ μ
  | γ :: l, φ, ψ => ∃ ξ, Chain μ l φ ξ ∧ KernelStep μ γ ξ ψ

variable {l : List (ℝ → G)}

omit [MeasurableMul G] [μ.IsMulLeftInvariant] in
theorem Chain.integrable (hc : Chain μ l φ ψ) : Integrable ψ μ := by
  cases l with
  | nil =>
    rw [Chain] at hc
    exact hc.1 ▸ hc.2
  | cons γ l =>
    rw [Chain] at hc
    obtain ⟨_, _, hs⟩ := hc
    exact hs.target

/-- An entire word of directional derivatives may be moved to the kernel. -/
theorem Chain.move (hc : Chain μ l φ ψ) (ha : Measurable (Function.uncurry act))
    (h1 : ∀ y, act y 1 = y) (hmul : ∀ y a g, act (act y a) g = act y (a * g))
    (hV : Test B V) :
    Along act l (convolve μ act φ V) ∧
    iterated act l (convolve μ act φ V) = convolve μ act ψ V := by
  induction l generalizing ψ with
  | nil =>
    rw [Chain] at hc
    rw [Along, iterated, hc.1]
    exact ⟨trivial, rfl⟩
  | cons γ l ih =>
    rw [Chain] at hc
    obtain ⟨ξ, hξ, hs⟩ := hc
    obtain ⟨had, he⟩ := ih hξ
    rw [Along, iterated, he]
    exact ⟨⟨had, fun y => (hasDerivAt_convolve ha h1 hmul hV hs y).differentiableAt⟩,
      funext fun y => (hasDerivAt_convolve ha h1 hmul hV hs y).deriv⟩

/-- Use the same positive kernel measure as the comparison theorem. -/
def kernelMeasure (μ : Measure G) (φ : G → ℝ) : Measure G :=
  μ.withDensity (fun g => ENNReal.ofReal (φ g))

omit [MeasurableSpace Y] [Group G] [MeasurableMul G] [μ.IsMulLeftInvariant] in
theorem smooth_eq (hφ : Measurable φ) (hp : ∀ g, 0 ≤ φ g) (V : Y → ℝ) :
    smooth (kernelMeasure μ φ) act V = convolve μ act φ V := by
  funext y
  unfold smooth kernelMeasure convolve
  rw [integral_withDensity_eq_integral_toReal_smul hφ.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hp _)]

variable {ι : Type*} {I : Finset ι} {K δ : ℝ} {d : ℕ}
    {words : ι → List (ℝ → G)} {kernels : ι → G → ℝ}

/-- Uniform hypotheses on the finitely many differentiated kernels.
The height displacement is required only where the respective kernel is
nonzero. The test and its derivatives do not occur in these hypotheses. -/
structure Bounds (μ : Measure G) (act : Y → G → Y) (D : Y → ℝ) (H K δ : ℝ) (d : ℕ)
    (I : Finset ι) (words : ι → List (ℝ → G)) (φ : G → ℝ) (kernels : ι → G → ℝ) : Prop where
  chain : ∀ i ∈ I, Chain μ (words i) φ (kernels i)
  meas : ∀ i ∈ I, Measurable (kernels i)
  move : ∀ i ∈ I, ∀ y, ∀ᵐ g ∂μ, kernels i g ≠ 0 → D (act y g) ≤ H → D y ≤ 2 * H
  norm : ∀ i ∈ I, (∫ g, |kernels i g| ∂μ) ≤ K * (δ ^ d)⁻¹

variable [SFinite μ]

/-- Give a bounded Borel test vanishing above H. All the directional
derivatives exist and satisfy the three inputs of the Sobolev estimate. -/
theorem Bounds.controlled (hk : Bounds μ act D H K δ d I words φ kernels)
    (ha : Measurable (Function.uncurry act))
    (h1 : ∀ y, act y 1 = y) (hmul : ∀ y a g, act (act y a) g = act y (a * g))
    (hB : 0 ≤ B) (hV : Test B V) (hs : ∀ y, H < D y → V y = 0) :
    (∀ i ∈ I, Along act (words i) (convolve μ act φ V)) ∧
    Controlled I D H B K δ d (fun i => iterated act (words i) (convolve μ act φ V)) := by
  have hm := fun i hi => (hk.chain i hi).move ha h1 hmul hV
  refine ⟨fun i hi => (hm i hi).1, ?_, ?_, ?_⟩
  · intro i hi
    rw [(hm i hi).2]
    exact measurable_convolve ha hV (hk.meas i hi)
  · intro i hi y hy
    rw [(hm i hi).2]
    unfold convolve
    calc
      _ = ∫ _g, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hk.move i hi y] with g hg
        by_cases hz : kernels i g = 0
        · rw [hz, zero_mul]
        · have hu : H < D (act y g) := lt_of_not_ge (fun h => hy.not_ge (hg hz h))
          rw [hs _ hu, mul_zero]
      _ = _ := by simp
  · intro i hi y _
    rw [(hm i hi).2, mul_assoc B]
    exact (convolve_le ha hV (hk.chain i hi).integrable y).trans
      (mul_le_mul_of_nonneg_left (hk.norm i hi) hB)

/-- The comparison on the full lattice space uses exactly this kernel
measure. No smoothness of the cutoff is required. -/
theorem Bounds.smooth_cut (hk : Bounds μ act D H K δ d I words φ kernels)
    (ha : Measurable (Function.uncurry act))
    (h1 : ∀ y, act y 1 = y) (hmul : ∀ y a g, act (act y a) g = act y (a * g))
    (hφ : Measurable φ) (hp : ∀ g, 0 ≤ φ g)
    (hD : Measurable D) (hB : 0 ≤ B) (hV : Test B V) :
    (∀ i ∈ I, Along act (words i) (smooth (kernelMeasure μ φ) act (cut D H V))) ∧
    Controlled I D H B K δ d
      (fun i => iterated act (words i) (smooth (kernelMeasure μ φ) act (cut D H V))) := by
  rw [smooth_eq hφ hp]
  refine hk.controlled ha h1 hmul hB (hV.cut hB hD H) ?_
  exact fun y hy => Set.indicator_of_notMem (show y ∉ {z | D z ≤ H} from hy.not_ge) _

/-- On a quotient of the lattice space, only compatibility of the
undifferentiated smoothing with pullback is needed. In particular there
is no assumption that the right action descends through rotations. -/
theorem Bounds.lift_cut {X : Type*} [MeasurableSpace X]
    {π : Y → X} {base : X → G → X} {kernel : Measure G} {D₀ : X → ℝ}
    (hk : Bounds μ act (D₀ ∘ π) H K δ d I words φ kernels)
    (ha : Measurable (Function.uncurry act))
    (h1 : ∀ y, act y 1 = y) (hmul : ∀ y a g, act (act y a) g = act y (a * g))
    (hπ : Measurable π) (hD : Measurable D₀) (hB : 0 ≤ B)
    (hlift : ∀ W : X → ℝ, Test B W →
      (smooth kernel base W) ∘ π = convolve μ act φ (W ∘ π)) :
    ∀ W : X → ℝ, Test B W →
      (∀ i ∈ I, Along act (words i) ((smooth kernel base (cut D₀ H W)) ∘ π)) ∧
      Controlled I (D₀ ∘ π) H B K δ d
        (fun i => iterated act (words i) ((smooth kernel base (cut D₀ H W)) ∘ π)) := by
  intro W hW
  have hc := hW.cut hB hD H
  rw [hlift _ hc]
  refine hk.controlled ha h1 hmul hB (hc.comp hπ) ?_
  intro y hy
  exact Set.indicator_of_notMem (show π y ∉ {z | D₀ z ≤ H} from hy.not_ge) _

end

end GrossCrossings.Directional.ThreeKernelDerivative
