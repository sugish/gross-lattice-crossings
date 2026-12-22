import GrossCrossings.Directional.SignFiberMetric
import GrossCrossings.Directional.SignFiberGridMoment
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# The finite signed-hit experiment on a measurable sample space

The integer count uses the closed-disk predicate in the reduced basis.
Fixing the first sign leaves 2^m labels for m+1 inputs. The coordinates
need only be measurable. Exact orders, independence, the distribution
of the shape and the asymptotics of the moments are separate inputs.
-/

namespace GrossCrossings.Directional.SignFiberExperiment

open MeasureTheory Real Finset
open scoped Classical

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

/-- A reduced lattice, a positive disk radius, a common translation
and m+1 input points given in basis coordinates. -/
structure Sample (Ω : Type*) [MeasurableSpace Ω] (m : ℕ) where
  s : Ω → ℝ
  β : Ω → ℝ
  t₁ : Ω → ℝ
  t₂ : Ω → ℝ
  a : Fin (m+1) → Ω → ℝ
  b : Fin (m+1) → Ω → ℝ
  u : ℝ
  hu : 0 < u
  hs : ∀ ω, 0 < s ω
  hβ : ∀ ω, |β ω| ≤ 1/2
  hdom : ∀ ω, 1 ≤ β ω ^ 2 + (1 / s ω ^ 2) ^ 2
  ms : Measurable s
  mβ : Measurable β
  mt₁ : Measurable t₁
  mt₂ : Measurable t₂
  ma : ∀ i, Measurable (a i)
  mb : ∀ i, Measurable (b i)

abbrev Row (m : ℕ) := Fin (m+1) → Bool

def labels (m : ℕ) : Finset (Row m) :=
  univ.filter (fun σ ↦ σ 0 = true)

theorem card_labels (m : ℕ) : (labels m).card = 2 ^ m := by
  have he : (univ : Finset (Fin m → Bool)).card = (labels m).card := by
    apply card_bij (fun τ _ ↦ Fin.cons (α := fun _ ↦ Bool) true τ)
    · intro τ _
      simp [labels]
    · intro τ _ τ' _ h
      exact (Fin.cons_injective2 h).2
    · intro σ hσ
      refine ⟨Fin.tail σ, mem_univ _, ?_⟩
      have hs : σ 0 = true := (mem_filter.mp hσ).2
      rw [← hs, Fin.cons_self_tail]
  rw [← he, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

def signed (σ : Row m) (x : Fin (m+1) → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, if σ i then x i ω else -x i ω

theorem signed_measurable (σ : Row m) {x : Fin (m+1) → Ω → ℝ}
    (hx : ∀ i, Measurable (x i)) : Measurable (signed σ x) := by
  unfold signed
  apply Finset.measurable_fun_sum
  intro i _
  split <;> first | exact hx i | exact (hx i).neg

variable (E : Sample Ω m)

/-- At least one integral translate of this signed sum lies in the closed disk. -/
def pass (σ : Row m) (ω : Ω) : Prop :=
  SignFiberMetric.Hit (E.s ω) (E.β ω) (E.t₁ ω + signed σ E.a ω)
    (E.t₂ ω + signed σ E.b ω) E.u

/-- Counts labels, even when two labeled points have the same distance. -/
def Y (ω : Ω) : ℕ := ((labels m).filter (fun σ ↦ pass E σ ω)).card

/-- Shortest length in units of the test radius. -/
def Z (ω : Ω) : ℝ := E.s ω / E.u

theorem shortest (ω : Ω) :
    IsLeast (SignFiberMetric.lengths (E.s ω) (E.β ω)) (E.s ω) := by
  have hs := E.hs ω
  have h := SignFiberMetric.shortest_domain (y := 1 / E.s ω ^ 2)
    (by positivity) (E.hβ ω) (E.hdom ω)
  rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hs.le, one_div_one_div] at h

theorem Z_eq_shortest (ω : Ω) :
    Z E ω = sInf (SignFiberMetric.lengths (E.s ω) (E.β ω)) / E.u := by
  rw [(shortest E ω).csInf_eq]
  rfl

/-- The normalization is by π times the number of labels. -/
theorem pass_iff_normalized (σ : Row m) (ω : Ω) {x : ℝ}
    (hu : E.u ^ 2 = x / (π * 2 ^ m)) :
    pass E σ ω ↔ ∃ i j : ℤ, π * 2 ^ m *
      SignFiberMetric.length (E.s ω) (E.β ω)
        (E.t₁ ω + signed σ E.a ω - i) (E.t₂ ω + signed σ E.b ω - j) ^ 2 ≤ x := by
  unfold pass SignFiberMetric.Hit
  refine exists_congr fun i ↦ exists_congr fun j ↦ ?_
  have hn : 0 ≤ SignFiberMetric.length (E.s ω) (E.β ω)
      (E.t₁ ω + signed σ E.a ω - i) (E.t₂ ω + signed σ E.b ω - j) :=
    Real.sqrt_nonneg _
  rw [← sq_le_sq₀ hn E.hu.le, hu, le_div_iff₀' (by positivity : 0 < π * 2 ^ m)]

theorem pass_measurable (σ : Row m) : MeasurableSet {ω | pass E σ ω} := by
  have ha := E.mt₁.add (signed_measurable σ E.ma)
  have hb := E.mt₂.add (signed_measurable σ E.mb)
  unfold pass SignFiberMetric.Hit
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  have hx := ha.sub (measurable_const (a := (i : ℝ)))
  have hy := hb.sub (measurable_const (a := (j : ℝ)))
  have h1 := (E.ms.mul (hx.add (E.mβ.mul hy))).pow_const 2
  have h2 := (hy.div E.ms).pow_const 2
  exact measurableSet_le (h1.add h2).sqrt measurable_const

theorem Y_measurable : Measurable (Y E) := by
  unfold Y
  simp only [card_filter]
  apply Finset.measurable_fun_sum
  intro σ _
  exact Measurable.ite (pass_measurable E σ) measurable_const measurable_const

theorem Y_le (ω : Ω) : Y E ω ≤ 2 ^ m := by
  rw [← card_labels]
  exact card_filter_le _ _

theorem hz : Measurable (Z E) := E.ms.div_const E.u

theorem Z_pos (ω : Ω) : 0 < Z E ω := div_pos (E.hs ω) E.hu

/-- A uniform height bound on the reduced domain suffices for integrability. -/
theorem s_le (ω : Ω) : E.s ω ≤ 2 := by
  have hs := E.hs ω
  have hb : E.β ω ^ 2 ≤ (1/2 : ℝ) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]; exact E.hβ ω)
  have hy : (1/2 : ℝ) ≤ 1 / E.s ω ^ 2 := by
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    linarith [E.hdom ω]
  have hx := (le_div_iff₀ (by positivity : 0 < E.s ω ^ 2)).mp hy
  nlinarith

variable (μ : Measure Ω)

theorem hz₀ : ∀ᵐ ω ∂μ, 0 ≤ Z E ω :=
  ae_of_all _ (fun ω ↦ (Z_pos E ω).le)

variable [IsFiniteMeasure μ]

theorem Y_integrable : Integrable (fun ω ↦ (Y E ω : ℝ)) μ := by
  refine Integrable.of_bound (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))
    |>.comp (Y_measurable E) |>.aestronglyMeasurable) ((2 : ℝ) ^ m) ?_
  exact ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Y_le E ω

theorem Z_integrable : Integrable (Z E) μ := by
  refine Integrable.of_bound (hz E).aestronglyMeasurable (2 / E.u) ?_
  exact ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Z_pos E ω)]
    exact div_le_div_of_nonneg_right (s_le E ω) E.hu.le

theorem weight_integrable (r : ℕ) :
    Integrable (SignFiberGridMoment.weight (Y E) r) μ :=
  SignFiberGridMoment.weight_integrable (Y_measurable E) (ae_of_all _ (Y_le E)) r

end

end GrossCrossings.Directional.SignFiberExperiment
