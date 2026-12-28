import GrossCrossings.Directional.HaarPairSupport
import GrossCrossings.Directional.HaarPairMean
import GrossCrossings.Directional.ThreeCompletedLaw
import GrossCrossings.Directional.HaarEndpoint

/-!
# Joint minima of a three-dimensional Haar random lattice

All the probabilities below use one and the same normalized matrix
measure. The completion is used only inside the proof, to make the
plane counts measurable without choosing how to break ties.
-/

namespace GrossCrossings.Directional.HaarPair

open MeasureTheory ProbabilityTheory Filter Set HaarUnfold ThreeIncidence
open ThreeZetaIntensity ThreeFrameCompletion ThreePoweredBox ThreeMarkPerturb
open HaarGroup (surfaceSL)
open WindowMultiplicity (full)
noncomputable section

/-- Our three-vector test lists the third vector first. -/
theorem triple_iff_full (L : Lattice) (b : ℝ) : triple L b b ↔ full L b := by
  constructor
  · rintro ⟨x, hx, y, hy, z, hz, hi, h₁, h₂, h₃⟩
    refine ⟨Fin.cons z ![x, y], ?_, hi, ?_⟩
    · intro i
      fin_cases i
      · exact hz
      · exact hx
      · exact hy
    · intro i
      fin_cases i
      · exact h₃
      · exact h₁
      · exact h₂
  rintro ⟨v, hv, hi, hb⟩
  refine ⟨_, hv 1, _, hv 2, _, hv 0, ?_, hb 1, hb 2, hb 0⟩
  have he : (Fin.cons (v 0) ![v 1, v 2] : Fin 3 → Space) = v := by
    funext i
    fin_cases i <;> rfl
  rwa [he]

variable [MeasurableSpace (G 3)] [BorelSpace (G 3)] {D : Set (G 3)}
    (hD : IsFundamentalDomain (Γ 3).op D (surfaceSL 3))
    {a b : ℝ}

include hD

/-- The exact range of the two-length formula, with strict overcount outside. -/
theorem joint (ha : 0 < a) (hab : a ≤ b) :
    let p := (HaarLaw.probability D).real {g | jointEvent (lattice g) a b}
    let q := a ^ 4 * (3 * b ^ 2 - 2 * a ^ 2) / (2 * zetaThree)
    p ≤ q ∧ (p = q ↔ a * b ^ 2 ≤ 1) ∧ (p < q ↔ 1 < a * b ^ 2) := by
  let μ := HaarLaw.probability D
  let _ := HaarLaw.isProbability hD
  let _ := finite_completion μ
  let Λ : NullMeasurableSpace (G 3) μ → Lattice := fun g => lattice g
  let _ : ∀ g, DiscreteTopology (Λ g) := fun g => inferInstanceAs (DiscreteTopology (lattice g))
  let _ : ∀ g, IsZLattice ℝ (Λ g) := fun g => inferInstanceAs (IsZLattice ℝ (lattice g))
  have hmc := frameMean_completion (frameMean hD)
  have hmean := ThreePrimitiveLaw.reduced_mean Λ hmc ThreeEvaluatedLaw.sector
  have hreg := ThreePrimitiveLaw.ae_regular Λ hmc a b
  have hN := ThreePlaneMeasurable.planeMeasurable Λ hmc
  change _ ≤ ThreeJointLaw.J a b zetaThree ∧
    (_ = ThreeJointLaw.J a b zetaThree ↔ _) ∧ (_ < ThreeJointLaw.J a b zetaThree ↔ _)
  rw [ThreeJointLaw.J_eq]
  exact ThreeIncidence.joint_law (μ := μ.completion) Λ hab covolume
    (hreg.mono fun _ h => h.1) (hreg.mono fun _ h => h.2) (hN _ _ hab)
    (ThreeJointLaw.count_integrable Λ zetaThree_pos hmean ha hab) (hmean a b ha hab)
    (positive_triple hD hab)

/-- The three corrected rectangles in the closed first window. -/
theorem rectangle (ha : 0 < a) (hab : a ≤ b) (hmax : b ^ 3 ≤ 2 / Real.sqrt 3) :
    let μ := HaarLaw.probability D
    μ.real {g | jointEvent (lattice g) a b} +
      μ.real {g | jointEvent (lattice g) a b ∧ full (lattice g) b} +
      μ.real {g | jointEvent (lattice g) a a ∧ full (lattice g) b} =
      a ^ 4 * (3 * b ^ 2 - 2 * a ^ 2) / (2 * zetaThree) := by
  let μ := HaarLaw.probability D
  let _ := HaarLaw.isProbability hD
  let _ := finite_completion μ
  let Λ : NullMeasurableSpace (G 3) μ → Lattice := fun g => lattice g
  let _ : ∀ g, DiscreteTopology (Λ g) := fun g => inferInstanceAs (DiscreteTopology (lattice g))
  let _ : ∀ g, IsZLattice ℝ (Λ g) := fun g => inferInstanceAs (IsZLattice ℝ (lattice g))
  simp_rw [← triple_iff_full]
  exact WindowFinalThree.rectangle (μ := μ.completion) Λ (Eventually.of_forall covolume)
    (frameMean_completion (frameMean hD)) ha hab hmax

/-- Beyond the first window the two-plane correction is strictly insufficient. -/
theorem strict_above (hb : 0 < b) (h : 2 / Real.sqrt 3 < b ^ 3) :
    (HaarLaw.probability D).real {g | jointEvent (lattice g) b b} <
      b ^ 6 / (2 * zetaThree) - 2 * (HaarLaw.probability D).real {g | full (lattice g) b} := by
  let μ := HaarLaw.probability D
  let _ := HaarLaw.isProbability hD
  let _ := finite_completion μ
  let Λ : NullMeasurableSpace (G 3) μ → Lattice := fun g => lattice g
  let _ : ∀ g, DiscreteTopology (Λ g) := fun g => inferInstanceAs (DiscreteTopology (lattice g))
  let _ : ∀ g, IsZLattice ℝ (Λ g) := fun g => inferInstanceAs (IsZLattice ℝ (lattice g))
  have hgap := WindowStrict.gap (μ := μ.completion) Λ hb (frameMean_completion (frameMean hD))
  have hfour : 0 < μ.completion.real {g | 4 ≤ (ThreePlaneUnique.planes (Λ g) b b).ncard} :=
    positive_four hD hb h
  simp_rw [← triple_iff_full]
  change μ.completion.real {g | jointEvent (Λ g) b b} <
    b ^ 6 / (2 * zetaThree) - 2 * μ.completion.real {g | triple (Λ g) b b}
  linarith only [hgap, hfour]

theorem diagonal_iff (hb : 0 < b) :
    (HaarLaw.probability D).real {g | jointEvent (lattice g) b b} =
      b ^ 6 / (2 * zetaThree) - 2 * (HaarLaw.probability D).real {g | full (lattice g) b}
        ↔ b ^ 3 ≤ 2 / Real.sqrt 3 := by
  refine ⟨fun he => le_of_not_gt (fun h => (strict_above hD hb h).ne he), ?_⟩
  intro hmax
  let μ := HaarLaw.probability D
  let _ := HaarLaw.isProbability hD
  let _ := finite_completion μ
  let Λ : NullMeasurableSpace (G 3) μ → Lattice := fun g => lattice g
  let _ : ∀ g, DiscreteTopology (Λ g) := fun g => inferInstanceAs (DiscreteTopology (lattice g))
  let _ : ∀ g, IsZLattice ℝ (Λ g) := fun g => inferInstanceAs (IsZLattice ℝ (lattice g))
  simp_rw [← triple_iff_full]
  exact WindowRigidity.correction (μ := μ.completion) Λ (Eventually.of_forall covolume)
    (frameMean_completion (frameMean hD)) hb hmax

open WindowDensity

/-- A single explicit formula now evaluates the second minimum past radius one. -/
theorem corrected_profile (hb : 0 < b) (hlo : 1 < b ^ 3) (hhi : b ^ 3 ≤ 2 / Real.sqrt 3) :
    (HaarLaw.probability D).real {g | jointEvent (lattice g) b b} =
      b ^ 6 / (2 * zetaThree) - 2 * profile (weighted (flat 3)) (edgeConstant 3) (b^3 - 1) := by
  rw [(diagonal_iff hD hb).mpr hhi, HaarLaw.closed_window hD (by decide) hb hlo hhi]

/-- The ratio is the conditional probability that the first length is at
most one half, given that the second length is at most one. -/
theorem unit_ball :
    let p := fun a => (HaarLaw.probability D).real {g | jointEvent (lattice g) a 1}
    p 1 = 1 / (2 * zetaThree) ∧ p (1/2) / p 1 = 5 / 32 := by
  have h1 := (joint hD (a := 1) (b := 1) one_pos le_rfl).2.1.mpr (by norm_num)
  have h2 := (joint hD (a := 1/2) (b := 1) (by norm_num) (by norm_num)).2.1.mpr
    (by norm_num)
  dsimp only
  rw [h1, h2]
  have hz := zetaThree_pos
  constructor
  · ring
  · field_simp
    ring

open scoped Real Topology
open Asymptotics

/-- The deficit in the second-minimum CDF is twice the full-rank
probability near radius one. The relative remainder is quadratic in
the volume excess z. -/
theorem second_expansion :
    (fun z : ℝ => ((1 + z) ^ 2 / (2 * zetaThree) -
        (HaarLaw.probability D).real
          {g | jointEvent (lattice g) (HaarLaw.radius 3 z) (HaarLaw.radius 3 z)}) /
        z ^ (7/2 : ℝ) -
      128 * Real.sqrt 2 * π / (105 * zetaThree) * (1 - 41 / 36 * z))
      =O[𝓝[>] 0] (fun z : ℝ => z ^ 2) := by
  have hr : 1 < 2 / Real.sqrt 3 := by
    rw [one_lt_div (by positivity : 0 < Real.sqrt 3)]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h : ∀ᶠ z : ℝ in 𝓝[>] 0, z < 2 / Real.sqrt 3 - 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.mpr hr))
  refine ((HaarLaw.three hD).const_mul_left 2).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, h] with z hz hu
  have he := HaarLaw.radius_pow (n := 3) (show 0 < z from hz)
  have hi : HaarLaw.radius 3 z ^ 3 ≤ 2 / Real.sqrt 3 := by rw [he]; linarith only [hu]
  have he6 : HaarLaw.radius 3 z ^ 6 = (1 + z) ^ 2 := by
    rw [← he, ← pow_mul]
  rw [(diagonal_iff hD (HaarLaw.radius_pos hz)).mpr hi, he6]
  unfold HaarLaw.F zetaThree
  ring

variable {f g : G 3 → Space} (hf : ∀ ω, ThreeSaturation.Frame (lattice ω) (f ω) (g ω))
    {X Y c : ℝ}

include hf

/-- The marks are arbitrary minimizing choices, even on the exceptional set. -/
theorem product (hX : X ∈ Icc (0 : ℝ) 1) (hY : Y ∈ Icc (0 : ℝ) 1) (hC : c ∈ Icc (0 : ℝ) 1) :
    let μ := HaarLaw.probability D
    μ.real {ω | ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1} = 1 / zetaThree ∧
    (μ[|{ω | ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1}]).real
      (closedBox (fun ω => (‖f ω‖ / ‖g ω‖) ^ 2) (fun ω => (‖f ω‖ * ‖g ω‖ ^ 2) ^ 2)
        (fun ω => mark (f ω) (g ω)) X Y c) = X * Y * c := by
  let _ := HaarLaw.isProbability hD
  exact ThreeCompletedLaw.product lattice (frameMean hD) covolume hf hX hY hC

theorem second (hb : 0 < b) (hb1 : b ≤ 1)
    (hX : X ∈ Icc (0 : ℝ) 1) (hY : Y ∈ Icc (0 : ℝ) 1) (hC : c ∈ Icc (0 : ℝ) 1) :
    let μ := HaarLaw.probability D
    μ.real {ω | ‖g ω‖ ≤ b} = b^6 / (2 * zetaThree) ∧
    (μ[|{ω | ‖g ω‖ ≤ b}]).real
      (closedBox (fun ω => (‖f ω‖ / ‖g ω‖) ^ 4) (fun ω => (‖g ω‖ / b) ^ 6)
        (fun ω => mark (f ω) (g ω)) X Y c) = X * Y * c := by
  let _ := HaarLaw.isProbability hD
  exact ThreeCompletedLaw.second lattice (frameMean hD) covolume hf hb hb1 hX hY hC

end
end GrossCrossings.Directional.HaarPair
