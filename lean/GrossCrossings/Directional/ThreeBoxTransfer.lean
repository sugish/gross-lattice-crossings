import GrossCrossings.Directional.ThreeBoxLoss
import GrossCrossings.Directional.ThreeBoxRate
import GrossCrossings.Directional.ThreeBoxComplement
import GrossCrossings.Directional.ThreeComparison
import GrossCrossings.Directional.ThreeShrinking

/-!
# A finite marked-box discrepancy bound

Theorem 4.3 of *Two short directions in Gross lattices*, from explicit
reference, transport and analytic inputs. The conditioning event is S,
the three marks are Z, and W selects the good reference pairs.
The arithmetic probability may have atoms on any of the six faces.
-/

namespace GrossCrossings.Directional.ThreeBoxTransfer

open MeasureTheory Set ThreeBoxComplement ThreeComparison ThreeShrinking
noncomputable section

variable {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]

def core (B : Box) (δ : ℝ) : Set Point :=
  ThreeBoxLoss.innerBox B.x.lo B.x.hi B.y.lo B.y.hi B.z.lo B.z.hi δ

theorem core_measurable (B : Box) (δ : ℝ) : MeasurableSet (core B δ) :=
  ThreeBoxLoss.measurable_innerBox _ _ _ _ _ _ _

theorem core_subset (B : Box) {δ : ℝ} (hδ : 0 ≤ δ) :
    core B δ ⊆ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hi (s : I) {w z : ℝ} (hw : 0 ≤ w) (hz : z ∈ Ioc (s.lo + w) (s.hi - w)) :
      z ∈ Icc (0 : ℝ) 1 :=
    ⟨(add_nonneg s.h0 hw).trans hz.1.le, hz.2.trans ((sub_le_self _ hw).trans s.h1)⟩
  rintro z ⟨hr, hq, hu⟩
  exact ⟨hi B.x (by positivity) hr, hi B.y (by positivity) hq, hi B.z (by positivity) hu⟩

theorem core_loss (B : Box) {δ : ℝ} (hδ : 0 ≤ δ) :
    B.vol - 320 * δ ≤ volume.real (core B δ) :=
  ThreeBoxLoss.box_loss B.x.h0 B.x.hle B.x.h1 B.y.h0 B.y.hle B.y.h1
    B.z.h0 B.z.hle B.z.h1 hδ

variable {ν μ : Measure X} {S W : Set X} {Z : X → Point}
  {m ε : ℝ}

/-- Push forward only the mass in S. No independence of the marks is required. -/
theorem push_mass (ν : Measure X) (S : Set X) (hZ : Measurable Z)
    {A : Set Point} (hA : MeasurableSet A) :
    ((ν.restrict S).map Z).real A = ν.real (S ∩ Z ⁻¹' A) := by
  rw [Measure.real_def, Measure.map_apply hZ hA, Measure.restrict_apply (hZ hA),
    inter_comm, Measure.real_def]

/-- For every choice of faces, a common lower estimate for open boxes
and a two-sided estimate on the total suffice. -/
theorem from_open [IsFiniteMeasure ν] (hZ : Measurable Z) (hm : 0 < m)
    (he : 0 ≤ ε ∧ ε ≤ 1 / 2)
    (hT : m * (1 - ε) ≤ ν.real S ∧ ν.real S ≤ m * (1 + ε))
    (hopen : ∀ A : Box, m * (A.vol - ε) ≤ ν.real (S ∩ Z ⁻¹' A.interior))
    (B : Box) (C : Set Point) (hlo : B.interior ⊆ C) (hhi : C ⊆ B.closed) :
    |ν.real (S ∩ Z ⁻¹' C) / ν.real S - B.vol| ≤ 7 * ε := by
  have low (i : Fin 6) :
      m * ((B.side i).vol - ε) ≤ ((ν.restrict S).map Z).real (B.side i).interior := by
    rw [push_mass ν S hZ (B.side i).measurableSet_interior]
    exact hopen _
  have hu := upper ((ν.restrict S).map Z) B m ε low
  rw [push_mass ν S hZ B.measurableSet_closed, push_mass ν S hZ MeasurableSet.univ,
    preimage_univ, inter_univ] at hu
  refine ThreeBoxRate.box_rate hm ⟨B.vol_nonneg, B.vol_le_one⟩ he hT ⟨?_, ?_⟩
    (measureReal_mono inter_subset_left)
  · exact (hopen B).trans (measureReal_mono (inter_subset_inter_right _ (preimage_mono hlo)))
  · exact (measureReal_mono (inter_subset_inter_right _ (preimage_mono hhi))).trans hu

theorem event_test {s : Set X} (hs : MeasurableSet s) :
    Test 1 (s.indicator (1 : X → ℝ)) := by
  refine ⟨measurable_one.indicator hs, fun x => ?_⟩
  by_cases hx : x ∈ s <;> simp [hx]

variable [TopologicalSpace X] [T2Space X]
  {π : Measure G} {act : X → G → X} {D : X → ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
  {H τ E d η K : ℝ}

/-- Analytic and geometric hypotheses are separated. The reference law is
needed only on the good locus W, while the denominator counts all of S.
The same constant K bounds the errors for the ball and for the cutoffs. -/
theorem discrepancy (hd : 0 ≤ d) (hη : 0 < η) (hm : 0 < m) (hK : 0 ≤ K)
    (hs : width d η m ≤ 1 / 10) (hsmall : (320 + K) * width d η m ≤ 1 / 2)
    (hS : MeasurableSet S) (hW : MeasurableSet W) (hZ : Measurable Z)
    (hball : Sandwich d K η m (ν.real S) (width d η m))
    (href : ∀ A : Set Point, MeasurableSet A →
      A ⊆ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) →
      μ.real (W ∩ Z ⁻¹' A) = m * volume.real A)
    (htransport : ∀ B : Box, ∀ x, ∀ᵐ h ∂π,
      act x h ∈ W ∩ Z ⁻¹' core B (width d η m) → x ∈ S ∩ Z ⁻¹' B.interior)
    (hD : Measurable D) (ha : Measurable (Function.uncurry act))
    (hinv : ∀ᵐ h ∂π, MeasurePreserving (fun x => act x h) μ μ)
    (hk : IsCompact {x | D x ≤ 2 * H})
    (hmove : ∀ x, ∀ᵐ h ∂π, D (act x h) ≤ H → D x ≤ 2 * H)
    (htail : μ.real {x | H < D x} ≤ τ)
    (herr : τ + E ≤ K * (η * width d η m ^ (-loss d)))
    (hcompact : ∀ A : Box,
      let U := (W ∩ Z ⁻¹' core A (width d η m)).indicator (1 : X → ℝ)
      HasCompactSupport (smooth π act (cut D H U)) →
      |(∫ x, smooth π act (cut D H U) x ∂ν) -
       (∫ x, smooth π act (cut D H U) x ∂μ)| ≤ E)
    (B : Box) (C : Set Point) (hlo : B.interior ⊆ C) (hhi : C ⊆ B.closed) :
    0 < ν.real S ∧
    |ν.real (S ∩ Z ⁻¹' C) / ν.real S - B.vol| ≤ 7 * ((320 + K) * width d η m) := by
  have hw : 0 < width d η m := width_pos hη hm
  have hb := relative_bound hd hη hm hs hball
  have hT : m * (1 - (320 + K) * width d η m) ≤ ν.real S ∧
      ν.real S ≤ m * (1 + (320 + K) * width d η m) := by
    have hl := (le_div_iff₀ hm).mp (show 1 - (320 + K) * width d η m ≤ ν.real S / m by
      linarith only [(abs_le.mp hb).1, hw])
    have hu := (div_le_iff₀ hm).mp (show ν.real S / m ≤ 1 + (320 + K) * width d η m by
      linarith only [(abs_le.mp hb).2, hw])
    exact ⟨by rwa [mul_comm], by rwa [mul_comm]⟩
  refine ⟨lt_of_lt_of_le (mul_pos hm (by linarith only [hsmall])) hT.1,
    from_open hZ hm ⟨by positivity, hsmall⟩ hT ?_ B C hlo hhi⟩
  intro A
  have hi := hW.inter (hZ (core_measurable A (width d η m)))
  have ho := hS.inter (hZ A.measurableSet_interior)
  have hl := compare_lower (μ := μ) (ν := ν) (ε := E) zero_le_one hD ha hinv hk hmove
    htail (event_test hi) (event_test ho) (by
      intro x
      filter_upwards [htransport A x] with h hh
      by_cases hx : act x h ∈ W ∩ Z ⁻¹' core A (width d η m)
      · simp [hx, hh hx]
      · simp only [indicator_of_notMem hx]
        exact ((event_test ho).bounds x).1)
    (fun hc => by simpa only [one_mul] using hcompact A hc)
  rw [integral_indicator_one hi, integral_indicator_one ho,
    href _ (core_measurable _ _) (core_subset _ hw.le), one_mul] at hl
  rw [balance hd hη hm] at herr
  linarith only [hl, herr, mul_le_mul_of_nonneg_left (core_loss A hw.le) hm.le]

end

end GrossCrossings.Directional.ThreeBoxTransfer
