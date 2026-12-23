import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counting planes with multiplicity

The probability of at least one qualifying plane is bounded by the average
number of ordered reduced primitive frames divided by four. The gap is the
integral of the number of additional planes. All counts are natural numbers.
Exceptional frames on a null set can be ignored. The geometric frame mean
and the determinant and open-set arguments are separate inputs.
-/

namespace GrossCrossings.Directional.ThreePlaneCount

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {N F : Ω → ℕ}

/-- Excess multiplicity, including when the count vanishes. -/
theorem excess (hN : Measurable N) (hi : Integrable (fun ω => (N ω : ℝ)) μ) :
    Integrable (fun ω => ((N ω - 1 : ℕ) : ℝ)) μ ∧
    (∫ ω, ((N ω - 1 : ℕ) : ℝ) ∂μ) =
      (∫ ω, (N ω : ℝ) ∂μ) - μ.real {ω | 1 ≤ N ω} := by
  have hs : MeasurableSet {ω | 1 ≤ N ω} := measurableSet_le measurable_const hN
  have hs' : Integrable ({ω | 1 ≤ N ω}.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have h : (fun ω => ((N ω - 1 : ℕ) : ℝ)) =
      fun ω => (N ω : ℝ) - {ω | 1 ≤ N ω}.indicator (1 : Ω → ℝ) ω := by
    funext ω
    by_cases hω : 1 ≤ N ω
    · simp [Set.indicator, hω, Nat.cast_sub hω]
    · have hz : N ω = 0 := by omega
      simp [Set.indicator, hz]
  rw [h, integral_sub hi hs', integral_indicator_one hs]
  exact ⟨hi.sub hs', rfl⟩

/-- The gap dominates the probability of at least two distinct planes. -/
theorem two_le_gap (hN : Measurable N) (hi : Integrable (fun ω => (N ω : ℝ)) μ) :
    μ.real {ω | 2 ≤ N ω} ≤ (∫ ω, (N ω : ℝ) ∂μ) - μ.real {ω | 1 ≤ N ω} := by
  have hs : MeasurableSet {ω | 2 ≤ N ω} := measurableSet_le measurable_const hN
  obtain ⟨hint, h⟩ := excess hN hi
  rw [← h, ← integral_indicator_one hs]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hs) hint ?_
  intro ω
  change {ω | 2 ≤ N ω}.indicator (1 : Ω → ℝ) ω ≤ ((N ω - 1 : ℕ) : ℝ)
  by_cases hω : 2 ≤ N ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω | 2 ≤ N ω} from hω)]
    change (1 : ℝ) ≤ _
    exact_mod_cast (show 1 ≤ N ω - 1 by omega)
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | 2 ≤ N ω} from hω)]
    exact Nat.cast_nonneg _

/-- Equality forces counts zero or one almost everywhere, and conversely. -/
theorem eq_iff (hN : Measurable N) (hi : Integrable (fun ω => (N ω : ℝ)) μ) :
    μ.real {ω | 1 ≤ N ω} = (∫ ω, (N ω : ℝ) ∂μ) ↔
      ∀ᵐ ω ∂μ, N ω = 0 ∨ N ω = 1 := by
  obtain ⟨hint, h⟩ := excess hN hi
  have hn : 0 ≤ (fun ω => ((N ω - 1 : ℕ) : ℝ)) := fun ω => Nat.cast_nonneg _
  rw [eq_comm, ← sub_eq_zero, ← h, integral_eq_zero_iff_of_nonneg hn hint]
  constructor
  · intro hz
    filter_upwards [hz] with ω hω
    change ((N ω - 1 : ℕ) : ℝ) = 0 at hω
    have : N ω - 1 = 0 := by exact_mod_cast hω
    omega
  · intro hz
    filter_upwards [hz] with ω hω
    change ((N ω - 1 : ℕ) : ℝ) = 0
    rcases hω with hω | hω <;> simp [hω]

/-- Strictness is equivalent to positive mass of the multiple-plane event. -/
theorem lt_iff (hN : Measurable N) (hi : Integrable (fun ω => (N ω : ℝ)) μ) :
    μ.real {ω | 1 ≤ N ω} < (∫ ω, (N ω : ℝ) ∂μ) ↔
      0 < μ.real {ω | 2 ≤ N ω} := by
  constructor
  · intro h
    have hn := mt (eq_iff hN hi).mpr h.ne
    rw [ae_iff] at hn
    have hset : {ω | ¬(N ω = 0 ∨ N ω = 1)} = {ω | 2 ≤ N ω} := by
      ext ω
      change (¬(N ω = 0 ∨ N ω = 1)) ↔ 2 ≤ N ω
      omega
    rw [hset] at hn
    exact ENNReal.toReal_pos hn (measure_ne_top μ _)
  · intro h
    exact sub_pos.mp (lt_of_lt_of_le h (two_le_gap hN hi))

/-- Count the reduced frames by their underlying plane. The fiber size
is the number of ordered sign choices after fixing the order by length. -/
theorem four_frames {A B : Type*} [DecidableEq B]
    (frames : Finset A) (planes : Finset B) (span : A → B)
    (hmap : Set.MapsTo span (↑frames : Set A) (↑planes : Set B))
    (hfiber : ∀ b ∈ planes, (frames.filter fun a => span a = b).card = 4) :
    frames.card = 4 * planes.card := by
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc
    _ = ∑ _b ∈ planes, 4 := Finset.sum_congr rfl hfiber
    _ = _ := by simp [Nat.mul_comm]

omit [IsFiniteMeasure μ] in
/-- Frame integrability suffices because the fourfold identity holds almost surely. -/
theorem frame_mean (hF : Integrable (fun ω => (F ω : ℝ)) μ)
    (hfour : ∀ᵐ ω ∂μ, F ω = 4 * N ω) :
    Integrable (fun ω => (N ω : ℝ)) μ ∧
    (∫ ω, (N ω : ℝ) ∂μ) = (∫ ω, (F ω : ℝ) ∂μ) / 4 := by
  have h : (fun ω => (F ω : ℝ) / 4) =ᵐ[μ] (fun ω => (N ω : ℝ)) := by
    filter_upwards [hfour] with ω hω
    norm_num [hω]
  exact ⟨(hF.div_const 4).congr h, (integral_congr_ae h.symm).trans (integral_div _ _)⟩

/-- Plane probability compared to the ordered frame mean divided by four. -/
theorem frame_law (hN : Measurable N) (hF : Integrable (fun ω => (F ω : ℝ)) μ)
    (hfour : ∀ᵐ ω ∂μ, F ω = 4 * N ω) :
    μ.real {ω | 1 ≤ N ω} ≤ (∫ ω, (F ω : ℝ) ∂μ) / 4 ∧
    (μ.real {ω | 1 ≤ N ω} = (∫ ω, (F ω : ℝ) ∂μ) / 4 ↔
      ∀ᵐ ω ∂μ, N ω = 0 ∨ N ω = 1) ∧
    (μ.real {ω | 1 ≤ N ω} < (∫ ω, (F ω : ℝ) ∂μ) / 4 ↔
      0 < μ.real {ω | 2 ≤ N ω}) := by
  obtain ⟨hi, hmean⟩ := frame_mean hF hfour
  rw [← hmean]
  exact ⟨sub_nonneg.mp (measureReal_nonneg.trans (two_le_gap hN hi)),
    eq_iff hN hi, lt_iff hN hi⟩

omit [IsFiniteMeasure μ] in
/-- The factor four holds away from an exceptional null set of frames.
Both finite sets and the underlying-plane map may vary with the sample. -/
theorem four_frames_ae {A B : Type*} [DecidableEq B]
    (frames : Ω → Finset A) (planes : Ω → Finset B) (span : Ω → A → B)
    (h : ∀ᵐ ω ∂μ, Set.MapsTo (span ω) (↑(frames ω) : Set A) (↑(planes ω) : Set B) ∧
      ∀ b ∈ planes ω, ((frames ω).filter fun a => span ω a = b).card = 4) :
    ∀ᵐ ω ∂μ, (frames ω).card = 4 * (planes ω).card := by
  filter_upwards [h] with ω hω
  exact four_frames (frames ω) (planes ω) (span ω) hω.1 hω.2

/-- The final probability implication for the joint lower tail. The inputs
are the geometric event, the frame mean, the almost-sure determinant
obstruction (including null boundary ties), and a positive-mass set of
two-plane examples above the boundary. -/
theorem joint_law {a b Z : ℝ} {E : Set Ω}
    (hN : Measurable N) (hF : Integrable (fun ω => (F ω : ℝ)) μ)
    (hfour : ∀ᵐ ω ∂μ, F ω = 4 * N ω)
    (hevent : ∀ᵐ ω ∂μ, ω ∈ E ↔ 1 ≤ N ω)
    (hmean : (∫ ω, (F ω : ℝ) ∂μ) / 4 = (3*a^4*b^2/2 - a^6) / Z)
    (hdet : ∀ᵐ ω ∂μ, 2 ≤ N ω → 1 < a * b^2)
    (hopen : 1 < a * b^2 → ∃ U : Set Ω, 0 < μ.real U ∧ U ⊆ {ω | 2 ≤ N ω}) :
    μ.real E ≤ (3*a^4*b^2/2 - a^6) / Z ∧
    (μ.real E = (3*a^4*b^2/2 - a^6) / Z ↔ a * b^2 ≤ 1) ∧
    (μ.real E < (3*a^4*b^2/2 - a^6) / Z ↔ 1 < a * b^2) := by
  have hset : E =ᵐ[μ] {ω | 1 ≤ N ω} := by
    filter_upwards [hevent] with ω hω
    exact propext hω
  obtain ⟨hle, heq, hlt⟩ := frame_law hN hF hfour
  have hsmall (hs : a * b^2 ≤ 1) :
      μ.real {ω | 1 ≤ N ω} = (∫ ω, (F ω : ℝ) ∂μ) / 4 := by
    apply heq.mpr
    filter_upwards [hdet] with ω hω
    have : ¬2 ≤ N ω := fun h => (not_lt_of_ge hs) (hω h)
    omega
  have hlarge (hl : 1 < a * b^2) :
      μ.real {ω | 1 ≤ N ω} < (∫ ω, (F ω : ℝ) ∂μ) / 4 := by
    obtain ⟨U, hu, hsub⟩ := hopen hl
    exact hlt.mpr (hu.trans_le (measureReal_mono hsub))
  rw [measureReal_congr hset, ← hmean]
  exact ⟨hle, ⟨fun h => le_of_not_gt fun hl => (hlarge hl).ne h, hsmall⟩,
    ⟨fun h => lt_of_not_ge fun hs => h.ne (hsmall hs), hlarge⟩⟩

end GrossCrossings.Directional.ThreePlaneCount
