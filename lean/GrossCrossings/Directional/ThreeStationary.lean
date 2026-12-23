import GrossCrossings.Directional.ThreeComparison

/-!
# A stationary comparison for the quotient by rotations

Right translations act on the lattice space. On shapes, a measurable
choice of representatives defines a random perturbation, and the
stationarity of its average suffices. Neither a descended group action
nor preservation of the shape measure by individual perturbations is
required. Only the lower and complementary upper cutoffs are tested.
-/

namespace GrossCrossings.Directional.ThreeStationary

open MeasureTheory ThreeComparison

noncomputable section

variable {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace G]
    {μ ν : Measure X} {ρ : Measure Y} {π : Measure G}
    {act : X → G → X} {full : Y → G → Y} {q : Y → X} {s : X → Y}
    {U V F D : X → ℝ} {B H ε τ : ℝ}

/-- Stationarity concerns the average over the perturbation kernel. -/
def Stationary (μ : Measure X) (π : Measure G) (act : X → G → X) (B : ℝ) : Prop :=
  ∀ W : X → ℝ, Test B W → (∫ x, smooth π act W x ∂μ) = ∫ x, W x ∂μ

private theorem pull_integral (hq : MeasurePreserving q ρ μ)
    {f : X → ℝ} (hf : Integrable f μ) :
    (∫ y, f (q y) ∂ρ) = ∫ x, f x ∂μ := by
  have hm : AEStronglyMeasurable f (ρ.map q) := by
    rw [hq.map_eq]
    exact hf.aestronglyMeasurable
  rw [← integral_map hq.measurable.aemeasurable hm, hq.map_eq]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure π]

/-- Stationarity descends whenever the averaged perturbation commutes with
pullback. The pointwise preservation assumption is made upstairs only. -/
theorem stationary_of_lift (hq : MeasurePreserving q ρ μ)
    (ha : Measurable (Function.uncurry act))
    (hf : Measurable (Function.uncurry full))
    (hinv : ∀ᵐ g ∂π, MeasurePreserving (fun y => full y g) ρ ρ)
    (hlift : ∀ W : X → ℝ, Test B W →
      (smooth π act W) ∘ q = smooth π full (W ∘ q)) :
    Stationary μ π act B := by
  intro W hW
  calc
    _ = ∫ y, ((smooth π act W) ∘ q) y ∂ρ :=
      (pull_integral hq (hW.smooth_integrable ha π μ)).symm
    _ = ∫ y, smooth π full (W ∘ q) y ∂ρ := by rw [hlift W hW]
    _ = ∫ y, W (q y) ∂ρ := smooth_integral (hW.comp hq.measurable) hf hinv
    _ = _ := pull_integral hq (hW.integrable μ)

/-- Perturb a representative, then project. This need not be an action. -/
def perturb (q : Y → X) (s : X → Y) (full : Y → G → Y) (x : X) (g : G) : X :=
  q (full (s x) g)

theorem perturb_measurable (hq : Measurable q) (hs : Measurable s)
    (hf : Measurable (Function.uncurry full)) :
    Measurable (Function.uncurry (perturb q s full)) :=
  hq.comp (hf.comp ((hs.comp measurable_fst).prodMk measurable_snd))

section Rotations

variable [Group G] {K : Set G}

/-- If two representatives differ by a rotation k, the corresponding
integrals are related by g ↦ kgk⁻¹. The quotient by rotations is used only via
the orbit condition and invariance under these rotations. -/
theorem lift_of_conjugation (hq : Measurable q)
    (hf : Measurable (Function.uncurry full))
    (hmul : ∀ y a g, full (full y a) g = full y (a * g))
    (horbit : ∀ y, ∃ k ∈ K, s (q y) = full y k)
    (hrot : ∀ y, ∀ k ∈ K, q (full y k) = q y)
    (hconj : ∀ k ∈ K, MeasurePreserving (fun g => k * g * k⁻¹) π π)
    (W : X → ℝ) (hW : Test B W) :
    (smooth π (perturb q s full) W) ∘ q = smooth π full (W ∘ q) := by
  funext y
  obtain ⟨k, hk, hy⟩ := horbit y
  have htest : Test B (fun g => W (q (full y g))) :=
    (hW.comp hq).comp (hf.comp (measurable_const.prodMk measurable_id))
  change (∫ g, W (q (full (s (q y)) g)) ∂π) = ∫ g, W (q (full y g)) ∂π
  rw [hy, ← pull_integral (hconj k hk) (htest.integrable π)]
  apply integral_congr_ae
  filter_upwards with g
  have he : full (full y (k * g * k⁻¹)) k = full (full y k) g := by
    rw [hmul, hmul, inv_mul_cancel_right]
  rw [← he, hrot _ k hk]

/-- Haar invariance on lattices and conjugation invariance of the kernel
imply stationarity on shapes for any measurable choice of representatives. -/
theorem stationary_of_conjugation (hq : MeasurePreserving q ρ μ)
    (hs : Measurable s) (hf : Measurable (Function.uncurry full))
    (hmul : ∀ y a g, full (full y a) g = full y (a * g))
    (horbit : ∀ y, ∃ k ∈ K, s (q y) = full y k)
    (hrot : ∀ y, ∀ k ∈ K, q (full y k) = q y)
    (hconj : ∀ k ∈ K, MeasurePreserving (fun g => k * g * k⁻¹) π π)
    (hinv : ∀ᵐ g ∂π, MeasurePreserving (fun y => full y g) ρ ρ) :
    Stationary μ π (perturb q s full) B :=
  stationary_of_lift hq (perturb_measurable hq.measurable hs hf) hf hinv
    (lift_of_conjugation hq.measurable hf hmul horbit hrot hconj)

end Rotations

variable [IsProbabilityMeasure ν]

/-- A single, one-sided estimate suffices for the lower comparison. -/
theorem lower (hB : 0 ≤ B) (hD : Measurable D)
    (ha : Measurable (Function.uncurry act)) (hstat : Stationary μ π act B)
    (htail : μ.real {x | H < D x} ≤ τ)
    (hU : Test B U) (hF : Test B F)
    (hlo : ∀ x, ∀ᵐ g ∂π, U (act x g) ≤ F x)
    (hdisc : (∫ x, smooth π act (cut D H U) x ∂μ) -
      (∫ x, smooth π act (cut D H U) x ∂ν) ≤ B * ε) :
    (∫ x, U x ∂μ) - B * (τ + ε) ≤ ∫ x, F x ∂ν := by
  have hcut := (cut_loss (μ := μ) hU hB hD H).trans
    (mul_le_mul_of_nonneg_left htail hB)
  rw [hstat _ (hU.cut hB hD H)] at hdisc
  have hl := integral_mono ((hU.cut hB hD H).smooth_integrable ha π ν)
    (hF.integrable ν) (minorant hU hF hB hD ha hlo H)
  rw [mul_add]
  linarith only [hcut, hdisc, hl]

/-- Two one-sided discrepancies, for the contracted test and the complement
of the expanded test. Both truncations occur before smoothing. -/
theorem two_tests (hB : 0 ≤ B) (hD : Measurable D)
    (ha : Measurable (Function.uncurry act)) (hstat : Stationary μ π act B)
    (htail : μ.real {x | H < D x} ≤ τ)
    (hU : Test B U) (hF : Test B F) (hV : Test B V)
    (hsand : ∀ x, ∀ᵐ g ∂π, U (act x g) ≤ F x ∧ F x ≤ V (act x g))
    (hdisc : ∀ W : X → ℝ, W = U ∨ W = (fun x => B - V x) → Test B W →
      (∫ x, smooth π act (cut D H W) x ∂μ) -
      (∫ x, smooth π act (cut D H W) x ∂ν) ≤ B * ε) :
    (∫ x, U x ∂μ) - B * (τ + ε) ≤ (∫ x, F x ∂ν) ∧
    (∫ x, F x ∂ν) ≤ (∫ x, V x ∂μ) + B * (τ + ε) := by
  constructor
  · exact lower hB hD ha hstat htail hU hF
      (fun x => (hsand x).mono fun _ h => h.1) (hdisc U (.inl rfl) hU)
  · have he : ∀ x, ∀ᵐ g ∂π, B - V (act x g) ≤ B - F x := by
      intro x
      filter_upwards [hsand x] with g hg using sub_le_sub_left hg.2 B
    have h := lower hB hD ha hstat htail hV.compl hF.compl he
      (hdisc _ (.inr rfl) hV.compl)
    rw [integral_sub (integrable_const _) (hV.integrable μ),
      integral_sub (integrable_const _) (hF.integrable ν)] at h
    simp only [integral_const, probReal_univ, one_smul] at h
    linarith only [h]

variable [TopologicalSpace X] [T2Space X]

/-- The compact-support comparison with stationarity and only two tests. -/
theorem comparison (hB : 0 ≤ B) (hD : Measurable D)
    (ha : Measurable (Function.uncurry act)) (hstat : Stationary μ π act B)
    (hk : IsCompact {x | D x ≤ 2 * H})
    (hmove : ∀ x, ∀ᵐ g ∂π, D (act x g) ≤ H → D x ≤ 2 * H)
    (htail : μ.real {x | H < D x} ≤ τ)
    (hU : Test B U) (hF : Test B F) (hV : Test B V)
    (hsand : ∀ x, ∀ᵐ g ∂π, U (act x g) ≤ F x ∧ F x ≤ V (act x g))
    (hcompact : ∀ W : X → ℝ, W = U ∨ W = (fun x => B - V x) → Test B W →
      HasCompactSupport (smooth π act (cut D H W)) →
      |(∫ x, smooth π act (cut D H W) x ∂ν) -
       (∫ x, smooth π act (cut D H W) x ∂μ)| ≤ B * ε) :
    (∫ x, U x ∂μ) - B * (τ + ε) ≤ (∫ x, F x ∂ν) ∧
    (∫ x, F x ∂ν) ≤ (∫ x, V x ∂μ) + B * (τ + ε) := by
  apply two_tests hB hD ha hstat htail hU hF hV hsand
  intro W hw hW
  exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le
    (hcompact W hw hW (compact_cut hk hmove W)))

/-- Effective comparison. The norm hypothesis only concerns the two
admissible compact smoothings, even when the space is not a group quotient. -/
theorem comparison_of_sobolev
    (d : ℕ) (κ δ p cTail cNorm cEq : ℝ)
    (admissible : (X → ℝ) → Prop) (N : (X → ℝ) → ℝ)
    (hB : 0 ≤ B) (hc : 0 ≤ cEq) (hp : 0 < p)
    (hD : Measurable D) (ha : Measurable (Function.uncurry act))
    (hstat : Stationary μ π act B)
    (hk : IsCompact {x | D x ≤ 2 * H})
    (hmove : ∀ x, ∀ᵐ g ∂π, D (act x g) ≤ H → D x ≤ 2 * H)
    (hU : Test B U) (hF : Test B F) (hV : Test B V)
    (hsand : ∀ x, ∀ᵐ g ∂π, U (act x g) ≤ F x ∧ F x ≤ V (act x g))
    (htail : μ.real {x | H < D x} ≤ Real.log (2 * H) * (cTail / H ^ 2))
    (hnorm : ∀ W : X → ℝ, W = U ∨ W = (fun x => B - V x) → Test B W →
      admissible (smooth π act (cut D H W)) ∧
      N (smooth π act (cut D H W)) ≤
        B * (cNorm * (δ ^ d)⁻¹ * H ^ (d - 1) * Real.log (2 * H)))
    (heq : ∀ f : X → ℝ, HasCompactSupport f → admissible f →
      |(∫ x, f x ∂ν) - (∫ x, f x ∂μ)| ≤ cEq * p ^ (-κ) * N f) :
    let E := Real.log (2 * H) *
      (cTail / H ^ 2 + cEq * cNorm * p ^ (-κ) * (δ ^ d)⁻¹ * H ^ (d - 1))
    (∫ x, U x ∂μ) - B * E ≤ (∫ x, F x ∂ν) ∧
    (∫ x, F x ∂ν) ≤ (∫ x, V x ∂μ) + B * E := by
  dsimp only
  rw [mul_add (Real.log (2 * H))]
  apply comparison hB hD ha hstat hk hmove htail hU hF hV hsand
  intro W hw hW hsupp
  obtain ⟨hreg, hsize⟩ := hnorm W hw hW
  have hr : 0 ≤ cEq * p ^ (-κ) := mul_nonneg hc (Real.rpow_nonneg hp.le _)
  refine (heq _ hsupp hreg).trans ?_
  exact (mul_le_mul_of_nonneg_left hsize hr).trans_eq (by ring)

end

end GrossCrossings.Directional.ThreeStationary
