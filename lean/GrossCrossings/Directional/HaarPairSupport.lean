import GrossCrossings.Directional.HaarPairUnfold
import GrossCrossings.Directional.WindowFinalThree

/-!
# Open witnesses for Haar lattice events

The restriction of Haar measure to a chosen fundamental domain need not
have full support on the group. An open set of bases witnessing an event
of the *lattice* still gives positive probability, by right unfolding.
-/

namespace GrossCrossings.Directional.HaarPair

open MeasureTheory Filter Set HaarUnfold ThreeIncidence ThreeOpenFrames
open ThreePlaneUnique (planes)
open HaarGroup (surfaceSL)
open scoped ENNReal
noncomputable section

variable [MeasurableSpace (G 3)] [BorelSpace (G 3)] {D : Set (G 3)}
    (hD : IsFundamentalDomain (Γ 3).op D (surfaceSL 3))

include hD

/-- An open witness can lie outside the chosen fundamental domain. -/
theorem positive_event (P : Lattice → Prop) {U : Set (G 3)}
    (ho : IsOpen U) (hne : U.Nonempty) (hw : ∀ g ∈ U, P (lattice g)) :
    0 < (HaarLaw.probability D).real {g | P (lattice g)} := by
  have := HaarGroup.surfaceSL_openPos (by decide : 0 < 3)
  have := HaarGroup.surfaceSL_right (by decide : 0 < 3)
  have := HaarLaw.isProbability hD
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro hz
  rw [HaarLaw.probability, HaarEdge.normalized, Measure.smul_apply, smul_eq_mul,
    inverse_mass hD] at hz
  have hzero := (mul_eq_zero.mp hz).resolve_left ThreeZetaIntensity.primitiveIntensity_pos.ne'
  have ha : ∀ᵐ g ∂(surfaceSL 3).restrict D, ¬ P (lattice g) := by
    rw [ae_iff]
    simpa using hzero
  have hs : (∫⁻ g in D, ∑' γ : (Γ 3).op, U.indicator (1 : G 3 → ℝ≥0∞) (γ • g)
      ∂surfaceSL 3) = 0 := by
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
    filter_upwards [ha] with g hg
    have hout (γ : (Γ 3).op) : γ • g ∉ U := by
      intro h
      apply hg
      rw [lattice_mul g (⟨γ.val.unop, γ.property⟩ : Γ 3)]
      exact hw _ h
    simp only [indicator_of_notMem (hout _), tsum_zero]
  rw [right_average hD (measurable_one.indicator ho.measurableSet),
    lintegral_indicator_one ho.measurableSet] at hs
  exact (ho.measure_pos (surfaceSL 3) hne).ne' hs

/-- In dimension three the frame coordinates identify matrices with
oriented bases. -/
theorem positive_bases (P : Lattice → Prop) {U : Set Bases}
    (ho : IsOpen U) (hne : U.Nonempty)
    (hw : ∀ p ∈ U, ∀ L : Lattice, [DiscreteTopology L] → (∀ i, p.val i ∈ L) → P L) :
    0 < (HaarLaw.probability D).real {g | P (lattice g)} := by
  let p : G 3 → Bases := fun g => ⟨columns g, det_columns g⟩
  have hc : Continuous p := HaarGroup.continuous_columns.subtype_mk _
  have onto : Function.Surjective p := by
    intro v
    let g : G 3 := ⟨(axes 3).toBasis.toMatrix v.val, v.property⟩
    refine ⟨g, Subtype.ext ?_⟩
    change columns g = v.val
    funext i
    ext j
    rfl
  refine positive_event hD P (ho.preimage hc) (hne.preimage onto) ?_
  intro g hg
  apply hw (p g) hg
  intro i
  change columns g i ∈ lattice g
  rw [← basis_eq]
  exact Submodule.subset_span (mem_range_self i)

theorem positive_triple {a b : ℝ} (hab : a ≤ b) (h : 1 < a * b ^ 2) :
    0 < (HaarLaw.probability D).real {g | triple (lattice g) a b} := by
  obtain ⟨t, ht, htb, hat⟩ := exists_parameter hab h
  refine positive_bases hD (fun L => triple L a b)
    ((isOpen_strict a b).preimage (continuous_subtype_val (p := fun p => standard.det p = 1)))
    ⟨⟨diagonal t, det_diagonal (zero_lt_one.trans ht)⟩,
      diagonal_mem (zero_lt_one.trans ht) hat htb⟩ ?_
  exact fun _ hp _ _ hm => triple_of_strict hp hm

theorem positive_four {b : ℝ} (hb : 0 < b) (h : 2 / Real.sqrt 3 < b ^ 3) :
    0 < (HaarLaw.probability D).real {g | 4 ≤ (planes (lattice g) b b).ncard} := by
  let U := {p : Bases | ‖p.val 0‖ < b ∧ ‖p.val 1‖ < b ∧ ‖p.val 2‖ < b ∧
      ‖p.val 2 - p.val 1‖ < b}
  have hc (i : Fin 3) : Continuous (fun p : Bases => p.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hU : IsOpen U :=
    (isOpen_lt (hc 0).norm continuous_const).inter
      ((isOpen_lt (hc 1).norm continuous_const).inter
        ((isOpen_lt (hc 2).norm continuous_const).inter
          (isOpen_lt ((hc 2).sub (hc 1)).norm continuous_const)))
  refine positive_bases hD (fun L => 4 ≤ (planes L b b).ncard) hU
    (WindowStrict.short_hex hb h) ?_
  rintro p ⟨h₀,h₁,h₂,h₃⟩ L _ hp
  have hi : LinearIndependent ℝ p.val :=
    (standard.is_basis_iff_det.mpr (p.property.symm ▸ isUnit_one)).1
  have he : (Fin.cons (p.val 0) ![p.val 1,p.val 2] : Fin 3 → Space) = p.val := by
    funext i
    fin_cases i <;> rfl
  exact WindowStrict.four_planes (he.symm ▸ hi) (hp 1) (hp 2) (hp 0)
    h₁.le h₂.le h₀.le h₃.le

end
end GrossCrossings.Directional.HaarPair
