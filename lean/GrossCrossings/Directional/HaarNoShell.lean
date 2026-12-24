import GrossCrossings.Directional.HaarColumn
import GrossCrossings.Directional.HaarSphere

/-!
# A fixed sphere avoids every lattice point almost surely

A nonzero integral coordinate vector is a positive integer multiple of
the first column of some integral determinant-one matrix. Right invariance
and a countable intersection therefore suffice to pass from one column to
the entire lattice. The radius must be fixed before taking the null set.
-/

noncomputable section

namespace GrossCrossings.Directional.HaarNoShell

open MeasureTheory HaarUnfold WindowBasis HaarNonzero HaarPrimitive

variable {n : ℕ} [NeZero n]

/-- This includes nonprimitive points and both choices of sign. -/
theorem point {g : G (n+1)} {x : E (n+1)} (hx : x ∈ lattice g) (hx' : x ≠ 0) :
    ∃ k : ℕ+, ∃ γ : Γ (n+1), x = (k : ℝ) • columns (g * γ.val) 0 := by
  obtain ⟨v,hv⟩ := (coordinates g).surjective ⟨x,hx⟩
  have he : (coordinates g v : E (n+1)) = x := congrArg Subtype.val hv
  have hn : v ≠ 0 := by
    rintro rfl
    rw [map_zero] at he
    exact hx' he.symm
  obtain ⟨c,hc⟩ := (HaarColumn.primitiveEquiv (NeZero.pos n)).surjective
    ⟨part v,primitive_part hn⟩
  have hp : HaarStabilizer.firstCol c.out = part v := congrArg Subtype.val hc
  refine ⟨⟨content v,content_pos hn⟩,c.out,?_⟩
  rw [HaarColumn.first_column, hp, ← coordinates_apply]
  change x = (content v : ℝ) • (coordinates g (part v) : E (n+1))
  rw [Nat.cast_smul_eq_nsmul]
  change x = (↑(content v • coordinates g (part v)) : E (n+1))
  rw [← map_nsmul, recover, he]

variable [MeasurableSpace (G (n+1))]

theorem from_column {μ : Measure (G (n+1))} [μ.IsMulRightInvariant]
    (hfirst : ∀ t : ℝ, ∀ᵐ g ∂μ, ‖columns g 0‖ ≠ t)
    {b : ℝ} (hb : 0 < b) :
    ∀ᵐ g ∂μ, ∀ x ∈ lattice g, ‖x‖ ≠ b := by
  have : Countable (Γ (n+1)) := countable_group _
  have h (k : ℕ+) (γ : Γ (n+1)) :
      ∀ᵐ g ∂μ, ‖columns (g * γ.val) 0‖ ≠ b / (k : ℝ) :=
    (tendsto_smul_ae μ ((Γ _).equivOp γ)).eventually (hfirst _)
  filter_upwards [ae_all_iff.mpr (fun k => ae_all_iff.mpr (h k))] with g hg x hx he
  have hx' : x ≠ 0 := norm_pos_iff.mp (he.symm ▸ hb)
  obtain ⟨k,γ,hxk⟩ := point hx hx'
  have hk : 0 < (k : ℝ) := by positivity
  rw [hxk, norm_smul, Real.norm_eq_abs, abs_of_pos hk, mul_comm] at he
  exact hg k γ ((eq_div_iff hk.ne').mpr he)

theorem of_first (n : ℕ) [NeZero n] [MeasurableSpace (G (n+1))] [BorelSpace (G (n+1))]
    (hfirst : ∀ t : ℝ, ∀ᵐ g ∂HaarGroup.surfaceSL (n+1), ‖columns g 0‖ ≠ t)
    {b : ℝ} (hb : 0 < b) :
    ∀ᵐ g ∂HaarGroup.surfaceSL (n+1), ∀ x ∈ lattice g, ‖x‖ ≠ b := by
  have := HaarGroup.surfaceSL_right (Nat.succ_pos n)
  exact from_column hfirst hb

/-- At each fixed positive radius the sphere contains no lattice point
outside a null set of determinant-one frames. -/
theorem all (n : ℕ) [NeZero n] [MeasurableSpace (G (n+1))] [BorelSpace (G (n+1))]
    {b : ℝ} (hb : 0 < b) :
    ∀ᵐ g ∂HaarGroup.surfaceSL (n+1), ∀ x ∈ lattice g, ‖x‖ ≠ b :=
  of_first n (HaarSphere.first n) hb

end GrossCrossings.Directional.HaarNoShell
