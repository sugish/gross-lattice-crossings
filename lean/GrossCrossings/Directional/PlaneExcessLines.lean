import GrossCrossings.Directional.PlaneExcessColumns
import GrossCrossings.Directional.PlaneExcessLaw

/-! # Mean number of short unoriented lines

The sign quotient is pointwise. In particular the formula includes
lattices of rank less than three inside the test ball.
-/
namespace GrossCrossings.Directional.PlaneExcess
open MeasureTheory ThreeNull HaarUnfold HaarPrimitive HaarNonzero Set ThreeZetaIntensity
open HaarGroup (surfaceSL)
open scoped ENNReal Real
noncomputable section

variable {g : G 3} {b : ℝ}

theorem lines_eq (L : Submodule ℤ E) (b : ℝ) : Five.shortLines L b = ExcessCount.lines L b := by
  ext P
  constructor
  · rintro ⟨v,hv,h,rfl⟩
    exact ⟨v,v.property,fun hz => hv (Subtype.ext hz),h,rfl⟩
  rintro ⟨v,hv,hne,h,rfl⟩
  exact ⟨⟨v,hv⟩,fun hz => hne (congrArg Subtype.val hz),h,rfl⟩

private def flip (v : small g b) : small g b := by
  refine ⟨⟨-v.val.val,?_⟩,?_⟩
  · simpa [Primitive,content] using v.val.property
  · change ‖vec g (-v.val.val)‖ ≤ b
    rw [show vec g (-v.val.val) = -vec g v.val.val by simp [vec],norm_neg]
    exact v.property

private theorem flip_ne (v : small g b) : flip v ≠ v := by
  intro he
  have h : -v.val.val = v.val.val := congrArg (fun u : small g b => u.val.val) he
  apply v.val.property.ne_zero
  funext i
  have hi : -v.val.val i = v.val.val i := congrFun h i
  change v.val.val i = 0
  omega

private theorem flip_line (v : small g b) : toLine (flip v) = toLine v :=
  Subtype.ext (ray_neg g v.val.val)

/-- Both signs of a primitive column and no further column give the same line. -/
def signEquiv (g : G 3) (b : ℝ) : (Bool × Five.shortLines (lattice g) b) ≃ small g b := by
  choose pick hp using line_surj g b
  let f (s : Bool × Five.shortLines (lattice g) b) :=
    if s.1 then flip (pick s.2) else pick s.2
  have hf (s : Bool × Five.shortLines (lattice g) b) : toLine (f s) = s.2 := by
    unfold f
    split
    · rw [flip_line,hp]
    exact hp _
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨i,P⟩ ⟨j,Q⟩ he
    have hPQ : P = Q := (hf (i,P)).symm.trans ((congrArg toLine he).trans (hf (j,Q)))
    subst Q
    cases i <;> cases j <;> first | rfl | exact (flip_ne _ he).elim | exact (flip_ne _ he.symm).elim
  intro v
  let P := toLine v
  have he : ray g v.val.val = ray g (pick P).val.val := congrArg Subtype.val (hp P).symm
  rcases ray_sign (pick P).val.property v.val.property he with h | h
  · exact ⟨(false,P), Subtype.ext (Subtype.ext h.symm)⟩
  exact ⟨(true,P), Subtype.ext (Subtype.ext h.symm)⟩

theorem primitive_eq (g : G 3) (b : ℝ) :
    HaarRadialSum.primitiveSum b g = ((2 * (Five.shortLines (lattice g) b).ncard : ℕ) : ℝ≥0∞) := by
  have : Finite (small g b) := finite_small g b
  calc
    _ = ∑' v : {v : Column // Primitive v}, (small g b).indicator 1 v := by
      apply tsum_congr
      intro v
      have he : v ∈ small g b ↔ WithLp.toLp 2 (g.val.mulVec (fun i => (v.val i : ℝ))) ∈
          Metric.closedBall (0 : E) b := by
        change ‖(coordinates g v.val : E)‖ ≤ b ↔ _
        rw [coordinates_apply,mem_closedBall_zero_iff]
      by_cases h : v ∈ small g b
      · rw [indicator_of_mem h,indicator_of_mem (he.mp h),Pi.one_apply,Pi.one_apply]
      rw [indicator_of_notMem h,indicator_of_notMem (mt he.mpr h)]
    _ = ∑' _ : small g b, (1 : ℝ≥0∞) :=
      (tsum_subtype (small g b) (1 : {v : Column // Primitive v} → ℝ≥0∞)).symm
    _ = (Nat.card (small g b) : ℝ≥0∞) := by
      rw [ENNReal.tsum_one, ENat.card_eq_coe_natCard, ENat.toENNReal_coe]
    _ = _ := by
      rw [← Nat.card_congr (signEquiv g b),Nat.card_prod,Nat.card_coe_set_eq]
      simp

variable [MeasurableSpace (G 3)] [BorelSpace (G 3)] {D : Set (G 3)}

/-- Every real short line has weight one. -/
theorem line_mean (hD : IsFundamentalDomain (Γ 3).op D (surfaceSL 3)) (hb : 0 < b) :
    Integrable (fun g => ((Five.shortLines (lattice g) b).ncard : ℝ)) (HaarLaw.probability D) ∧
      (∫ g, ((Five.shortLines (lattice g) b).ncard : ℝ) ∂HaarLaw.probability D) =
        2 * π * b^3 / (3 * zetaThree) := by
  let F : G 3 → ℝ≥0∞ := HaarRadialSum.primitiveSum b
  let N (g : G 3) := ((Five.shortLines (lattice g) b).ncard : ℝ)
  have hi : Measurable F := HaarRadialSum.measurable_primitive b
  have ht : ∀ᵐ g ∂HaarLaw.probability D, F g < ∞ := Filter.Eventually.of_forall fun g => by
    rw [show F g = _ from primitive_eq g b]
    exact ENNReal.natCast_lt_top _
  have he : N = fun g => (F g).toReal / 2 := by
    funext g
    unfold N F
    rw [primitive_eq,ENNReal.toReal_natCast,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have h₃ := zetaThree_pos
  have hM : (∫ g, N g ∂HaarLaw.probability D) = 2 * π * b^3 / (3 * zetaThree) := by
    rw [he,integral_div,integral_toReal hi.aemeasurable ht]
    unfold F
    rw [primitive_mean hD hb.le,ENNReal.toReal_ofReal (by positivity)]
    ring
  refine ⟨?_,hM⟩
  change Integrable N (HaarLaw.probability D)
  by_contra h
  exact (hM.trans_ne (by positivity)) (integral_undef h)

end
end GrossCrossings.Directional.PlaneExcess
