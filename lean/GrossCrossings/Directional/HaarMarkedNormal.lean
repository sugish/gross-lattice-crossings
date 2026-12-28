import GrossCrossings.Directional.HaarMarkedMean
import GrossCrossings.Directional.HaarMarkedShift

/-! # The intrinsic mark relative to the normal completion

The pivot of a frame is measured from a chart-dependent section. Subtract
the pivot of the normal completion and reduce both coordinates modulo one.
The resulting point in the square records the orthogonal projection and
is independent of which positive lattice completion was used.
-/
namespace GrossCrossings.Directional.HaarMarked
open MeasureTheory Set WindowBasis HaarFiber HaarUnfold HaarTwoOrbit
open scoped RealInnerProductSpace
noncomputable section

def cross (p : Pair) : E 3 :=
  WithLp.toLp 2 ![minor 1 2 p.1 p.2, - minor 0 2 p.1 p.2, minor 0 1 p.1 p.2]

theorem continuous_cross : Continuous cross := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [minor] <;> fun_prop

theorem cross_inner (p : Pair) (z : E 3) : ⟪cross p,z⟫ = height p.1 p.2 z := by
  have hd : height p.1 p.2 z = minor 0 1 p.1 p.2 * z 2 - minor 0 2 p.1 p.2 * z 1 +
      minor 1 2 p.1 p.2 * z 0 := HaarFiber.expand ![p.1,p.2,z]
  rw [hd]
  simp [PiLp.inner_apply,cross,Fin.sum_univ_three,RCLike.inner_apply]
  ring

theorem cross_ne_zero {p : Pair} {z : E 3} (hz : height p.1 p.2 z = 1) :
    cross p ≠ 0 := by
  intro h
  rw [← cross_inner p,h,inner_zero_left] at hz
  exact zero_ne_one hz

/-- The vector H n in the marked-pair measure, with H the reciprocal area. -/
def foot (p : Pair) : E 3 := (‖cross p‖ ^ 2)⁻¹ • cross p

theorem measurable_foot : Measurable foot :=
  ((continuous_cross.norm.pow 2).measurable.inv).smul continuous_cross.measurable

theorem foot_perp (p : Pair) : ⟪foot p,p.1⟫ = 0 ∧ ⟪foot p,p.2⟫ = 0 := by
  have h₁ : ⟪cross p,p.1⟫ = 0 := by
    simp [PiLp.inner_apply,cross,Fin.sum_univ_three,RCLike.inner_apply,minor]
    ring
  have h₂ : ⟪cross p,p.2⟫ = 0 := by
    simp [PiLp.inner_apply,cross,Fin.sum_univ_three,RCLike.inner_apply,minor]
    ring
  simp only [foot, real_inner_smul_left,h₁,h₂,mul_zero,and_self]

theorem foot_norm {p : Pair} (hp : cross p ≠ 0) : ‖foot p‖ = ‖cross p‖⁻¹ := by
  rw [foot, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),sq,mul_inv,
    mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp),mul_one]

theorem foot_height {p : Pair} (hp : cross p ≠ 0) : height p.1 p.2 (foot p) = 1 := by
  rw [← cross_inner p,foot,real_inner_smul_right,real_inner_self_eq_norm_sq,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp))]

def correction (p : Pair) : Mark := -pivot ![p.1,p.2,foot p]

theorem measurable_correction : Measurable correction := by
  have hm : Measurable (fun p : Pair => (![p.1,p.2,foot p] : HaarGroup.Frame 3)) := by
    apply measurable_pi_lambda
    intro i
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
    · exact measurable_foot
  exact (measurable_pivot.comp hm).neg

def intrinsic (p : Pair) (z : E 3) : Mark :=
  shift (pivot ![p.1,p.2,z]) (correction p)

theorem intrinsic_of_coords {p : Pair} (hp : cross p ≠ 0) {z : E 3} {a b : ℝ}
    (he : z = foot p + a • p.1 + b • p.2) :
    intrinsic p z = (Int.fract a,Int.fract b) := by
  have hd := foot_height hp
  have hu := u_add (A := ![p.1,p.2,foot p]) (B := ![p.1,p.2,z]) hd rfl rfl a b he
  have hv := v_add (A := ![p.1,p.2,foot p]) (B := ![p.1,p.2,z]) hd rfl rfl a b he
  simp only [intrinsic, shift, pivot, correction, Prod.fst_neg, Prod.snd_neg, hu, hv,
    add_comm _ a,add_comm _ b,add_neg_cancel_right]

theorem projection {p : Pair} (hi : LinearIndependent ℝ ![p.1,p.2]) {z : E 3}
    (hz : height p.1 p.2 z = 1) :
    ∃ a b : ℝ, z = foot p + a • p.1 + b • p.2 ∧
      intrinsic p z = (Int.fract a, Int.fract b) := by
  have hp := cross_ne_zero (p := p) hz
  have hd : height p.1 p.2 (z - foot p) = 0 := by
    rw [sub_eq_add_neg,← neg_one_smul ℝ (foot p),height_add,height_smul,hz,foot_height hp]
    norm_num
  obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp (in_plane hi hd)
  have h : z = foot p + a • p.1 + b • p.2 := by rw [add_assoc, he]; abel
  exact ⟨a,b,h,intrinsic_of_coords hp h⟩

def mark (g : G 3) (p : Pr g) : Mark := intrinsic p.val (completion g p)

theorem mark_mem (g : G 3) (p : Pr g) : mark g p ∈ square := shift_mem _ _

/-- Every positive completion has the same intrinsic mark. -/
theorem mark_unique {g : G 3} (p : Pr g) {z : E 3} (hz : z ∈ lattice g)
    (hd : height p.val.1 p.val.2 z = 1) : intrinsic p.val z = mark g p := by
  obtain ⟨hw,he,_⟩ := completion_spec g p
  let w := completion g p
  change height p.val.1 p.val.2 w = 1 at he
  have hzero : height p.val.1 p.val.2 (z - w) = 0 := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ w, height_add, height_smul, hd, he]
    norm_num
  have hm : z - w ∈ ThreeSaturation.plane (lattice g) p.val.1 p.val.2 :=
    ⟨(lattice g).sub_mem hz hw, in_plane p.property.2.2.1 hzero⟩
  have hs : ThreeSaturation.plane (lattice g) p.val.1 p.val.2 =
      Submodule.span ℤ {p.val.1,p.val.2} := p.property.2.2.2
  rw [hs] at hm
  obtain ⟨i,j,hij⟩ := Submodule.mem_span_pair.mp hm
  obtain ⟨a,b,hab,heq⟩ := projection (p := p.val) p.property.2.2.1 he
  have he' : z = foot p.val + (a + (i : ℝ)) • p.val.1 + (b + (j : ℝ)) • p.val.2 := by
    rw [add_smul,add_smul,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
    calc
      z = w + (i • p.val.1 + j • p.val.2) := by rw [hij]; abel
      _ = _ := by rw [hab]; abel
  change intrinsic p.val z = intrinsic p.val w
  rw [intrinsic_of_coords (cross_ne_zero (p := p.val) hd) he', heq,
    Int.fract_add_intCast,Int.fract_add_intCast]

end
end GrossCrossings.Directional.HaarMarked
