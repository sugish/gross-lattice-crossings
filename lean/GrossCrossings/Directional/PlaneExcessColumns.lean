import GrossCrossings.Directional.PlaneExcessBase
import GrossCrossings.Directional.FiveReal

/-! # Primitive integral columns on a short line

All nonzero lattice points in a ball determine short lines, including
nonprimitive points. Each such line has precisely two primitive integral
columns, without assumptions about ties, rank, or the radius.
-/
namespace GrossCrossings.Directional.PlaneExcess
open MeasureTheory ThreeNull HaarUnfold HaarPrimitive HaarNonzero Set
open scoped ENNReal
noncomputable section

abbrev Column := Fin 3 → ℤ

def vec (g : G 3) (v : Column) : E := coordinates g v

def ray (g : G 3) (v : Column) := Submodule.span ℝ {vec g v}

variable {g : G 3} {b : ℝ} {v w : Column}

private theorem coord_smul {t : ℝ} (he : vec g w = t • vec g v) :
    ∀ i : Fin 3, (w i : ℝ) = t * v i := by
  unfold vec at he
  rw [coordinates_apply, coordinates_apply] at he
  have h : g.val.mulVec (fun i => (w i : ℝ)) = t • g.val.mulVec (fun i => (v i : ℝ)) :=
    congrArg (WithLp.ofLp (p := 2)) he
  rw [← Matrix.mulVec_smul] at h
  have h' := congrArg (g⁻¹.val.mulVec) h
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← Matrix.SpecialLinearGroup.coe_mul,
    inv_mul_cancel,Matrix.SpecialLinearGroup.coe_one,Matrix.one_mulVec,Matrix.one_mulVec] at h'
  exact fun i => congrFun h' i

private theorem integral_smul (hv : Primitive v) {t : ℝ} (he : vec g w = t • vec g v) :
    ∃ k : ℤ, w = k • v := by
  obtain ⟨f,hf⟩ := (primitive_iff v).mp hv
  let k := ∑ i, f i * w i
  have hf' : ∑ i, (f i : ℝ) * v i = 1 := by exact_mod_cast hf
  have hk : (k : ℝ) = t := by
    simp only [k, Int.cast_sum, Int.cast_mul, coord_smul he]
    simp_rw [mul_left_comm _ t]
    rw [← Finset.mul_sum,hf',mul_one]
  refine ⟨k,?_⟩
  funext i
  rw [Pi.smul_apply,smul_eq_mul]
  exact_mod_cast (show (w i : ℝ) = k * (v i : ℝ) by rw [hk,coord_smul he])

theorem ray_sign (hv : Primitive v) (hw : Primitive w) (he : ray g w = ray g v) :
    w = v ∨ w = -v := by
  have hm : vec g w ∈ Submodule.span ℝ {vec g v} := by
    change vec g w ∈ ray g v
    rw [← he]
    exact Submodule.subset_span (mem_singleton _)
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hm
  obtain ⟨k,hk⟩ := integral_smul hv ht.symm
  obtain ⟨f,hf⟩ := (primitive_iff w).mp hw
  have hd : k ∣ 1 := by
    rw [← hf,hk]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right
      (by rw [Pi.smul_apply,smul_eq_mul]; exact dvd_mul_right _ _) _
  have hk' := Int.isUnit_iff.mp (isUnit_of_dvd_one hd)
  rcases hk' with rfl | rfl <;> simp [hk]

theorem ray_neg (g : G 3) (v : Column) : ray g (-v) = ray g v := by
  have h : vec g (-v) = -vec g v := by simp [vec]
  unfold ray
  rw [h, ← neg_one_smul ℝ, Submodule.span_singleton_smul_eq
    (isUnit_iff_ne_zero.mpr (by norm_num : (-1 : ℝ) ≠ 0))]

def small (g : G 3) (b : ℝ) : Set {v : Column // Primitive v} :=
  {v | ‖vec g v.val‖ ≤ b}

theorem finite_small (g : G 3) (b : ℝ) : Finite (small g b) := by
  let S := {x : lattice g // x ≠ 0 ∧ ‖(x : E)‖ ≤ b}
  have : Finite S := HaarBallBound.finite_ball (lattice g) b
  let f (v : small g b) : S := ⟨coordinates g v.val.val,
    (map_ne_zero_iff (coordinates g) (coordinates g).injective).mpr
      v.val.property.ne_zero,v.property⟩
  exact Finite.of_injective f fun _ _ h =>
    Subtype.ext (Subtype.ext ((coordinates g).injective (congrArg Subtype.val h)))

def toLine (v : small g b) : Five.shortLines (lattice g) b :=
  ⟨ray g v.val.val,coordinates g v.val.val,
    (map_ne_zero_iff (coordinates g) (coordinates g).injective).mpr
      v.val.property.ne_zero,v.property,rfl⟩

theorem line_surj (g : G 3) (b : ℝ) : Function.Surjective (toLine (g := g) (b := b)) := by
  rintro ⟨_,x,hx,hb,rfl⟩
  obtain ⟨v,rfl⟩ := (coordinates g).surjective x
  have hv : v ≠ 0 := fun h => hx (by rw [h,map_zero])
  have h : vec g v = (content v : ℝ) • vec g (part v) := by
    unfold vec
    rw [Nat.cast_smul_eq_nsmul]
    change (coordinates g v : E) = ((content v • coordinates g (part v) : lattice g) : E)
    rw [← map_nsmul,recover]
  have hc : (1 : ℝ) ≤ content v := by exact_mod_cast content_pos hv
  have hs : ‖vec g (part v)‖ ≤ b := by
    change ‖vec g v‖ ≤ b at hb
    rw [h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)] at hb
    exact (le_mul_of_one_le_left (norm_nonneg _) hc).trans hb
  refine ⟨⟨⟨part v,primitive_part hv⟩,hs⟩,Subtype.ext ?_⟩
  change Submodule.span ℝ {vec g (part v)} = Submodule.span ℝ {vec g v}
  rw [h,Submodule.span_singleton_smul_eq
    (isUnit_iff_ne_zero.mpr (by linarith : (content v : ℝ) ≠ 0))]

end
end GrossCrossings.Directional.PlaneExcess
