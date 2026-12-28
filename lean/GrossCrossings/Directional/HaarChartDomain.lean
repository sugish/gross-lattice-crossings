import GrossCrossings.Directional.HaarChartAPI
import GrossCrossings.Directional.HaarJacobian
import GrossCrossings.Directional.HaarTorus
import GrossCrossings.Directional.HaarParabolic
import GrossCrossings.Directional.HaarRight

/-!
# A fundamental domain for the first-column stabilizer

For a fixed first column with nonzero first coordinate, first reduce
the transverse determinant-one block and then translate the row into
a half-open unit cube. The order matters, since reducing the block also
changes the row. Only the omitted chart hyperplane requires an a.e. claim.
-/

namespace GrossCrossings.Directional.HaarChartDomain

open MeasureTheory Set HaarGroup HaarChart HaarStabilizer WindowBasis
open HaarUnfold (Γ)
open scoped Pointwise

noncomputable section

variable {n : ℕ}

abbrev stabilizer (n : ℕ) := (H n).map (Γ (n+1)).subtype

def opEquiv (n : ℕ) : H n ≃ (stabilizer n).op :=
  ((H n).equivMapOfInjective (Γ (n+1)).subtype
    (Γ (n+1)).subtype_injective).toEquiv.trans (stabilizer n).equivOp

theorem opEquiv_smul (h : H n) (g : G (n+1)) :
    opEquiv n h • g = g * h.val.val := rfl

private theorem unique_pair {D : Set (G n)}
    (hD : ∀ g, ∃! γ : Γ n, g * γ.val ∈ D) (h : G n) (u : Fin n → ℝ) :
    ∃! p : (Fin n → ℤ) × Γ n,
      (∀ j, (p.1 j : ℝ) + Matrix.vecMul u p.2.val.val j ∈ Ico (0 : ℝ) 1) ∧
        h * p.2.val ∈ D := by
  obtain ⟨γ,hγ,hγ'⟩ := hD h
  obtain ⟨z,hz,hz'⟩ := HaarTorus.unique_shift (Matrix.vecMul u γ.val.val)
  refine ⟨(z,γ),⟨hz,hγ⟩,?_⟩
  rintro ⟨y,δ⟩ ⟨hy,hδ⟩
  have he : δ = γ := hγ' δ hδ
  subst δ
  exact Prod.ext (hz' y hy) rfl

/-- Pointwise disjointness of translates on an a.e. covering chart suffices.
No preservation property of the action is needed for this step. -/
private theorem fundamental_of_ae_unique {X K : Type*} [Group K] [MulAction K X]
    [MeasurableSpace X] {μ : Measure X} {s : Set X}
    (hm : MeasurableSet s) (hu : ∀ᵐ x ∂μ, ∃! k : K, k • x ∈ s) :
    IsFundamentalDomain K s μ := by
  refine ⟨hm.nullMeasurableSet, hu.mono fun _ h => h.exists, ?_⟩
  intro a b hab
  change μ ((a • s) ∩ (b • s)) = 0
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hu] with x hx
  rintro ⟨ha,hb⟩
  rw [mem_smul_set_iff_inv_smul_mem] at ha hb
  exact hab (inv_injective (hx.unique ha hb))

variable [NeZero n]

def T (D : Set (G n)) : Set (G (n+1)) :=
  {g | columns g 0 0 ≠ 0 ∧ row (columns g) ∈ HaarTorus.box n ∧
    base (columns g) ∈ columns '' D}

theorem det_base {g : G (n+1)} (hg : columns g 0 0 ≠ 0) :
    (matrix (base (columns g))).det = 1 := by
  change HaarCone.D (axes n) (base (columns g)) = 1
  rw [← D_join (head (columns g)) hg (row (columns g)) (base (columns g)),
    join_head_row_base _ hg, det_columns]

theorem exists_join {g : G (n+1)} (hg : columns g 0 0 ≠ 0) :
    ∃ h : G n, columns g = join (head (columns g)) (row (columns g)) (columns h) := by
  let h : G n := ⟨matrix (base (columns g)),det_base hg⟩
  have he : columns h = base (columns g) := matrix_injective (matrix_columns h)
  exact ⟨h, by rw [he, join_head_row_base _ hg]⟩

theorem mem_T_join {D : Set (G n)} {x : E (n+1)} {u : Fin n → ℝ} {h : G n}
    {g : G (n+1)} (hx : x 0 ≠ 0) (hg : columns g = join x u (columns h)) :
    g ∈ T D ↔ u ∈ HaarTorus.box n ∧ h ∈ D := by
  change columns g 0 0 ≠ 0 ∧ row (columns g) ∈ HaarTorus.box n ∧
    base (columns g) ∈ columns '' D ↔ _
  rw [hg, join_zero, row_join _ _ _ hx, base_join _ _ _ hx, and_iff_right hx]
  have he : columns h ∈ columns '' D ↔ h ∈ D := by
    constructor
    · rintro ⟨k,hk,hkh⟩
      have : k = h := HaarUnfold.columns_injective hkh
      exact this ▸ hk
    · exact fun hh => ⟨h,hh,rfl⟩
  rw [he]

/-- The row is translated after multiplying by the transverse block.
All signs of the nonzero first entry are allowed. -/
theorem unique_join {D : Set (G n)} (hD : ∀ b, ∃! γ : Γ n, b * γ.val ∈ D)
    {x : E (n+1)} {u : Fin n → ℝ} {h : G n} {g : G (n+1)}
    (hx : x 0 ≠ 0) (hg : columns g = join x u (columns h)) :
    ∃! k : H n, g * k.val.val ∈ T D := by
  refine ((HaarParabolic.equiv n).existsUnique_congr (q := fun p =>
    (∀ j, (p.1 j : ℝ) + Matrix.vecMul u p.2.val.val j ∈ Ico (0 : ℝ) 1) ∧
      h * p.2.val ∈ D) ?_).mpr (unique_pair hD h u)
  intro k
  exact mem_T_join hx (HaarRight.join_mul (γ := (HaarParabolic.gamma k).val)
    (z := fun j => (HaarParabolic.z k j : ℝ)) hg (HaarParabolic.entry_zero_zero k)
    (HaarParabolic.entry_succ_zero k) (HaarParabolic.entry_zero_succ k)
    (HaarParabolic.entry_succ_succ k))

theorem unique {D : Set (G n)} (hD : ∀ b, ∃! γ : Γ n, b * γ.val ∈ D)
    {g : G (n+1)} (hg : columns g 0 0 ≠ 0) :
    ∃! k : (stabilizer n).op, k • g ∈ T D := by
  obtain ⟨h,hh⟩ := exists_join hg
  apply (opEquiv n).existsUnique_congr_right.mp
  exact unique_join (x := head (columns g)) hD hg hh

variable [MeasurableSpace (G (n+1))] [BorelSpace (G (n+1))]

omit [NeZero n] in
theorem ae_corner : ∀ᵐ g ∂surfaceSL (n+1), columns g 0 0 ≠ 0 := by
  apply ae_of_ae_map (p := fun f : Frame (n+1) => f 0 0 ≠ 0)
    embedding_columns.measurable.aemeasurable
  rw [surfaceSL_map (Nat.succ_pos n)]
  exact HaarTorus.ae_corner (n+1)

variable [MeasurableSpace (G n)] [BorelSpace (G n)]

theorem measurable_T {D : Set (G n)} (hm : MeasurableSet D) :
    MeasurableSet (T D) := by
  have he : Measurable (fun f : Frame (n+1) => f 0 0) := by fun_prop
  have hc : Measurable (fun g : G (n+1) => columns g 0 0) :=
    he.comp embedding_columns.measurable
  exact (measurableSet_eq_fun hc measurable_const).compl.inter
    (((HaarTorus.box_measurable n).preimage
      ((measurable_row n).comp embedding_columns.measurable)).inter
      ((embedding_columns.measurableSet_image.mpr hm).preimage
        ((measurable_base n).comp embedding_columns.measurable)))

/-- The omitted hyperplane is null for the actual cone-normalized Haar measure. -/
theorem fundamental {D : Set (G n)} (hm : MeasurableSet D)
    (hD : ∀ b, ∃! γ : Γ n, b * γ.val ∈ D) :
    IsFundamentalDomain (stabilizer n).op (T D) (surfaceSL (n+1)) :=
  fundamental_of_ae_unique (measurable_T hm) (ae_corner.mono fun _ hg => unique hD hg)

end
end GrossCrossings.Directional.HaarChartDomain
