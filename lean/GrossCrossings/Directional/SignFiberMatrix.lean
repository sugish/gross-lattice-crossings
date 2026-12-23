import GrossCrossings.Directional.SignFiberSmooth
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Smoothing by an actual matrix in reduced coordinates

Write B(s,β) for the matrix with columns (s,0), (sβ,1/s).
A second reduced frame and a change C in SL₂(ℤ) specify the physical
deformation B(s',β') C B(s,β)⁻¹. All marked points are transported
through this matrix, including the common shift. The change of basis
can vary measurably with the sample. The comparison needs just the
length bound for the physical matrix.
-/

namespace GrossCrossings.Directional.SignFiberMatrix

open SignFiberExperiment SignFiberSmooth Real MeasureTheory

noncomputable section

abbrev BasisChange := Matrix.SpecialLinearGroup (Fin 2) ℤ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def applyMat (A : Mat) (v : ℝ × ℝ) : ℝ × ℝ :=
  (A 0 0 * v.1 + A 0 1 * v.2, A 1 0 * v.1 + A 1 1 * v.2)

def realMat (C : BasisChange) : Mat :=
  (C : Matrix (Fin 2) (Fin 2) ℤ).map (fun x ↦ (x : ℝ))

private theorem applyMat_mul (A B : Mat) (v : ℝ × ℝ) :
    applyMat (A * B) v = applyMat A (applyMat B v) := by
  simp only [applyMat, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> ring

private theorem realMat_mul (C D : BasisChange) :
    realMat (C * D) = realMat C * realMat D := by
  ext i j
  simp [realMat, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private theorem applyMat_one (v : ℝ × ℝ) :
    applyMat (realMat 1) v = v := by
  simp [applyMat, realMat, Matrix.SpecialLinearGroup.coe_one]

/-- The inverse reindexing also comes from an integral matrix. -/
def coordinates (C : BasisChange) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun := applyMat (realMat C)
  invFun := applyMat (realMat C⁻¹)
  left_inv v := by
    rw [← applyMat_mul, ← realMat_mul, inv_mul_cancel, applyMat_one]
  right_inv v := by
    rw [← applyMat_mul, ← realMat_mul, mul_inv_cancel, applyMat_one]

private def integral (v : ℝ × ℝ) : Prop :=
  ∃ i j : ℤ, ((i : ℝ), (j : ℝ)) = v

private theorem integral_map (C : BasisChange) {v : ℝ × ℝ}
    (h : integral v) : integral (coordinates C v) := by
  obtain ⟨i, j, rfl⟩ := h
  let A : Matrix (Fin 2) (Fin 2) ℤ := C
  refine ⟨A 0 0 * i + A 0 1 * j, A 1 0 * i + A 1 1 * j, ?_⟩
  simp only [Int.cast_add, Int.cast_mul]
  rfl

private theorem integral_iff (C : BasisChange) (v : ℝ × ℝ) :
    integral v ↔ integral (coordinates C v) := by
  refine ⟨integral_map C, fun h ↦ ?_⟩
  have ht : integral ((coordinates C).symm (coordinates C v)) := integral_map C⁻¹ h
  rwa [Equiv.symm_apply_apply] at ht

private theorem lattice_iff (v : ℝ × ℝ) : lattice v ↔ integral v ∧ v ≠ 0 := by
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨⟨i, j, rfl⟩, ?_⟩
    simp [Prod.ext_iff]
    exact fun hi ↦ hij.resolve_left (not_not.mpr hi)
  · rintro ⟨⟨i, j, rfl⟩, h⟩
    refine ⟨i, j, ?_, rfl⟩
    simp [Prod.ext_iff] at h
    by_cases hi : i = 0
    · exact Or.inr (h hi)
    · exact Or.inl hi

theorem lattice_transport (C : BasisChange) (v : ℝ × ℝ) :
    lattice v ↔ lattice (coordinates C v) := by
  have hzero : coordinates C 0 = 0 := by
    change applyMat (realMat C) 0 = 0
    simp [applyMat]
  have hne : coordinates C v ≠ 0 ↔ v ≠ 0 := by
    exact not_congr ⟨fun h ↦ (coordinates C).injective (h.trans hzero.symm),
      fun h ↦ (congrArg (coordinates C) h).trans hzero⟩
  rw [lattice_iff, lattice_iff, ← integral_iff, hne]

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

/-- A possibly sample-dependent choice of integral basis. -/
structure Frame (Ω : Type*) [MeasurableSpace Ω] where
  C : Ω → BasisChange
  measurable : ∀ i j, Measurable (fun ω ↦ realMat (C ω) i j)

variable (E F : Sample Ω m) (B : Frame Ω)

private def row (B : Frame Ω) (i : Fin 2) (x y : Ω → ℝ) (ω : Ω) : ℝ :=
  realMat (B.C ω) i 0 * x ω + realMat (B.C ω) i 1 * y ω

private theorem row_measurable (i : Fin 2) {x y : Ω → ℝ}
    (hx : Measurable x) (hy : Measurable y) : Measurable (row B i x y) :=
  ((B.measurable i 0).mul hx).add ((B.measurable i 1).mul hy)

/-- Take only the new reduced shape from F. Every mark, including the
translation, comes from E and is changed by C in basis coordinates. -/
def transported : Sample Ω m where
  s := F.s
  β := F.β
  t₁ := row B 0 E.t₁ E.t₂
  t₂ := row B 1 E.t₁ E.t₂
  a i := row B 0 (E.a i) (E.b i)
  b i := row B 1 (E.a i) (E.b i)
  u := E.u
  hu := E.hu
  hs := F.hs
  hβ := F.hβ
  hdom := F.hdom
  ms := F.ms
  mβ := F.mβ
  mt₁ := row_measurable B 0 E.mt₁ E.mt₂
  mt₂ := row_measurable B 1 E.mt₁ E.mt₂
  ma i := row_measurable B 0 (E.ma i) (E.mb i)
  mb i := row_measurable B 1 (E.ma i) (E.mb i)

private theorem signed_row (σ : Row m) (ω : Ω) (i : Fin 2) :
    signed σ (fun j ↦ row B i (E.a j) (E.b j)) ω =
    realMat (B.C ω) i 0 * signed σ E.a ω + realMat (B.C ω) i 1 * signed σ E.b ω := by
  simp only [signed, row, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split <;> ring

def mark (σ : Row m) (ω : Ω) : ℝ × ℝ :=
  (E.t₁ ω + signed σ E.a ω, E.t₂ ω + signed σ E.b ω)

theorem mark_transport (σ : Row m) (ω : Ω) :
    mark (transported E F B) σ ω = coordinates (B.C ω) (mark E σ ω) := by
  simp only [mark, transported, signed_row, coordinates, Equiv.coe_fn_mk, applyMat, row]
  ext <;> ring

private theorem coset_iff (σ : Row m) (ω : Ω) (v : ℝ × ℝ) :
    coset E ω σ v ↔ integral (mark E σ ω - v) := by
  constructor
  · rintro ⟨i, j, rfl⟩
    exact ⟨i, j, by simp [mark]⟩
  · rintro ⟨i, j, h⟩
    exact ⟨i, j, show mark E σ ω - ((i : ℝ), (j : ℝ)) = v by rw [h, sub_sub_cancel]⟩

theorem coset_transport (ω : Ω) (σ : Row m) (v : ℝ × ℝ) :
    coset E ω σ v ↔ coset (transported E F B) ω σ (coordinates (B.C ω) v) := by
  have sub (u : ℝ × ℝ) : coordinates (B.C ω) (u - v) =
      coordinates (B.C ω) u - coordinates (B.C ω) v := by
    simp only [coordinates, Equiv.coe_fn_mk, applyMat, Prod.mk_sub_mk, Prod.fst_sub, Prod.snd_sub]
    ext <;> ring
  rw [coset_iff, coset_iff, mark_transport, ← sub, ← integral_iff]

/-- The reduced frame acts on columns in the Euclidean plane. -/
def basis (s β : ℝ) : Mat := !![s, s * β; 0, 1 / s]

def invBasis (s β : ℝ) : Mat := !![1 / s, -(s * β); 0, s]

def euclid (v : ℝ × ℝ) : ℝ := √(v.1 ^ 2 + v.2 ^ 2)

theorem basis_length (ω : Ω) (v : ℝ × ℝ) :
    euclid (applyMat (basis (E.s ω) (E.β ω)) v) = len E ω v := by
  simp [euclid, applyMat, basis, len, SignFiberMetric.length]
  congr 1
  ring

private theorem basis_cancel (s β : ℝ) (hs : 0 < s) (v : ℝ × ℝ) :
    applyMat (invBasis s β) (applyMat (basis s β) v) = v := by
  ext <;> simp [invBasis, basis, applyMat] <;> field_simp
  ring

/-- The physical map is the product of the new frame, the integral
change of coordinates, and the inverse of the original frame. -/
def deformation (ω : Ω) : Mat :=
  basis (F.s ω) (F.β ω) * realMat (B.C ω) * invBasis (E.s ω) (E.β ω)

/-- Both reduced frames and the integral change preserve area. -/
theorem deformation_det (ω : Ω) : (deformation E F B ω).det = 1 := by
  have hC : (realMat (B.C ω)).det = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe (B.C ω)
    rw [Matrix.det_fin_two] at h ⊢
    simp only [realMat, Matrix.map_apply]
    exact_mod_cast h
  rw [deformation, Matrix.det_mul, Matrix.det_mul, hC, Matrix.det_fin_two,
    Matrix.det_fin_two]
  have hs := E.hs ω
  have ht := F.hs ω
  simp [basis, invBasis, hs.ne', ht.ne']

theorem physical_action (ω : Ω) (v : ℝ × ℝ) :
    applyMat (deformation E F B ω) (applyMat (basis (E.s ω) (E.β ω)) v) =
    applyMat (basis (F.s ω) (F.β ω)) (coordinates (B.C ω) v) := by
  rw [deformation, applyMat_mul, basis_cancel _ _ (E.hs ω), applyMat_mul]
  rfl

/-- An ordinary two-sided bound for lengths in the Euclidean plane. -/
def Stretch (A : Mat) (τ : ℝ) : Prop :=
  ∀ v : ℝ × ℝ, exp (-τ) * euclid v ≤ euclid (applyMat A v) ∧
    euclid (applyMat A v) ≤ exp τ * euclid v

variable {ω : Ω} {τ : ℝ}

theorem distortion_of_matrix (h : Stretch (deformation E F B ω) τ) :
    Distortion E (transported E F B) ω τ (coordinates (B.C ω)) := by
  have ho (v : ℝ × ℝ) := h (applyMat (basis (E.s ω) (E.β ω)) v)
  simp only [physical_action, basis_length] at ho
  exact ⟨lattice_transport _, fun σ _ ↦ coset_transport E F B ω σ,
    fun v ↦ (ho v).1, fun v ↦ (ho v).2⟩

variable {μ : Measure Ω} [IsFiniteMeasure μ]

/-- There is no separate hypothesis about preservation of labels, the
nonzero lattice, or the shortest direction under the deformation. -/
theorem integral_sandwich_of_matrix
    (h : ∀ᵐ ω ∂μ, Stretch (deformation E F B ω) τ) (r : ℕ) (a : ℝ) :
    let S := transported E F B
    let U := scaled E S τ
    let L := scaled E S (-τ)
    (SignFiberGridMoment.total μ (Y L) r ≤ SignFiberGridMoment.total μ (Y E) r ∧
      SignFiberGridMoment.total μ (Y E) r ≤ SignFiberGridMoment.total μ (Y U) r) ∧
    (SignFiberGridMoment.truncated μ (Y L) (Z L) r a ≤
      SignFiberGridMoment.truncated μ (Y E) (Z E) r a ∧
      SignFiberGridMoment.truncated μ (Y E) (Z E) r a ≤
      SignFiberGridMoment.truncated μ (Y U) (Z U) r a) :=
  integral_sandwich (F := transported E F B) (τ := τ)
    (h.mono fun _ hω ↦ ⟨_, distortion_of_matrix E F B hω⟩) r a

end

end GrossCrossings.Directional.SignFiberMatrix
