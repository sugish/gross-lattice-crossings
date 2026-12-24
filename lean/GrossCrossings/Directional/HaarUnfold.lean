import GrossCrossings.Directional.WindowMultiplicity
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas

/-!
# Right unfolding for the determinant-one slice

Matrices act on column vectors. Integer change of basis is multiplication
on the right, represented in the fundamental-domain API by the opposite
subgroup. The indicator counts all oriented short frames, with no
regularity or uniqueness assumption on their lengths.
-/

noncomputable section

namespace GrossCrossings.Directional.HaarUnfold

open MeasureTheory Module WindowBasis WindowMultiplicity
open scoped ENNReal

abbrev G (n : ℕ) := Matrix.SpecialLinearGroup (Fin n) ℝ

abbrev Γ (n : ℕ) : Subgroup (G n) :=
  (Matrix.SpecialLinearGroup.map (n := Fin n) (Int.castRingHom ℝ)).range

variable {n : ℕ}

theorem countable_group (n : ℕ) : Countable (Γ n) := by
  have : Countable (Matrix (Fin n) (Fin n) ℤ) :=
    inferInstanceAs (Countable (Fin n → Fin n → ℤ))
  have : Countable (Matrix.SpecialLinearGroup (Fin n) ℤ) :=
    inferInstanceAs (Countable {A : Matrix (Fin n) (Fin n) ℤ // A.det = 1})
  exact Set.countable_range (Matrix.SpecialLinearGroup.map (n := Fin n) (Int.castRingHom ℝ))

abbrev axes (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

def columns (g : G n) (j : Fin n) : E n :=
  WithLp.toLp 2 (fun i => g i j)

theorem matrix_columns (g : G n) : (axes n).toBasis.toMatrix (columns g) = g.val := by
  ext i j
  rw [Basis.toMatrix_apply]
  rfl

theorem det_columns (g : G n) : (axes n).toBasis.det (columns g) = 1 := by
  rw [Basis.det_apply, matrix_columns, g.det_coe]

def basis (g : G n) : Basis (Fin n) ℝ (E n) :=
  let h := (axes n).toBasis.is_basis_iff_det.mpr
    (show IsUnit ((axes n).toBasis.det (columns g)) by rw [det_columns]; exact isUnit_one)
  Basis.mk h.1 h.2.ge

theorem basis_eq (g : G n) : ⇑(basis g) = columns g := by
  unfold basis
  rw [Basis.coe_mk]

abbrev lattice (g : G n) : Submodule ℤ (E n) := Submodule.span ℤ (Set.range (basis g))

theorem covolume (g : G n) : ZLattice.covolume (lattice g) = 1 := by
  let B := (basis g).restrictScalars ℤ
  have hb : (fun i => (B i : E n)) = columns g := by
    rw [← basis_eq]
    exact funext ((basis g).restrictScalars_apply ℤ)
  have hv := WindowIntegral.volume_eq (axes n) B
    (fun i => (B i : E n)) (fun i => (B i).property)
  change _ = ZLattice.covolume (lattice g) * |(B.det B : ℝ)| at hv
  rw [hb,det_columns,Basis.det_self] at hv
  simpa using hv.symm

theorem coords (g h : G n) : (basis g).toMatrix (columns (g*h)) = h.val := by
  have hh := (axes n).toBasis.toMatrix_mul_toMatrix (basis g) (columns (g*h))
  rw [basis_eq, matrix_columns, matrix_columns, Matrix.SpecialLinearGroup.coe_mul] at hh
  have hh' := congrArg ((g⁻¹).val * ·) hh
  simpa only [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, inv_mul_cancel_left] using hh'

theorem integral_iff (h : G n) :
    h ∈ Γ n ↔ ∀ j i, h i j ∈ Set.range (algebraMap ℤ ℝ) := by
  constructor
  · rintro ⟨A,rfl⟩ j i
    exact ⟨A i j,rfl⟩
  intro hh
  choose a ha using hh
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => a j i
  have he : A.map (Int.cast : ℤ → ℝ) = h.val := by
    ext i j
    exact ha j i
  have hd : A.det = 1 := by
    have hd' : (A.det : ℝ) = 1 := by rw [Int.cast_det,he,h.det_coe]
    exact_mod_cast hd'
  exact ⟨⟨A,hd⟩, Subtype.ext he⟩

/-- Column membership in the actual lattice is equivalent to a right
integer change of basis among determinant-one real matrices. -/
theorem orbit_iff (g h : G n) :
    (∀ j, columns (g*h) j ∈ lattice g) ↔ h ∈ Γ n := by
  rw [integral_iff]
  apply forall_congr'
  intro j
  rw [(basis g).mem_span_iff_repr_mem ℤ]
  apply forall_congr'
  intro i
  rw [← Basis.toMatrix_apply, coords]

def short (n : ℕ) (b : ℝ) : Set (G n) := {g | ∀ i, ‖columns g i‖ ≤ b}

theorem short_closed (n : ℕ) (b : ℝ) : IsClosed (short n b) := by
  rw [short, Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_le _ continuous_const
  apply Continuous.norm
  have hc : Continuous (fun g : G n => fun j => g j i) :=
    continuous_pi fun j => by fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp hc

theorem columns_injective : Function.Injective (@columns n) := by
  intro g h he
  exact Subtype.ext (by rw [← matrix_columns g,← matrix_columns h,he])

/-- The entire short slice is parametrized bijectively by the
integer right translates lying in the matrix ball, for every b. -/
def sliceEquiv (g : G n) (b : ℝ) :
    {γ : (Γ n).op // γ • g ∈ short n b} ≃ slice (lattice g) (axes n) b := by
  refine Equiv.ofBijective (fun γ => ⟨columns (γ.val • g),
    (orbit_iff g γ.val.val.unop).mpr γ.val.property,γ.property,det_columns _⟩) ?_
  constructor
  · intro γ δ he
    have hc : g * γ.val.val.unop = g * δ.val.val.unop :=
      columns_injective (congrArg Subtype.val he)
    exact Subtype.ext (Subtype.ext (MulOpposite.unop_injective (mul_left_cancel hc)))
  rintro ⟨w,hw,hs,hd⟩
  let h : G n := ⟨(axes n).toBasis.toMatrix w,hd⟩
  have hw' : columns h = w := by
    funext i
    ext j
    rfl
  have hg : g * (g⁻¹*h) = h := mul_inv_cancel_left _ _
  have hi : g⁻¹*h ∈ Γ n :=
    (orbit_iff g _).mp (by rw [hg,hw']; exact hw)
  let γ : (Γ n).op := ⟨MulOpposite.op (g⁻¹*h),hi⟩
  have he : columns (γ • g) = w := by
    change columns (g * (g⁻¹*h)) = _
    rw [hg,hw']
  have hb : γ • g ∈ short n b := by
    change ∀ i, ‖columns (γ • g) i‖ ≤ b
    rw [he]
    exact hs
  exact ⟨⟨γ,hb⟩,Subtype.ext he⟩

theorem finite_slice (g : G n) (b : ℝ) : Finite (slice (lattice g) (axes n) b) := by
  let S := Metric.closedBall (0 : E n) b ∩ (lattice g : Set (E n))
  have hs : S.Finite := by
    change (_ ∩ ((lattice g).toAddSubgroup : Set (E n))).Finite
    have : DiscreteTopology (lattice g).toAddSubgroup :=
      (inferInstance : DiscreteTopology (lattice g))
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  let : Finite S := hs
  let f : slice (lattice g) (axes n) b → Fin n → S := fun w i =>
    ⟨w.val i,mem_closedBall_zero_iff.mpr (w.property.2.1 i),w.property.1 i⟩
  exact Finite.of_injective f fun x y h => Subtype.ext
    (funext fun i => congrArg Subtype.val (congrFun h i))

theorem count_orbit (g : G n) (b : ℝ) :
    (Nat.card (slice (lattice g) (axes n) b) : ℝ≥0∞) =
      ∑' γ : (Γ n).op, (short n b).indicator 1 (γ • g) := by
  let S := {γ : (Γ n).op | γ • g ∈ short n b}
  have h : Finite (slice (lattice g) (axes n) b) := finite_slice g b
  let : Finite S := Finite.of_equiv _ (sliceEquiv g b).symm
  calc
    _ = (Nat.card S : ℝ≥0∞) :=
      congrArg (fun k : ℕ => (k : ℝ≥0∞)) (Nat.card_congr (sliceEquiv g b).symm)
    _ = ∑' _ : S, (1 : ℝ≥0∞) := by
      rw [ENNReal.tsum_one, ENat.card_eq_coe_natCard, ENat.toENNReal_coe]
    _ = ∑' γ : (Γ n).op, S.indicator 1 γ := tsum_subtype S (1 : (Γ n).op → ℝ≥0∞)
    _ = _ := by
      apply tsum_congr
      intro γ
      simp [Set.indicator,S]

section Measure

variable [MeasurableSpace (G n)] [BorelSpace (G n)]
    {μ : Measure (G n)} [μ.IsMulRightInvariant] {D : Set (G n)}

/-- Nonnegative unfolding works without any integrability condition
on the test or any total volume assumption on the fundamental domain. -/
theorem right_average (hD : IsFundamentalDomain (Γ n).op D μ)
    {f : G n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ g in D, ∑' γ : (Γ n).op, f (γ • g) ∂μ) = ∫⁻ g, f g ∂μ := by
  have : Countable (Γ n) := countable_group n
  rw [lintegral_tsum, hD.lintegral_eq_tsum'' f]
  exact fun γ => (hf.comp (measurable_const_smul γ)).aemeasurable

/-- For each radius, the first moment of the *actual* short
determinant-one slice is the Haar mass of the corresponding matrix set. -/
theorem slice_lintegral (hD : IsFundamentalDomain (Γ n).op D μ) (b : ℝ) :
    (∫⁻ g in D, (Nat.card (slice (lattice g) (axes n) b) : ℝ≥0∞) ∂μ) = μ (short n b) := by
  simp_rw [count_orbit]
  have h := (short_closed n b).measurableSet
  rw [right_average hD (measurable_one.indicator h), lintegral_indicator_one h]

theorem measurable_slice (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)]
    (b : ℝ) : Measurable (fun g : G n =>
      (Nat.card (slice (lattice g) (axes n) b) : ℝ≥0∞)) := by
  have : Countable (Γ n) := countable_group n
  simp_rw [count_orbit]
  exact Measurable.tsum fun γ =>
    (measurable_one.indicator (short_closed n b).measurableSet).comp (measurable_const_smul γ)

/-- The real-valued form, with the same normalization as the ambient
measure. If the domain has mass one this is the probability mean. -/
theorem slice_integral (hD : IsFundamentalDomain (Γ n).op D μ) (b : ℝ) :
    (∫ g in D, (Nat.card (slice (lattice g) (axes n) b) : ℝ) ∂μ) =
      μ.real (short n b) := by
  have hm : Measurable (fun g : G n => (Nat.card (slice (lattice g) (axes n) b) : ℝ)) := by
    simpa only [ENNReal.toReal_natCast] using (measurable_slice n b).ennreal_toReal
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun _ =>
    Nat.cast_nonneg _)) hm.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast, slice_lintegral hD, Measure.real]

/-- Thus measurability of the full-rank event in the first window
follows from the orbit count, including at ties. -/
theorem measurable_full [NeZero n] {b : ℝ} (hb : b ^ n < 2 / Real.sqrt 3) :
    MeasurableSet {g : G n | full (lattice g) b} := by
  classical
  have h : {g : G n | full (lattice g) b} =
      {g : G n | 0 < (Nat.card (slice (lattice g) (axes n) b) : ℝ≥0∞)} := by
    ext g
    simp only [Set.mem_ofPred_eq, WindowMultiplicity.card (axes n) (covolume g) hb]
    by_cases hi : full (lattice g) b
    · simp only [hi, if_true, true_iff]
      positivity
    simp [hi]
  rw [h]
  exact measurableSet_lt measurable_const (measurable_slice n b)

/-- No volume normalization is hidden in this formula. -/
theorem full_mass [NeZero n] (hD : IsFundamentalDomain (Γ n).op D μ)
    [IsFiniteMeasure (μ.restrict D)] {b : ℝ} (hb : b ^ n < 2 / Real.sqrt 3) :
    μ.real (short n b) =
      (μ.restrict D).real {g | full (lattice g) b} * (2 ^ (n - 1) * n.factorial : ℝ) := by
  rw [← slice_integral hD]
  exact WindowMultiplicity.integral lattice (axes n) hb (μ.restrict D)
    (Filter.Eventually.of_forall covolume) (measurable_full hb)

end Measure

end GrossCrossings.Directional.HaarUnfold
