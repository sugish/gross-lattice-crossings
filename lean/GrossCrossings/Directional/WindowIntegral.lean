import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Data.Int.Order.Units

/-!
# An independent short frame is an integral basis

In a lattice of covolume one, every independent frame of full rank with
product of lengths strictly less than two generates the whole lattice.
In particular the first transition window needs no separate primitivity
or saturation hypothesis.
-/

open Module MeasureTheory

namespace GrossCrossings.Directional.WindowIntegral

/-- A unimodular change of coordinates gives an actual integral basis. -/
theorem basis_of_det_one {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module ℤ M] (B : Basis ι ℤ M) (v : ι → M)
    (h : |B.det v| = 1) : ∃ C : Basis ι ℤ M, ⇑C = v := by
  obtain ⟨hli, hsp⟩ := B.is_basis_iff_det.mpr (Int.isUnit_iff_abs_eq.mpr h)
  exact ⟨Basis.mk hli hsp.ge, Basis.coe_mk _ _⟩

variable {n : ℕ}

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {L : Submodule ℤ (Space n)} [DiscreteTopology L] [IsZLattice ℝ L]

/-- In orthonormal coordinates the absolute determinant is the
covolume times the absolute determinant in lattice coordinates. -/
theorem volume_eq (e : OrthonormalBasis (Fin n) ℝ (Space n)) (B : Basis (Fin n) ℤ L)
    (w : Fin n → Space n) (hw : ∀ i, w i ∈ L) :
    |e.toBasis.det w| = ZLattice.covolume L *
      |(B.det (fun i => ⟨w i, hw i⟩) : ℝ)| := by
  have hz : (B.ofZLatticeBasis ℝ L).det w =
      (B.det (fun i => ⟨w i, hw i⟩) : ℝ) := by
    rw [Basis.det_apply, Basis.det_apply, Int.cast_det]
    congr 1
    ext i j
    rw [Matrix.map_apply, Basis.toMatrix_apply, Basis.toMatrix_apply]
    exact B.ofZLatticeBasis_repr_apply ℝ L (⟨w j, hw j⟩ : L) i
  have hvol : |e.toBasis.det (B.ofZLatticeBasis ℝ L)| = ZLattice.covolume L := by
    have hb : ⇑(B.ofZLatticeBasis ℝ L) = Subtype.val ∘ ⇑B :=
      funext (B.ofZLatticeBasis_apply ℝ L)
    rw [hb, ZLattice.covolume_eq_det_mul_measureReal L volume B e.toBasis,
      measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume)]
    change _ = _ * (volume (parallelepiped e)).toReal
    rw [e.volume_parallelepiped, ENNReal.toReal_one, mul_one]
  rw [e.toBasis.det.eq_smul_basis_det (B.ofZLatticeBasis ℝ L)]
  change |e.toBasis.det (B.ofZLatticeBasis ℝ L) * (B.ofZLatticeBasis ℝ L).det w| = _
  rw [abs_mul, hvol, hz]

/-- Hadamard's inequality leaves only index one. -/
theorem basis_of_small_product {w : Fin n → Space n} (hvol : ZLattice.covolume L = 1)
    (hw : ∀ i, w i ∈ L) (hi : LinearIndependent ℝ w) (hp : ∏ i, ‖w i‖ < 2) :
    ∃ C : Basis (Fin n) ℤ L, ∀ i, (C i : Space n) = w i := by
  let B := (Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq
    (show Fintype.card (Free.ChooseBasisIndex ℤ L) = Fintype.card (Fin n) by
      rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ, finrank_euclideanSpace]))
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → L := fun i => ⟨w i, hw i⟩
  have heq : |e.toBasis.det w| = |(B.det v : ℝ)| := by
    rw [volume_eq e B w hw, hvol, one_mul]
  have hdim : finrank ℝ (Space n) = n := finrank_euclideanSpace.trans (Fintype.card_fin n)
  let _ : Fact (finrank ℝ (Space n) = n) := ⟨hdim⟩
  have hlt : |B.det v| < 2 := by
    have h := e.toBasis.orientation.abs_volumeForm_apply_le w
    rw [e.toBasis.orientation.volumeForm_robust e rfl, heq] at h
    exact_mod_cast h.trans_lt hp
  have hne : B.det v ≠ 0 := by
    have hzero : e.toBasis.det w ≠ 0 := (e.toBasis.is_basis_iff_det.mp
      ⟨hi, hi.span_eq_top_of_card_eq_finrank' finrank_euclideanSpace.symm⟩).ne_zero
    intro hx
    simp [hzero, hx] at heq
  have hone : |B.det v| = 1 :=
    le_antisymm (Int.le_of_lt_add_one hlt) (Int.one_le_abs hne)
  obtain ⟨C, hC⟩ := basis_of_det_one B v hone
  exact ⟨C, fun i => congrArg Subtype.val (congrFun hC i)⟩

/-- Any full set of independent short vectors below this bound is a
basis over the integers, in every dimension. -/
theorem short_basis {w : Fin n → Space n} {b : ℝ} (hvol : ZLattice.covolume L = 1)
    (hw : ∀ i, w i ∈ L) (hi : LinearIndependent ℝ w)
    (hshort : ∀ i, ‖w i‖ ≤ b) (hb : b ^ n < 2) :
    ∃ C : Basis (Fin n) ℤ L, ∀ i, (C i : Space n) = w i := by
  apply basis_of_small_product hvol hw hi
  calc
    ∏ i, ‖w i‖ ≤ ∏ _i : Fin n, b :=
      Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hshort i)
    _ = b ^ n := by simp
    _ < 2 := hb

end GrossCrossings.Directional.WindowIntegral
