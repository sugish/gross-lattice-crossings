import GrossCrossings.Directional.LensSphere31
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A compact cover by maximal coordinate products

The products are defined on the ambient vector space. A maximizing index
can always be chosen on the product of unit spheres, and ties are allowed.
-/

noncomputable section

namespace GrossCrossings.Directional.LensCover37

open LensSphere31
open scoped ComplexConjugate

variable {p q : ℕ} [NeZero p]

def T (i : Fin q × Fin q) (z : E q × E q) : ℂ :=
  conj (z.1 i.1) * z.2 i.2

theorem contDiff_T (i : Fin q × Fin q) : ContDiff ℝ 1 (T i) := by
  have h : ContDiff ℝ 1 (conj : ℂ → ℂ) := (RCLike.conjCLE (K := ℂ)).contDiff
  exact (h.comp (by fun_prop : ContDiff ℝ 1 (fun z : E q × E q => z.1 i.1))).mul
    (by fun_prop : ContDiff ℝ 1 (fun z : E q × E q => z.2 i.2))

theorem T_smul (i : Fin q × Fin q) (a b : C p) (x y : S q) :
    T i (↑(a • x), ↑(b • y)) = ((a⁻¹ * b).val : ℂ) * T i (↑x, ↑y) := by
  simp only [T, smul_val, PiLp.smul_apply, smul_eq_mul, map_mul,
    Complex.conj_rootsOfUnity a.property]
  rw [mul_mul_mul_comm]
  rfl

def K (i : Fin q × Fin q) : Set (S q × S q) :=
  {z | ∀ j : Fin q × Fin q, ‖T j (↑z.1, ↑z.2)‖ ≤ ‖T i (↑z.1, ↑z.2)‖}

theorem compact_K (i : Fin q × Fin q) : IsCompact (K i) := by
  have h (j : Fin q × Fin q) :
      Continuous (fun z : S q × S q => ‖T j (↑z.1, ↑z.2)‖) :=
    ((contDiff_T j).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).norm
  rw [K, Set.ofPred_forall]
  exact (isClosed_iInter fun j => isClosed_le (h j) (h i)).isCompact

private theorem exists_coord (x : S q) : ∃ i : Fin q, (x : E q) i ≠ 0 := by
  by_contra! h
  exact ne_zero_of_mem_unit_sphere x (PiLp.ext h)

theorem cover (z : S q × S q) : ∃ i, z ∈ K i := by
  obtain ⟨j, _⟩ := exists_coord z.1
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin q × Fin q => ‖T i (↑z.1, ↑z.2)‖) ⟨(j, j), Finset.mem_univ _⟩
  exact ⟨i, fun k => hi k (Finset.mem_univ _)⟩

theorem T_ne_zero {i : Fin q × Fin q} {z : S q × S q} (hz : z ∈ K i) :
    T i (↑z.1, ↑z.2) ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_coord z.1
  obtain ⟨k, hk⟩ := exists_coord z.2
  have h : T (j, k) (↑z.1, ↑z.2) ≠ 0 := mul_ne_zero (by simpa using hj) hk
  exact norm_pos_iff.mp ((norm_pos_iff.mpr h).trans_le (hz (j, k)))

#print axioms contDiff_T
#print axioms T_smul
#print axioms compact_K
#print axioms cover
#print axioms T_ne_zero

end GrossCrossings.Directional.LensCover37
