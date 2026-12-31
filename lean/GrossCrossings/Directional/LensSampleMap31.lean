import GrossCrossings.Directional.LensData31
import GrossCrossings.Directional.LensShort31
import GrossCrossings.Directional.LensSamples31

/-! # A difference map from simultaneous polynomial samples

Conjugating the first factor gives the inverse character. A common
nonzero sample guarantees that the resulting vector can be normalized.
-/

noncomputable section
namespace GrossCrossings.Directional.LensSampleMap31

open LensSphere31
open LensSamples31 (sample)
open scoped ComplexConjugate

variable {p n : ℕ} [NeZero p]

private def value (x : S (n + 1)) (i : Fin (2 * n + 1)) : ℂ :=
  sample n (x : E (n + 1)) i

private theorem continuous_value (i : Fin (2 * n + 1)) :
    Continuous (fun x : S (n + 1) => value x i) := by
  unfold value sample
  apply continuous_finsetSum
  intro j _
  exact ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℂ) j).comp
    continuous_subtype_val).mul continuous_const

private theorem value_smul (a : C p) (x : S (n + 1)) (i : Fin (2 * n + 1)) :
    value (a • x) i = (a.val : ℂ) * value x i := by
  simp only [value, sample, smul_val, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private def raw (z : S (n + 1) × S (n + 1)) : E (2 * n + 1) :=
  WithLp.toLp 2 (fun i => conj (value z.1 i) * value z.2 i)

private theorem continuous_raw : Continuous (raw (n := n)) := by
  have h : Continuous (fun z : S (n + 1) × S (n + 1) =>
      fun i => conj (value z.1 i) * value z.2 i) := by
    apply continuous_pi
    intro i
    exact ((continuous_value i).comp continuous_fst).star.mul
      ((continuous_value i).comp continuous_snd)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (2 * n + 1) => ℂ)).comp h

private theorem coeff_ne (x : S (n + 1)) : ⇑(x : E (n + 1)) ≠ 0 := by
  intro h
  apply ne_zero_of_mem_unit_sphere x
  apply PiLp.ext
  intro j
  exact congrFun h j

private theorem raw_ne_zero (z : S (n + 1) × S (n + 1)) : raw z ≠ 0 := by
  obtain ⟨i, hx, hy⟩ := LensSamples31.exists_sample (coeff_ne z.1) (coeff_ne z.2)
  intro h
  have hzero : conj (value z.1 i) * value z.2 i = 0 :=
    congrArg (fun v : E (2 * n + 1) => v i) h
  have hstar : conj (value z.1 i) ≠ 0 := by simpa [value] using hx
  exact mul_ne_zero hstar hy hzero

private theorem raw_smul (a b : C p) (x y : S (n + 1)) :
    raw (a • x, b • y) = ((a⁻¹ * b).val : ℂ) • raw (x, y) := by
  apply PiLp.ext
  intro i
  change conj (value (a • x) i) * value (b • y) i =
    ((a⁻¹ * b).val : ℂ) * (conj (value x i) * value y i)
  rw [value_smul, value_smul, map_mul, Complex.conj_rootsOfUnity a.property, mul_mul_mul_comm]
  rfl

/-- Sampling the two degree-at-most-`n` polynomials in the same coordinates
gives a difference map for every positive cyclic order. -/
theorem difference (p n : ℕ) [NeZero p] :
    LensData31.Difference p (n + 1) (2 * n + 1) := by
  refine ⟨fun z => LensShort31.toSphere (raw z) (raw_ne_zero z),
    LensShort31.continuous_toSphere continuous_raw raw_ne_zero, ?_⟩
  intro a b x y
  apply Subtype.ext
  rw [LensShort31.toSphere_val, smul_val, LensShort31.toSphere_val, raw_smul]
  unfold NormedSpace.normalize
  rw [norm_smul, norm_scalar, one_mul, smul_comm]

#print axioms difference
end GrossCrossings.Directional.LensSampleMap31
