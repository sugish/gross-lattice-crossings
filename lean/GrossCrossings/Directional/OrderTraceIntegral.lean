import GrossCrossings.OrderSubring
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The trace form of a full Hamilton order is integral

In an integral basis left multiplication by x has integer trace
t₁ = 4 Re(x). The traces t₂ and t₃ for its square and cube satisfy
t₁³ = 6 t₁ t₂ − 8 t₃, so evenness of t₁ follows without assuming
integrality of any reduced traces in advance.
-/

namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderSubring Matrix
noncomputable section

private def regularMatrix (x : H) : Matrix Four Four ℝ :=
  !![x.re, -x.imI, -x.imJ, -x.imK;
     x.imI, x.re, -x.imK, x.imJ;
     x.imJ, x.imK, x.re, -x.imI;
     x.imK, -x.imJ, x.imI, x.re]

private theorem regular_mul (x : H) (f : Four → H) :
    regularMatrix x * columns f = columns (fun i => x * f i) := by
  ext i j
  fin_cases i <;>
    simp [regularMatrix,columns,coords,Matrix.mul_apply,Fin.sum_univ_succ,
          Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;>
    ring

variable {S : Subring H} (b : Module.Basis Four ℤ S)

private theorem regular_trace (hb : (basisMatrix b).det ≠ 0) {x : H} (hx : x ∈ S) :
    ∃ z : ℤ, (z : ℝ) = 4*x.re := by
  obtain ⟨N,hn⟩ := columns_factor (basisMatrix b) (fun i => x * (b i : H))
    (fun i => (inSpan_basisMatrix_iff b _).mpr (S.mul_mem hx (b i).property))
  rw [← regular_mul] at hn
  change regularMatrix x * basisMatrix b = _ at hn
  have hu : IsUnit (basisMatrix b).det := isUnit_iff_ne_zero.mpr hb
  refine ⟨N.trace, ?_⟩
  calc
    _ = Matrix.trace (N.map (fun z => (z : ℝ))) := by
      simp [Matrix.trace, Fin.sum_univ_succ]
    _ = Matrix.trace ((basisMatrix b)⁻¹ * regularMatrix x * basisMatrix b) := by
      rw [Matrix.mul_assoc,hn,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.one_mul]
    _ = Matrix.trace (regularMatrix x) := by
      rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.one_mul]
    _ = 4*x.re := by simp [Matrix.trace,regularMatrix,Fin.sum_univ_succ]; ring

/-- Twice the real part of every element is integral. -/
theorem reduced_trace_integral (hb : (basisMatrix b).det ≠ 0) {x : H} (hx : x ∈ S) :
    ∃ z : ℤ, (z : ℝ) = 2*x.re := by
  obtain ⟨r,hr⟩ := regular_trace b hb hx
  obtain ⟨s,hs⟩ := regular_trace b hb (S.mul_mem hx hx)
  obtain ⟨t,ht⟩ := regular_trace b hb (S.mul_mem (S.mul_mem hx hx) hx)
  have hc : r^3 = 6*r*s-8*t := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [hr,hs,ht]
    simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
    ring
  have h₂ : (2 : ℤ) ∣ r^3 := ⟨3*r*s-4*t, by linarith only [hc]⟩
  obtain ⟨z,hz⟩ := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h₂
  rw [hz] at hr
  push_cast at hr
  exact ⟨z,by linarith only [hr]⟩

/-- All entries of the positive trace pairing are integers. -/
theorem trace_matrix_integral (hb : (basisMatrix b).det ≠ 0) :
    ∃ T : Matrix Four Four ℤ, T.map (fun z => (z : ℝ)) = traceGram (basisMatrix b) := by
  choose r hr using fun i => reduced_trace_integral b hb (b i).property
  choose s hs using fun i j =>
    reduced_trace_integral b hb (S.mul_mem (b i).property (b j).property)
  refine ⟨fun i j => r i * r j - s i j, ?_⟩
  ext i j
  rw [basisMatrix,traceGram_columns]
  change ((r i * r j - s i j : ℤ) : ℝ) = _
  push_cast
  rw [hr,hr,hs]
  simp [Quaternion.re_mul]
  ring

end
end GrossCrossings.Directional.GrossBridge
