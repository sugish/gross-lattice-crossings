import GrossCrossings.Directional.FejerPower

/-!
A finite power-sum argument. A family is indexed by a finite set,
so equal complex numbers at different indices retain their multiplicity.
The passage to infinite families of zeros is a separate step.
-/
open Finset
open scoped ComplexConjugate

namespace GrossCrossings.Directional
variable {ι : Type*} {S : Finset ι} {z : ι → ℂ} {i : ι} {N : ℕ} {c : ℝ}

namespace Fejer

/-- Tilt towards one chosen point on the circle. -/
theorem mass_lower (hi : i ∈ S) (hz : ∀ j ∈ S, ‖z j‖ ≤ 1) (h₁ : ‖z i‖ = 1)
    (N : ℕ) :
    (N:ℝ)/4 < (∑ j ∈ S, tilted (conj (z i)) (z j) N) + 2*(∑ j ∈ S, ‖z j‖) := by
  classical
  have hu : ‖conj (z i)‖ = 1 := by simpa using h₁
  rw [mul_sum,← sum_add_distrib,← add_sum_erase _ _ hi]
  apply lt_add_of_lt_of_nonneg (tilted_peak h₁ N)
  exact sum_nonneg fun j hj => tilted_lower hu (hz j (mem_of_mem_erase hj)) N

/-- If no real power sum exceeds c, the same tilt has total at most cN. -/
theorem mass_upper {u : ℂ} (hu : ‖u‖ = 1) (hc : 0 ≤ c)
    (h : ∀ m ∈ Icc 1 N, (∑ j ∈ S, z j ^ m).re ≤ c) :
    (∑ j ∈ S, tilted u (z j) N) ≤ c*N := by
  unfold tilted
  rw [sum_comm]
  calc
    _ ≤ ∑ m ∈ Icc 1 N, 2*c*(1-(m:ℝ)/((N:ℝ)+1)) := by
      refine sum_le_sum ?_
      intro m hm
      rw [← mul_sum,← Complex.re_sum]
      have hN : (m:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hm).2
      have hw : 0 ≤ 1-(m:ℝ)/((N:ℝ)+1) := by
        apply sub_nonneg.mpr
        apply (div_le_iff₀ (by positivity : (0:ℝ) < N+1)).mpr
        linarith only [hN]
      have ha := Complex.abs_re_le_norm (u^m)
      rw [norm_pow,hu,one_pow,abs_le] at ha
      have h₀ : 0 ≤ 1+(u^m).re := by linarith only [ha.1]
      linarith only [mul_le_mul_of_nonneg_left (h m hm) (mul_nonneg hw h₀),
        mul_le_mul_of_nonneg_left ha.2 (mul_nonneg hw hc)]
    _ = c*N := by
      have weights : (∑ m ∈ Icc 1 N, (1-(m:ℝ)/((N:ℝ)+1))) = (N:ℝ)/2 := by
        simpa [fejerPower] using fejer_one N
      rw [← mul_sum,weights]
      ring

end Fejer

/-- A free choice of target level, in terms of the available length and mass. -/
theorem fejer_power_level (hi : i ∈ S) (hz : ∀ j ∈ S, ‖z j‖ ≤ 1) (h₁ : ‖z i‖ = 1)
    (hc : 0 ≤ c) (hsize : c*N+2*(∑ j ∈ S, ‖z j‖) ≤ (N:ℝ)/4) :
    ∃ m ∈ Icc 1 N, c < (∑ j ∈ S, z j ^ m).re := by
  by_contra! h
  have hu : ‖conj (z i)‖ = 1 := by simpa using h₁
  linarith only [Fejer.mass_lower hi hz h₁ N,Fejer.mass_upper hu hc h,hsize]

theorem fejer_power_sum (hi : i ∈ S) (hz : ∀ j ∈ S, ‖z j‖ ≤ 1) (h₁ : ‖z i‖ = 1)
    (hsize : 16*(∑ j ∈ S, ‖z j‖) ≤ (N:ℝ)) :
    ∃ m ∈ Icc 1 N, (1:ℝ)/8 < (∑ j ∈ S, z j ^ m).re :=
  fejer_power_level hi hz h₁ (by norm_num) (by linarith only [hsize])

theorem fejer_power_sum_forty (hi : i ∈ S) (hz : ∀ j ∈ S, ‖z j‖ ≤ 1) (h₁ : ‖z i‖ = 1)
    (hsize : 40*(∑ j ∈ S, ‖z j‖) ≤ (N:ℝ)) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧ (1:ℝ)/8 ≤ (∑ j ∈ S, z j ^ m).re := by
  have h₀ : 0 ≤ ∑ j ∈ S, ‖z j‖ := sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨m,hm,hl⟩ := fejer_power_sum hi hz h₁
    (show 16*(∑ j ∈ S, ‖z j‖) ≤ (N:ℝ) by linarith only [hsize,h₀])
  exact ⟨m,(mem_Icc.mp hm).1,(mem_Icc.mp hm).2,hl.le⟩

end GrossCrossings.Directional
