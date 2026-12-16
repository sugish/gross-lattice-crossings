import GrossCrossings.Directional.FejerBound
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
An absolutely summable family can be indexed with multiplicities.  We use
the net of finite subsums, so the proof needs no choice of an enumeration.
-/

open Filter Topology Finset

namespace GrossCrossings.Directional
variable {ι : Type*} {z : ι → ℂ} {i : ι} {N : ℕ} {D : ℝ}

namespace Fejer

/-- A single nonzero term supplies a finite nonempty superlevel set. -/
theorem maximum (hs : Summable fun j => ‖z j‖) (hi : 0 < ‖z i‖) :
    ∃ j, ∀ k, ‖z k‖ ≤ ‖z j‖ := by
  classical
  have hf : {k | ¬ ‖z k‖ < ‖z i‖}.Finite :=
    eventually_cofinite.mp (hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hi))
  have he : i ∈ hf.toFinset := by simp
  obtain ⟨j, _, hj⟩ := hf.toFinset.exists_max_image (fun k => ‖z k‖) ⟨i, he⟩
  refine ⟨j, fun k => ?_⟩
  by_cases hk : ‖z k‖ < ‖z i‖
  · exact hk.le.trans (hj i he)
  · exact hj k (hf.mem_toFinset.mpr hk)

theorem normalized_pow (hs : Summable fun j => ‖z j‖) (hz : ∀ j, ‖z j‖ ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) : Summable (fun j => z j ^ m) := by
  apply Summable.of_norm_bounded hs
  intro j
  rw [norm_pow]
  simpa using pow_le_pow_of_le_one (norm_nonneg _) (hz j) hm

/-- If every candidate fails strictly in the limit, they all fail on one
finite set containing the distinguished term. -/
theorem normalized (hs : Summable fun j => ‖z j‖) (hz : ∀ j, ‖z j‖ ≤ 1)
    (hi : ‖z i‖ = 1) (hsize : 16 * (∑' j, ‖z j‖) ≤ (N : ℝ)) :
    ∃ m ∈ Icc 1 N, (1 : ℝ) / 8 ≤ (∑' j, z j ^ m).re := by
  classical
  by_contra! hbad
  have hall : ∀ᶠ S : Finset ι in atTop, ∀ m ∈ Icc 1 N,
      (∑ j ∈ S, z j ^ m).re < 1 / 8 := by
    apply (eventually_all_finset _).mpr
    intro m hm
    have ht : Tendsto (fun S : Finset ι => ∑ j ∈ S, z j ^ m) atTop
        (𝓝 (∑' j, z j ^ m)) := (normalized_pow hs hz (mem_Icc.mp hm).1).hasSum
    exact (Complex.continuous_re.continuousAt.tendsto.comp ht).eventually
      (gt_mem_nhds (hbad m hm))
  obtain ⟨S, hS, hmem⟩ := (hall.and (eventually_ge_atTop ({i} : Finset ι))).exists
  have he : i ∈ S := hmem (by simp : i ∈ ({i} : Finset ι))
  have hmass := hs.sum_le_tsum S (fun _ _ => norm_nonneg _)
  obtain ⟨m, hm, hstrict⟩ := fejer_power_sum he (fun j _ => hz j) hi
    (show 16 * (∑ j ∈ S, ‖z j‖) ≤ (N : ℝ) by linarith only [hmass, hsize])
  exact (not_lt_of_ge hstrict.le) (hS m hm)

end Fejer

/-- With the sharper finite estimate we can use the ceiling of 16M. -/
theorem fejer_infinite_seventeen (hs : Summable fun j => ‖z j‖) (hd : 0 < D)
    (hmax : ∀ j, ‖z j‖ ≤ D) (hi : ‖z i‖ = D) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ 17 * ((∑' j, ‖z j‖) / D) ∧
      Summable (fun j => z j ^ m) ∧ D ^ m / 8 ≤ (∑' j, z j ^ m).re := by
  let M := (∑' j, ‖z j‖) / D
  have hM : 1 ≤ M := by
    apply (le_div_iff₀ hd).mpr
    rw [one_mul, ← hi]
    exact hs.le_tsum i (fun _ _ => norm_nonneg _)
  let w : ι → ℂ := fun j => z j / (D : ℂ)
  have hn (j : ι) : ‖w j‖ = ‖z j‖ / D := by
    simp [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  have hw : ∀ j, ‖w j‖ ≤ 1 := by
    intro j
    rw [hn, div_le_iff₀ hd, one_mul]
    exact hmax j
  have hw₁ : ‖w i‖ = 1 := by rw [hn, hi, div_self hd.ne']
  have hsw : Summable (fun j => ‖w j‖) := by
    simp_rw [hn]
    exact hs.div_const D
  have hsize : 16 * (∑' j, ‖w j‖) ≤ (⌈16 * M⌉₊ : ℝ) := by
    simp_rw [hn]
    rw [tsum_div_const]
    exact Nat.le_ceil _
  obtain ⟨m, hm, hl⟩ := Fejer.normalized hsw hw hw₁ hsize
  obtain ⟨hm₁, hm₂⟩ := mem_Icc.mp hm
  have hm' : (m : ℝ) ≤ 17 * M := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 16 * M by linarith only [hM])
    have hcast : (m : ℝ) ≤ (⌈16 * M⌉₊ : ℝ) := by exact_mod_cast hm₂
    linarith only [hceil, hcast, hM]
  have hscale (j : ι) : z j ^ m = w j ^ m * (D : ℂ) ^ m := by
    rw [← mul_pow]
    unfold w
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')]
  refine ⟨m, hm₁, hm', ?_, ?_⟩
  · simp_rw [hscale]
    exact (Fejer.normalized_pow hsw hw hm₁).mul_right _
  · have he : (∑' j, z j ^ m) = (∑' j, w j ^ m) * (D : ℂ) ^ m := by
      rw [← tsum_mul_right]
      exact tsum_congr hscale
    rw [he, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    linarith only [mul_le_mul_of_nonneg_right hl (pow_nonneg hd.le m)]

/-- The bound in (4), with convergence of the selected power sum explicit. -/
theorem fejer_infinite (hs : Summable fun j => ‖z j‖) (hd : 0 < D)
    (hmax : ∀ j, ‖z j‖ ≤ D) (hi : ‖z i‖ = D) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ 41 * ((∑' j, ‖z j‖) / D) ∧
      Summable (fun j => z j ^ m) ∧ D ^ m / 8 ≤ (∑' j, z j ^ m).re := by
  obtain ⟨m, hm, hu, hsum, hl⟩ := fejer_infinite_seventeen hs hd hmax hi
  have hp : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  exact ⟨m, hm, by linarith only [hu, hp], hsum, hl⟩

end GrossCrossings.Directional
