import GrossCrossings.Directional.LensSlope52
import GrossCrossings.Directional.LensJumpDensity52

/-! # Divergence of the mean signed jump over all exponents

There is no assumption on a preceding Euler class. Only the explicit subsequence
of large jumps and the nonnegative jumps at the other powers are needed.
-/

namespace GrossCrossings.Directional.LensMeanJump52

open Finset Filter LensRay46Growth LensJumpDensity52

variable {p : ℕ}

noncomputable def total (p N : ℕ) [NeZero p] : ℤ :=
  ∑ a ∈ Icc 1 N, LensSlope52.jump p a

/-- The sum of the pointwise lower bounds at the first k progression terms. -/
theorem sum_progression (hp : p.Prime) (k : ℕ) :
    (∑ j ∈ range k, ((2*(1+p^2*j)*(p-1)+2 : ℕ) : ℤ)) =
    2*(p:ℤ)*k + ((p:ℤ)-1)*p^2*k*((k:ℤ)-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast [Nat.cast_sub hp.one_lt.le]
    ring

variable [NeZero p]

theorem total_lower (hp : p.Prime) (ho : Odd p) (N : ℕ) :
    let k : ℤ := ↑(N / period p)
    2*(p:ℤ)*k + ((p:ℤ)-1)*p^2*k*(k-1) ≤ total p N := by
  let S := range (N / period p)
  have hinj : Function.Injective (exponent p) := by
    intro i j he
    apply (increasing hp).injective
    exact congrArg (fun a => p^a) he
  have hsub : S.image (exponent p) ⊆ Icc 1 N := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    have hj' : j+1 ≤ N / period p := mem_range.mp hj
    have hb : 2*p-1 ≤ period p := Nat.le_mul_of_pos_right _ (pow_pos hp.pos 2)
    have hu : period p * (j+1) ≤ N :=
      (Nat.mul_le_mul_left _ hj').trans (Nat.mul_div_le _ _)
    rw [Nat.mul_add,Nat.mul_one] at hu
    apply mem_Icc.mpr
    rw [progression]
    have := hp.two_le
    omega
  dsimp only
  rw [← sum_progression hp]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun a => LensSlope52.jump p a) hsub
    (fun a _ _ => LensSlope52.jump_nonneg hp ho a))
  rw [sum_image hinj.injOn]
  exact sum_le_sum (fun j _ => signed_lower hp ho j)

theorem average_diverges (hp : p.Prime) (ho : Odd p) :
    Tendsto (fun N : ℕ => (total p N : ℝ) / N) atTop atTop := by
  refine tendsto_atTop.2 (fun r => ?_)
  obtain ⟨L,hL⟩ := exists_nat_gt r
  let D := period p
  have hD : 0 < D := period_pos hp
  filter_upwards [eventually_ge_atTop (D*(2*D*L+1))] with N hN
  let k := N / D
  have hk : 2*D*L+1 ≤ k := (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; exact hN)
  have hk' : 1 ≤ k := by omega
  have hN' : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hu : N ≤ (2*k)*D := by
    have hl : N < (k+1)*D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self k)
    exact hl.le.trans (Nat.mul_le_mul_right D (by omega))
  have hv : L*N ≤ k*(k-1) := calc
    _ ≤ L*((2*k)*D) := Nat.mul_le_mul_left L hu
    _ = k*(2*D*L) := by ring
    _ ≤ k*(k-1) := Nat.mul_le_mul_left k (by omega)
  have he : ((k*(k-1) : ℕ) : ℤ) ≤ total p N := by
    rw [Nat.cast_mul, Nat.cast_sub hk', Nat.cast_one]
    apply le_trans _ (total_lower hp ho N)
    have ht : 1 ≤ ((p:ℤ)-1)*p^2 := by
      have hp' : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
      have hp'' : (1:ℤ) ≤ (p:ℤ)^2 := by nlinarith
      exact one_le_mul_of_one_le_of_one_le (by omega) hp''
    have hkz : (1:ℤ) ≤ k := by exact_mod_cast hk'
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) ht) (by omega))
  apply hL.le.trans
  rw [le_div_iff₀ (by positivity : (0:ℝ) < N)]
  exact_mod_cast le_trans (show ((L*N:ℕ) : ℤ) ≤ ((k*(k-1) : ℕ) : ℤ) by exact_mod_cast hv) he

end GrossCrossings.Directional.LensMeanJump52
