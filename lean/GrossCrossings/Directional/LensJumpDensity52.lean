import GrossCrossings.Directional.LensRay46Growth
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Positive lower density of large TC jumps among the exponents

For every odd prime p the exponents a = (2p-1)(1+p²j) form a progression
of step (2p-1)p². At every such a the signed jump at m = p^a is at least
2 + 2(p-1)a/(2p-1). Thus even the endpoint slope gives a strict threshold.

We count exponents 1 ≤ a ≤ N. This says nothing about the density of
the corresponding powers among all dimension indices m.
-/

noncomputable section
namespace GrossCrossings.Directional.LensJumpDensity52

open LensProfile31 LensRay46Growth Filter Topology

variable {p : ℕ} {r : ℝ}

/-- Signed difference of the actual reduced complexities. -/
def delta (p : ℕ) [NeZero p] (a : ℕ) : ℤ :=
  ((T p (p^a)).toNat : ℤ) - ((T p (p^a-1)).toNat : ℤ)

def period (p : ℕ) : ℕ := (2*p-1)*p^2

def critical (p : ℕ) : ℝ := 2*((p : ℝ)-1)/(2*(p : ℝ)-1)

def large (p : ℕ) [NeZero p] (r : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun a => r * (a : ℝ) < (delta p a : ℝ))

def fraction (p : ℕ) [NeZero p] (r : ℝ) (N : ℕ) : ℝ :=
  ((large p r N).card : ℝ) / (N : ℝ)

theorem period_pos (hp : p.Prime) : 0 < period p :=
  Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos 2)

theorem progression (p j : ℕ) : exponent p j = (2*p-1) + period p * j := by
  rw [exponent,period,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]

/-- The strict threshold survives at equality because of the additive 2. -/
theorem exceeds (hp : p.Prime) (ho : Odd p) (hr : r ≤ critical p) (j : ℕ) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    r * (exponent p j : ℝ) < (delta p (exponent p j) : ℝ) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  change _ < (jump p j : ℝ)
  have h₂ : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hd : 0 < 2*(p : ℝ)-1 := by linarith
  have hs : (2*(p : ℝ)-2) * (exponent p j : ℝ) ≤
      (2*(p : ℝ)-1) * ((jump p j : ℝ)-2) := by
    exact_mod_cast (LensRay46Growth.slope hp ho j)
  calc
    _ ≤ critical p * (exponent p j : ℝ) := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)
    _ ≤ (jump p j : ℝ) - 2 := by
      rw [critical,div_mul_eq_mul_div]
      apply (div_le_iff₀ hd).mpr
      linarith
    _ < _ := by linarith

/-- One witness in each complete period, with no asymptotic error. -/
theorem count (hp : p.Prime) (ho : Odd p) (hr : r ≤ critical p) (N : ℕ) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    N / period p ≤ (large p r N).card := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hinj : Function.Injective (exponent p) := by
    intro i j he
    apply (increasing hp).injective
    exact congrArg (fun a => p^a) he
  let S := Finset.range (N / period p)
  have hsub : S.image (exponent p) ⊆ large p r N := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    have hj' : j+1 ≤ N / period p := Finset.mem_range.mp hj
    have hb : 2*p-1 ≤ period p := Nat.le_mul_of_pos_right _ (pow_pos hp.pos 2)
    have hu : period p * (j+1) ≤ N :=
      (Nat.mul_le_mul_left _ hj').trans (Nat.mul_div_le _ _)
    rw [Nat.mul_add,Nat.mul_one] at hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_,exceeds hp ho hr j⟩
    rw [progression]
    have := hp.two_le
    omega
  have h := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj,show S.card = N / period p from
    Finset.card_range _] at h

/-- The error from truncating a period is at most 1/N. -/
theorem fraction_lower (hp : p.Prime) (ho : Odd p) (hr : r ≤ critical p)
    {N : ℕ} (hN : 0 < N) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    1 / (period p : ℝ) - 1 / (N : ℝ) ≤ fraction p r N := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hn : N ≤ period p * ((large p r N).card + 1) :=
    (Nat.lt_mul_div_succ N (period_pos hp)).le.trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (count hp ho hr N) 1))
  rw [fraction, sub_le_iff_le_add, ← add_div,
    div_le_div_iff₀ (Nat.cast_pos.mpr (period_pos hp)) (Nat.cast_pos.mpr hN),
    one_mul, mul_comm _ (period p : ℝ)]
  exact_mod_cast hn

/-- Lower asymptotic density among positive exponents, for every fixed odd prime.
The frequency itself need not converge. -/
theorem lower_density (hp : p.Prime) (ho : Odd p) (hr : r ≤ critical p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    1 / (period p : ℝ) ≤ liminf (fraction p r) atTop := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hu : ∀ᶠ n in atTop, fraction p r n ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hc : (large p r n).card ≤ n := by
      have h := Finset.card_le_card (Finset.filter_subset
        (fun a : ℕ => r * (a : ℝ) < (delta p a : ℝ)) (Finset.Icc 1 n))
      rwa [Nat.card_Icc, Nat.add_sub_cancel] at h
    rw [fraction,div_le_iff₀ (Nat.cast_pos.mpr hn),one_mul]
    exact_mod_cast hc
  have hz : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => 1 / (period p : ℝ) - 1 / (n : ℝ)) atTop
      (𝓝 (1 / (period p : ℝ))) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := 1 / (period p : ℝ))).sub hz
  by_contra! h
  obtain ⟨x,hx,hy⟩ := exists_between h
  apply hx.not_ge
  apply le_liminf_of_le (IsCoboundedUnder.of_frequently_le hu.frequently)
  filter_upwards [eventually_gt_atTop (0 : ℕ),ht.eventually (lt_mem_nhds hy)] with n hn hxn
  change x < 1 / (period p : ℝ) - 1 / (n : ℝ) at hxn
  exact hxn.le.trans (fraction_lower hp ho hr hn)

#print axioms exceeds
#print axioms count
#print axioms fraction_lower
#print axioms lower_density

end GrossCrossings.Directional.LensJumpDensity52
