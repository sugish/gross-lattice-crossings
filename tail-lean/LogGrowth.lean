import ExplicitInput

/-!
# Pointwise growth of a moving sum on the Gross spectrum

The bin estimate controls both signs of the frequency. The harmonic
bound after taking absolute values loses at most one further logarithm.
-/

noncomputable section
namespace LogGrowth
open Finset Filter Asymptotics

private def w (n : ℤ) : ℝ := (1 + |(n : ℝ)|)⁻¹

private theorem harmonic_slots (T : Finset ℤ) (N : ℕ) (hT : ∀ n ∈ T, n.natAbs < N) :
    ∑ n ∈ T, w n ≤ 2 * (1 + Real.log N) := by
  let P := (range N).image (fun k : ℕ => (k : ℤ))
  let Q := (range N).image (fun k : ℕ => -(k : ℤ))
  have hp : ∑ n ∈ P, w n = harmonic N := by
    unfold P
    rw [sum_image (by intro a _ b _ h; exact Int.ofNat_inj.mp h)]
    simp [w, harmonic, add_comm]
  have hq : ∑ n ∈ Q, w n = harmonic N := by
    unfold Q
    rw [sum_image (by intro a _ b _ h; exact Int.ofNat_inj.mp (neg_injective h))]
    simp [w, harmonic, add_comm]
  have hw (n : ℤ) : 0 ≤ w n := by unfold w; positivity
  have hsub : T ⊆ P ∪ Q := by
    intro n hn
    have ht := mem_range.mpr (hT n hn)
    rcases le_total 0 n with h | h
    · exact mem_union_left _ (mem_image.mpr ⟨n.natAbs,ht,by rw [Int.natCast_natAbs, abs_of_nonneg h]⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨n.natAbs,ht,by rw [Int.natCast_natAbs, abs_of_nonpos h, neg_neg]⟩)
  calc
    _ ≤ ∑ n ∈ P ∪ Q, w n := sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hw n)
    _ ≤ (∑ n ∈ P, w n) + ∑ n ∈ Q, w n := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun n _ => hw n)
    _ ≤ _ := by rw [hp,hq]; linarith [harmonic_le_one_add_log N]

private theorem log_le {u x : ℝ} (hu : 4 ≤ u) (hx : 0 < x) (h : x ≤ Real.exp u + 3) :
    Real.log x ≤ u + 3 := by
  have he : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr (by linarith)
  have hl := Real.log_le_log hx (show x ≤ 4 * Real.exp u by linarith)
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hl
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

/-- A pointwise bound with no cancellation between distinct frequencies.
The heights need not be separated. -/
theorem signal_le {b : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ r : ℝ, 0 ≤ r → ∀ n : ℤ, BinTail.mass (Spectrum.F r) b n ≤
      C * Real.log (2 + |(n : ℝ)|) / (1 + |(n : ℝ)|))
    {u : ℝ} (hu : 4 ≤ u) :
    ‖MovingSeries.signal Spectrum.F b u‖ ≤ 8 * C * u^2 := by
  let s := Spectrum.F (Real.exp u)
  let T := s.image BinTail.slot
  let N := ⌈Real.exp u⌉₊ + 2
  have hT (n : ℤ) (hn : n ∈ T) : |(n : ℝ)| ≤ Real.exp u + 1 := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hn
    have h := abs_le.mp (Spectrum.mem_iff.mp ht).1
    unfold BinTail.slot
    rw [abs_le]
    constructor <;> linarith [Int.floor_le t, Int.lt_floor_add_one t]
  have hN (n : ℤ) (hn : n ∈ T) : n.natAbs < N := by
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_natAbs, Int.cast_abs]
    unfold N
    push_cast
    linarith [hT n hn, Nat.le_ceil (Real.exp u)]
  have hu' : 0 ≤ u := by linarith
  have hlog : Real.log (N : ℝ) ≤ u + 3 := by
    apply log_le hu (by unfold N; positivity)
    unfold N
    push_cast
    linarith [Nat.ceil_lt_add_one (Real.exp_pos u).le]
  have hsum : ∑ t ∈ s, ‖b t‖ = ∑ n ∈ T, BinTail.mass s b n := by
    simpa only [mul_one] using BinTail.group_slots s b T
      (fun _ ht => mem_image_of_mem _ ht) (fun _ => 1)
  have hmass (n : ℤ) (hn : n ∈ T) : BinTail.mass s b n ≤ C * (2*u) * w n := by
    have hl : Real.log (2 + |(n:ℝ)|) ≤ 2 * u :=
      (log_le hu (by positivity) (by linarith [hT n hn])).trans (by linarith)
    refine (hb _ (Real.exp_pos u).le n).trans ?_
    rw [div_eq_mul_inv, w]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hC) (by positivity)
  calc
    _ ≤ ∑ t ∈ s, ‖b t‖ := by
      unfold MovingSeries.signal UniformFourier.poly
      exact (norm_sum_le _ _).trans (by simp only [norm_mul, UniformFourier.norm_wave, mul_one]; exact le_rfl)
    _ ≤ ∑ n ∈ T, C * (2*u) * w n := by rw [hsum]; exact sum_le_sum hmass
    _ = C * (2*u) * ∑ n ∈ T, w n := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (2*u) * (2 * (2*u)) :=
      mul_le_mul_of_nonneg_left ((harmonic_slots T N hN).trans (by linarith)) (by positivity)
    _ = _ := by ring

theorem signal_bound {b : ℝ → ℂ} (h : GlueSeries.BinBound Spectrum.F b) :
    MovingSeries.signal Spectrum.F b =O[atTop] (fun u : ℝ => u^2) := by
  obtain ⟨C,hC,hb⟩ := h
  refine IsBigO.of_bound (8*C) ?_
  filter_upwards [eventually_ge_atTop (4:ℝ)] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)]
  exact signal_le hC hb hu

end LogGrowth
end

#print axioms LogGrowth.signal_le
#print axioms LogGrowth.signal_bound
