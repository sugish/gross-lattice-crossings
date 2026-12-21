import GrossCrossings.Directional.LawAxisLower
import GrossCrossings.Directional.LawShort

/-!
# Separating the actual short-axis and long-axis tests

The limit for a closed tail is approached from above in the ratio
variable. For each fixed real cutoff the strict long-axis obstruction
has a positive gap uniform in the prime.
-/

open Filter Topology
namespace GrossCrossings.Directional.LongAxis

variable {p : ℕ} {x δ : ℝ}

/-- The preceding grid point is **strictly** smaller even when x itself
is on the grid. The integer 3600 is the lcm of 1, 4, 9, 16, 25 and 36. -/
noncomputable def previous (x : ℝ) : ℝ := ((⌈3600*x⌉ : ℝ)-1)/3600

theorem previous_bounds (hx : 20 < x) : 0 < previous x ∧ previous x < x := by
  unfold previous
  constructor
  · linarith only [Int.le_ceil (3600*x), hx]
  · linarith only [Int.ceil_lt_add_one (3600*x)]

theorem previous_cut {d w : ℤ} (hw : 1 ≤ w ∧ w ≤ 6)
    (h : (d:ℝ) < (w:ℝ)^2*x) : (d:ℝ) ≤ (w:ℝ)^2 * previous x := by
  have hdiv : w^2 ∣ 3600 := by
    rcases (show w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨k,hk⟩ := hdiv
  have hk₀ : (0:ℤ) < k := pos_of_mul_pos_right
    (by rw [← hk]; decide : (0:ℤ) < w^2*k) (sq_nonneg _)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk₀
  have he : (k:ℝ)*(w:ℝ)^2 = 3600 := by
    rw [mul_comm]
    exact_mod_cast hk.symm
  have hceil : k*d < ⌈3600*x⌉ := by
    apply Int.lt_ceil.mpr
    rw [Int.cast_mul, ← he, mul_assoc]
    exact mul_lt_mul_of_pos_left h hk'
  have hsub : (k:ℝ)*d ≤ (⌈3600*x⌉:ℝ)-1 := by
    exact_mod_cast (show k*d ≤ ⌈3600*x⌉-1 by omega)
  apply le_of_mul_le_mul_left _ hk'
  rw [← mul_assoc, he, previous]
  linarith only [hsub]

/-- Each obstruction is realized above the same threshold at all large
primes. The size bound on the prime is uniform in the long-axis data. -/
theorem LongCondition.exceeds (h : LongCondition p x) (hp : p.Prime)
    (hlarge : 138240 ≤ p) (hx : 20 < x) (hsize : (36*x)^2 ≤ (p:ℝ)) :
    1/6 + 1/(6*previous x) < primeRatio matrixMaximum p := by
  obtain ⟨d,w,b,u,v,hd,he,hw,hcut,hdiv⟩ := h
  have hwp : 1 ≤ (w:ℝ) := by exact_mod_cast hw.1
  have hw' : (w:ℝ) ≤ 6 := by exact_mod_cast hw.2
  have h36 : (w:ℝ)^2 ≤ 36 := by nlinarith only [hwp,hw']
  have hle := hcut.le.trans (mul_le_mul_of_nonneg_right h36 (by linarith only [hx]))
  have hdp : d^2 ≤ (p:ℤ) := by
    have hd₀ : (0:ℝ) ≤ d := by exact_mod_cast (show 0 ≤ d by omega)
    exact_mod_cast (pow_le_pow_left₀ hd₀ hle 2).trans hsize
  exact matrix_ratio_gt hp hlarge hd he hw hdp hdiv (previous_bounds hx).1
    (previous_cut hw hcut)

/-- A fixed positive gap, depending only on x. -/
theorem uniform_gap (hx : 20 < x) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ p : ℕ in atTop, p.Prime → LongCondition p x →
      1/6+1/(6*x)+η < primeRatio matrixMaximum p := by
  obtain ⟨hy,hyx⟩ := previous_bounds hx
  have hη : 1/(6*x) < 1/(6*previous x) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith only [hyx])
  refine ⟨1/(6*previous x) - 1/(6*x), sub_pos.mpr hη, ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt ((36*x)^2)
  filter_upwards [eventually_ge_atTop (max 138240 N)] with p hp
  intro hpr h
  have hs : (36*x)^2 ≤ (p:ℝ) :=
    hN.le.trans (by exact_mod_cast (show N ≤ p by omega))
  linarith only [h.exceeds hpr (by omega) hx hs]

/-- Exact reduction of the observed upper test to two disjoint ranges
of axes. Both tests can hold at one prime. Neither needs the value of
the global maximum in its definition. -/
theorem matrix_gap (hx : 20 < x) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ p : ℕ in atTop, p.Prime →
      (primeRatio matrixMaximum p ≤ 1/6+1/(6*x)+δ ↔
        ¬ ShortHit p x δ ∧ ¬ LongCondition p x) := by
  obtain ⟨η,hη,hgap⟩ := uniform_gap hx
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη)]
    with δ (hδ : 0 < δ) (hδη : δ < η)
  have hx' : 0 < x := by linarith only [hx]
  filter_upwards [hgap,matrix_upper hx' hδ,eventually_ge_atTop 138240]
    with p hlo hhi hlarge
  intro hp
  constructor
  · intro h
    exact ⟨fun a => not_lt_of_ge h (a.exceeds hp hlarge),
      fun a => not_lt_of_ge h ((add_lt_add_right hδη _).trans (hlo hp a))⟩
  · intro h
    by_contra! h'
    rcases hhi hp h' with a | a
    · exact h.1 (a.hit hp hlarge hx' hδ h')
    · exact h.2 a

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.uniform_gap
#print axioms GrossCrossings.Directional.LongAxis.matrix_gap
