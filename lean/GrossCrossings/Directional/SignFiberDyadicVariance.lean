import GrossCrossings.Directional.SignFiberPNT
import GrossCrossings.Directional.SignFiberWindow
import GrossCrossings.Directional.SignFiberRetilt

/-!
# Linear variance for a tilt on the prime scale

The last half of the input list suffices. The tilt can be a second
tilt chosen by the exact centering equation. Only its scale is used.
-/

namespace GrossCrossings.Directional.SignFiberDyadicVariance

open Filter Topology Real Finset SignFiberWindow SignFiberRetilt SignFiberTilt

noncomputable section

variable {p m : ℕ → ℕ} {w : ℕ → ℝ} {d : ℝ}

/-- A uniform comparison on the last half of the list. -/
theorem tail_bounds (hp : PrimeScale p) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ Ico (n / 2) n,
      (n : ℝ) * log n / 8 ≤ p i ∧ (p i : ℝ) ≤ 2 * ((n : ℝ) * log n) := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    (hp.eventually (Icc_mem_nhds (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (1:ℝ) < 2)))
  filter_upwards [eventually_ge_atTop (2*J + 4)] with n hn
  intro i hi
  obtain ⟨hil, hiu⟩ := mem_Ico.mp hi
  have hb : 2 ≤ (i:ℝ) := by exact_mod_cast (show 2 ≤ i by omega)
  have hlo : (n:ℝ) ≤ 2 * ((i:ℝ)+1) := by exact_mod_cast (show n ≤ 2 * (i+1) by omega)
  have hhi : (i:ℝ)+1 ≤ n := by exact_mod_cast (show i+1 ≤ n by omega)
  have hlog : 0 < log ((i:ℝ)+1) := log_pos (by linarith)
  have hlog' : log n ≤ 2 * log ((i:ℝ)+1) := by
    have hsq : (n:ℝ) ≤ ((i:ℝ)+1)^2 := by nlinarith
    have h := log_le_log (by linarith : (0:ℝ) < n) hsq
    simpa only [log_pow, Nat.cast_ofNat] using h
  have hden : 0 < ((i:ℝ)+1) * log ((i:ℝ)+1) := by positivity
  have h := hJ i (by omega)
  constructor
  · have hprod := mul_le_mul hlo hlog' (log_nonneg (by linarith : (1:ℝ) ≤ n)) (by positivity)
    linarith only [hprod, (le_div_iff₀ hden).1 h.1]
  · have hprod := mul_le_mul hhi (log_le_log (by positivity) hhi) hlog.le (by positivity)
    linarith only [hprod, (div_le_iff₀ hden).1 h.2]

/-- A lower bound for a single Bernoulli variance. -/
theorem coordinate {s t x : ℝ} (hd : 0 < d) (hs : 0 < s)
    (ht : d/2 * s ≤ t) (ht' : t ≤ 2*d*s)
    (hx : s/8 ≤ x) (hx' : x ≤ 2*s) :
    (d/2 / (2+2*d)) * ((1/8) / (2+2*d)) ≤ t/(x+t) * (1-t/(x+t)) := by
  have hden : 0 < x + t := by nlinarith
  have hsum : x+t ≤ (2+2*d)*s := by linarith
  have h₁ : d/2 / (2+2*d) ≤ t/(x+t) := by
    apply (div_le_div_iff₀ (by positivity) hden).2
    linarith only [mul_le_mul_of_nonneg_left hsum (show 0 ≤ d/2 by positivity),
      mul_le_mul_of_nonneg_right ht (show 0 ≤ 2+2*d by positivity)]
  have h₂ : (1/8) / (2+2*d) ≤ 1-t/(x+t) := by
    rw [show 1-t/(x+t) = x/(x+t) by field_simp; ring]
    apply (div_le_div_iff₀ (by positivity) hden).2
    linarith only [hsum, mul_le_mul_of_nonneg_right hx (show 0 ≤ 2+2*d by positivity)]
  exact mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁)

/-- Linear lower bound, uniform over the choice of the input sequence
and the tilt once the limiting ratio is fixed. -/
theorem linear (hp : PrimeScale p) (hm : Tendsto m atTop atTop) (hd : 0 < d)
    (hw : Tendsto (fun j => w j / ((m j : ℝ) * log (m j))) atTop (𝓝 d)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop,
      c * (m j : ℝ) ≤ V univ (fun i : Fin (m j) => (p i.val : ℝ)) (w j) := by
  let b : ℝ := (d/2 / (2+2*d)) * ((1/8) / (2+2*d))
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b/2, by positivity, ?_⟩
  filter_upwards [hm.eventually (tail_bounds hp), hm.eventually (eventually_ge_atTop 2),
    hw.eventually (Icc_mem_nhds (by linarith : d/2 < d) (by linarith : d < 2*d))]
      with j hj hmj hwj
  have hl := log_pos (show (1:ℝ) < m j by exact_mod_cast (show 1 < m j by omega))
  have hs : 0 < (m j : ℝ) * log (m j) := mul_pos (by exact_mod_cast (show 0 < m j by omega)) hl
  have ht := (le_div_iff₀ hs).1 hwj.1
  have ht' := (div_le_iff₀ hs).1 hwj.2
  have hwj' : 0 < w j := lt_of_lt_of_le (by positivity) ht
  let f (i : ℕ) := prob (fun a => (p a : ℝ)) (w j) i * (1 - prob (fun a => (p a : ℝ)) (w j) i)
  have hfin : V univ (fun i : Fin (m j) => (p i.val : ℝ)) (w j) =
      ∑ i ∈ range (m j), f i := by
    rw [sum_range]
    rfl
  rw [hfin, ← sum_range_add_sum_Ico f (show m j / 2 ≤ m j by omega)]
  have hn : 0 ≤ ∑ i ∈ range (m j / 2), f i := by
    apply sum_nonneg
    intro i _
    have h := prob_bounds (N := fun a => (p a : ℝ)) (i := i) (by positivity) hwj'
    exact mul_nonneg h.1 (sub_nonneg.mpr h.2)
  refine le_add_of_nonneg_of_le hn ?_
  calc
    _ ≤ ∑ _i ∈ Ico (m j / 2) (m j), b := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
      have h : (m j : ℝ) ≤ 2 * ((m j - m j / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show m j ≤ 2 * (m j - m j / 2) by omega)
      linarith only [mul_le_mul_of_nonneg_right h hb.le]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      exact coordinate hd hs ht ht' (hj i hi).1 (hj i hi).2

theorem tendsto (hp : PrimeScale p) (hm : Tendsto m atTop atTop) (hd : 0 < d)
    (hw : Tendsto (fun j => w j / ((m j : ℝ) * log (m j))) atTop (𝓝 d)) :
    Tendsto (fun j => V univ (fun i : Fin (m j) => (p i.val : ℝ)) (w j)) atTop atTop := by
  obtain ⟨c, hc, h⟩ := linear hp hm hd hw
  exact tendsto_atTop_mono' atTop h
    ((tendsto_natCast_atTop_atTop.comp hm).const_mul_atTop hc)

/-- Specialization to the first m odd primes, conditional on the PNT. -/
theorem odd_primes (hp : SignFiberPNT.PNT) (hm : Tendsto m atTop atTop) (hd : 0 < d)
    (hw : Tendsto (fun j => w j / ((m j : ℝ) * log (m j))) atTop (𝓝 d)) :
    Tendsto (fun j => V univ (fun i : Fin (m j) => (SignFiberPrime.q 1 i.val : ℝ)) (w j))
      atTop atTop :=
  tendsto (SignFiberPNT.nth_limit hp 1) hm hd hw

end
end GrossCrossings.Directional.SignFiberDyadicVariance
