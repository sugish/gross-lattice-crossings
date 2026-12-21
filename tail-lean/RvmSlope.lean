import Mathlib

/-!
# Extracting a signed linear term from dyadic zero counts

The counting estimate below uses the normalization of
Zeta23.ThmE.mainChi and the analogous zeta result. These estimates enter as
hypotheses. The cancellation of the common term, signed asymptotics, and
the eight fixed conductor and sign calculations are proved here.
-/

noncomputable section
namespace RvmSlope
open Filter Topology Asymptotics

variable {ι : Type*} [Fintype ι]
variable {ε ℓ : ι → ℝ} {count : ι → ℝ → ℝ} {common : ℝ → ℝ}

/-- Cancel the common part of a finite linear combination before taking limits. -/
theorem signed_limit (hzero : ∑ i, ε i = 0)
    (h : ∀ i, Tendsto (fun T => (count i T - common T) / T) atTop
      (𝓝 (ℓ i / (2 * Real.pi)))) :
    Tendsto (fun T => (∑ i, ε i * count i T) / T) atTop
      (𝓝 ((∑ i, ε i * ℓ i) / (2 * Real.pi))) := by
  have H := tendsto_finsetSum Finset.univ fun i _ => (h i).const_mul (ε i)
  simpa only [← mul_div_assoc, mul_sub, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hzero, zero_mul, sub_zero] using H

/-- A negative signed logarithmic conductor gives a lower bound on every large block. -/
theorem linear_of_limit (hzero : ∑ i, ε i = 0) (hneg : ∑ i, ε i * ℓ i < 0)
    (h : ∀ i, Tendsto (fun T => (count i T - common T) / T) atTop
      (𝓝 (ℓ i / (2 * Real.pi)))) :
    ∃ c > 0, ∀ᶠ T : ℝ in atTop, c*T ≤ |∑ i, ε i * count i T| := by
  have H := signed_limit hzero h
  set r := (∑ i, ε i * ℓ i) / (2 * Real.pi)
  have hr : r < 0 := div_neg_of_neg_of_pos hneg (by positivity)
  refine ⟨-(r/2), by linarith, ?_⟩
  filter_upwards [H.eventually (gt_mem_nhds (show r < r / 2 by linarith)),
      eventually_gt_atTop (0 : ℝ)] with T hT hp
  have hbound : ∑ i, ε i * count i T < r / 2 * T := (div_lt_iff₀ hp).mp hT
  exact le_trans (by rw [neg_mul]; exact neg_le_neg hbound.le)
    (neg_le_abs (∑ i, ε i * count i T))

/-- Main-term factor for the half-open window (T, 2T]. -/
def ell1q (q : ℕ) (T : ℝ) : ℝ :=
  Real.log (q * T / (2 * Real.pi)) + 2 * Real.log 2 - 1

def mainPart (T : ℝ) : ℝ := T / (2 * Real.pi) * ell1q 1 T

/-- The full two-term estimate is used: an O(T) remainder would not suffice. -/
def DyadicCount (q : ℕ) (N : ℝ → ℝ) : Prop :=
  ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |N T - T / (2 * Real.pi) * ell1q q T| ≤ C * Real.log T

theorem limit_of_bigO {Q : ℕ} {N : ℝ → ℝ} (hq : 0 < Q)
    (h : (fun T => N T - T / (2 * Real.pi) * ell1q Q T) =O[atTop] Real.log) :
    Tendsto (fun T => (N T - mainPart T) / T) atTop
      (𝓝 (Real.log Q / (2 * Real.pi))) := by
  have H := (h.trans_isLittleO Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero
  have K := H.add (tendsto_const_nhds (x := Real.log Q / (2 * Real.pi)))
  rw [zero_add] at K
  refine K.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have he : ell1q Q T = Real.log Q + ell1q 1 T := by
    unfold ell1q
    rw [mul_div_assoc, Real.log_mul (by positivity) (by positivity), Nat.cast_one, one_mul]
    ring
  simp only [id_eq, mainPart, he]
  field_simp
  ring

theorem limit_of_rvm {Q : ℕ} {N : ℝ → ℝ} (hq : 0 < Q) (h : DyadicCount Q N) :
    Tendsto (fun T => (N T - mainPart T) / T) atTop
      (𝓝 (Real.log Q / (2 * Real.pi))) := by
  apply limit_of_bigO hq
  obtain ⟨C,T₀,H⟩ := h
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (1 : ℝ)] with T hu ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht)] using H T hu

theorem linear_of_rvm {q : ι → ℕ}
    (hzero : ∑ i, ε i = 0) (hneg : ∑ i, ε i * Real.log (q i) < 0)
    (hq : ∀ i, 0 < q i) (h : ∀ i, DyadicCount (q i) (count i)) :
    ∃ c > 0, ∀ᶠ T : ℝ in atTop, c*T ≤ |∑ i, ε i * count i T| :=
  linear_of_limit (ℓ := fun i => Real.log (q i)) (common := mainPart) hzero hneg
    (fun i => limit_of_rvm (hq i) (h i))

/-- The ordering is 1, -3, -4, 12, 8, -8, -24, 24 by discriminant. -/
def conductors : Fin 8 → ℕ := ![1,3,4,12,8,8,24,24]
def sign13 : Fin 8 → ℝ := ![1,1,1,1,-1,-1,-1,-1]

theorem sum_sign13 : ∑ i, sign13 i = 0 := by
  norm_num [Fin.sum_univ_succ, sign13]

theorem log_conductor13 : ∑ i, sign13 i * Real.log (conductors i) = -8 * Real.log 2 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
  have h12 : Real.log 12 = Real.log 3 + Real.log 4 := by
    rw [show (12:ℝ) = 3*4 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h24 : Real.log 24 = Real.log 3 + Real.log 8 := by
    rw [show (24:ℝ) = 3*8 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  norm_num [Fin.sum_univ_succ, sign13, conductors, h12, h24, h4, h8]
  ring

theorem signed13_limit {N : Fin 8 → ℝ → ℝ} (h : ∀ i, DyadicCount (conductors i) (N i)) :
    Tendsto (fun T => (∑ i, sign13 i * N i T) / T) atTop
      (𝓝 (-8 * Real.log 2 / (2 * Real.pi))) := by
  rw [← log_conductor13]
  exact signed_limit (count := N) (ℓ := fun i => Real.log (conductors i))
    (common := mainPart) sum_sign13 (fun i => limit_of_rvm (by fin_cases i <;> decide) (h i))

theorem linear13 {N : Fin 8 → ℝ → ℝ} (h : ∀ i, DyadicCount (conductors i) (N i)) :
    ∃ c > 0, ∀ᶠ T : ℝ in atTop, c*T ≤ |∑ i, sign13 i * N i T| := by
  apply linear_of_rvm (q := conductors) sum_sign13 _ _ h
  · rw [log_conductor13]
    exact mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos (by norm_num))
  · intro i; fin_cases i <;> decide

end RvmSlope
end

#print axioms RvmSlope.signed_limit
#print axioms RvmSlope.linear_of_limit
#print axioms RvmSlope.limit_of_bigO
#print axioms RvmSlope.limit_of_rvm
#print axioms RvmSlope.linear_of_rvm
#print axioms RvmSlope.log_conductor13
#print axioms RvmSlope.signed13_limit
#print axioms RvmSlope.linear13
