import GrossCrossings.Directional.FrobeniusZero

/-!
# A normalized zero-row bound at one multiplier

The first displayed identity keeps the exact factor 10^(n-1).
The dyadic-box theorem uses 10^n so different branches can be added
with the same base. The arithmetic support is retained separately.
-/

open Finset GrossCrossings.Directional.FrobeniusWitness
open GrossCrossings.Directional.FrobeniusZero (Witness)

namespace GrossCrossings.Directional.FrobeniusZeroNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {q t k : ℕ} {δ J Y : ℝ} {U : ι → ℝ} {j : ι → ℕ} {ℓ : ι}

/-- Normalize the contribution of one multiplier before summing over any boxes. -/
theorem box_identity (hq : 0 < q) (hk : 0 < k) (hkq : k ∣ q)
    (hδ : 0 < δ) (hU : ∀ i, U i = (q : ℝ) / 2^(j i))
    (hJ : J = δ * (q : ℝ)^2)
    (hpow : J^Fintype.card ι = Y^Fintype.card ι * 2^(∑ i, j i))
    (hn : 1 ≤ Fintype.card ι) (ℓ : ι) :
    U ℓ / (↑(q/k) : ℝ) * (∏ i ∈ univ.erase ℓ, 10 * δ * q * U i) =
      10^(Fintype.card ι - 1) * Y^Fintype.card ι * k / J := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hJR : 0 < J := by rw [hJ]; positivity
  have hv : (↑(q/k) : ℝ) = (q : ℝ) / k :=
    (eq_div_iff hkR.ne').mpr (by exact_mod_cast Nat.div_mul_cancel hkq)
  have hprod : ∏ i, U i = (q : ℝ)^Fintype.card ι / 2^(∑ i, j i) := by
    simp_rw [hU]
    rw [prod_div_distrib, prod_const, card_univ, prod_pow_eq_pow_sum]
  have hjp : J^(Fintype.card ι - 1) / 2^(∑ i, j i) =
      Y^Fintype.card ι / J := by
    rw [div_eq_div_iff (by positivity) hJR.ne', ← pow_succ, Nat.sub_add_cancel hn]
    exact hpow
  have hqp : (q : ℝ)^Fintype.card ι = (q : ℝ)^(Fintype.card ι - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  calc
    _ = (10 * δ * q)^(Fintype.card ι - 1) * (∏ i, U i) * k / q := by
      rw [hv, prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ _), card_univ,
        ← mul_prod_erase univ U (mem_univ ℓ)]
      field_simp
    _ = 10^(Fintype.card ι - 1) *
        (J^(Fintype.card ι - 1) / 2^(∑ i, j i)) * k := by
      rw [hprod, hqp, hJ]
      simp only [mul_pow, ← pow_mul]
      field_simp
      ring
    _ = _ := by rw [hjp]; ring

/-- At fixed t, estimate the whole box and retain both restrictions on
its indices in the nonempty case. -/
theorem dyadic_box
    (ht : 1 ≤ t) (htq : t < q) (hδ : 0 < δ)
    (hU : ∀ i, U i = (q : ℝ) / 2^(j i))
    (hUq : ∀ i, U i ≤ q) (hmin : ∀ i, j i ≤ j ℓ)
    (hY : 0 < Y) (hJ : J = δ * (q : ℝ)^2)
    (hpow : J^Fintype.card ι = Y^Fintype.card ι * 2^(∑ i, j i))
    (hn : 2 ≤ Fintype.card ι) (s : Finset (ι → ℕ))
    (hs : ∀ a ∈ s, Primitive a q ∧ (∀ i, 0 < a i ∧ (a i : ℝ) ≤ U i) ∧
      Witness q t δ ℓ a) :
    (#s : ℝ) ≤ 10^Fintype.card ι * Y^Fintype.card ι * (q.gcd t : ℝ) / J ∧
    (s.Nonempty → (∀ i, 2^(j i) ≤ q.gcd t) ∧
      ∃ i, (q.gcd t : ℝ) * 2^(j i) ≤ J) := by
  have hq : 0 < q := by omega
  have hJR : 0 < J := by rw [hJ]; positivity
  obtain ⟨hc, hsupp⟩ := FrobeniusZero.dyadic_box ht htq hδ.le hU hUq hmin s hs
  rw [Nat.gcd_comm q t]
  refine ⟨hc.trans ?_, by rw [hJ]; exact hsupp⟩
  rw [box_identity hq (Nat.gcd_pos_of_pos_right t hq) (Nat.gcd_dvd_right ..)
    hδ hU hJ hpow (by omega) ℓ]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (Nat.sub_le _ _))
        (by positivity)) (by positivity)) hJR.le

end GrossCrossings.Directional.FrobeniusZeroNorm
