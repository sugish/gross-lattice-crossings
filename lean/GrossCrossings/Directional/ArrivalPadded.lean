import GrossCrossings.Directional.ArrivalTransfer

/-!
# A uniform bound including windows much thinner than the sieve range

Parameterize P = U⁶⁰. Enlarge the window radius δ to at least U⁻⁹.
The extra term in the relative bound costs at most U⁻³.
-/
namespace GrossCrossings.Directional.Arrival
open Finset
noncomputable section

theorem Witness.mono {C δ ε : ℝ} {p : ℕ} (hw : Witness C δ p)
    (hc : 0 ≤ C) (hd : 0 ≤ δ) (he : δ ≤ ε) : Witness C ε p := by
  obtain ⟨M,t,hs,hdet,ht,ht',hdiag,hoff⟩ := hw
  refine ⟨M,t,hs,hdet,ht,ht',?_,?_⟩
  · intro i
    exact (hdiag i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd he _) hc)
  · intro i j hij
    exact (hoff i j hij).trans (mul_le_mul_of_nonneg_left he hc)

theorem padded_side {C U ε : ℝ} (hc : 1 ≤ C) (hu : 126^3 ≤ U)
    (he : (U^9)⁻¹ ≤ ε) :
    ∃ L : ℕ, 126^5 ≤ L ∧ (L:ℝ) ≤ U^60 ∧ U^60 ≤ (L:ℝ)^30 ∧
      (L:ℝ) ≤ 4*C*U^20*ε^2 := by
  have hu1 : 1 ≤ U := by linarith
  have hu0 : 0 < U := zero_lt_one.trans_le hu1
  have hc' := zero_le_one.trans hc
  let L := ⌈U^2⌉₊
  have hlow : U^2 ≤ (L:ℝ) := Nat.le_ceil _
  have hu2 : 1 ≤ U^2 := one_le_pow₀ hu1
  have hup : (L:ℝ) ≤ 2*U^2 := by linarith [Nat.ceil_lt_add_one (sq_nonneg U)]
  refine ⟨L,?_,?_,?_,?_⟩
  · have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 126^3) hu 2
    have h' : (126:ℝ)^5 ≤ (L:ℝ) := by linarith
    exact_mod_cast h'
  · apply hup.trans
    rw [show 60 = 58 + 2 by decide, pow_add]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (show (2:ℝ) ≤ U by linarith).trans (le_self_pow₀ hu1 (by decide : (58:ℕ) ≠ 0))
  · rw [show 60 = 2 * 30 by decide, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hlow _
  · apply hup.trans
    calc
      _ ≤ 4*C*U^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = 4*C*U^20*((U^9)⁻¹)^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) (by positivity)

theorem pad_cost {U δ : ℝ} (hu : 0 < U) (hd : 0 ≤ δ) :
    U^60 * max δ (U^9)⁻¹ ^ 7 ≤ U^60 * δ^7 + (U^3)⁻¹ := by
  rcases le_total δ (U^9)⁻¹ with h|h
  · rw [max_eq_right h]
    have he : U^60 * ((U^9)⁻¹)^7 = (U^3)⁻¹ := by field_simp
    rw [he]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)

/-- Uniform finite relative bound. The prime population enters only via
a lower bound on its cardinality. No short-side hypothesis remains. -/
theorem padded_fraction {C U δ P c : ℝ} {S A : Finset ℕ}
    (hc : 1 ≤ C) (hu : 126^3 ≤ U) (hP : U^60 = P)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hp : ∀ p ∈ S, p.Prime ∧ P < p ∧ (p:ℝ) ≤ 2*P)
    (hw : ∀ p ∈ S, Witness C δ p)
    (hc' : 0 < c) (hA : c * P ≤ (A.card : ℝ) * Real.log P) :
    (S.card : ℝ) / A.card ≤ 900 * (12*C)^6 / c * (P * δ^7 + (U^3)⁻¹) := by
  subst P
  have hu1 : 1 ≤ U := by linarith
  have hu0 : 0 < U := zero_lt_one.trans_le hu1
  let ε := max δ (U^9)⁻¹
  have he : δ ≤ ε := le_max_left ..
  have he' : ε ≤ 1 := max_le hd' (inv_le_one_of_one_le₀ (one_le_pow₀ hu1))
  obtain ⟨L,hL,hLP,hPL,hr⟩ := padded_side hc hu (le_max_right δ (U^9)⁻¹)
  have hw' (p : ℕ) (h : p ∈ S) := (hw p h).mono (zero_le_one.trans hc) hd he
  have hT : (U^20)^3 = U^60 := by rw [← pow_mul]
  have hs := count_near hL hLP hPL hc (by positivity : 0 ≤ U^20)
    (hd.trans he) he' hT hr S hp hw'
  apply (fraction hc' (by positivity) hA hs).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (pad_cost hu0 hd) (by positivity)

end
end GrossCrossings.Directional.Arrival
