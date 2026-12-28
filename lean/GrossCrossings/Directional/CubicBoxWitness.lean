import GrossCrossings.Directional.CubicBoxReverse
import GrossCrossings.Directional.ArrivalPrimes

/-! # From three short vectors to a determinant-sieve witness

The application supplies the ordinary integral Gram matrix of three
independent vectors, a positive index k, divisibility of all cofactors
by 2p and an upper bound for the three lengths. The proof forces k = 1.
It recovers the integral matrix adj(G)/(2p), bounds all six independent
coordinates and applies the dyadic sieve.
-/

namespace GrossCrossings.Directional.CubicBox

open Filter Arrival
open scoped Topology

noncomputable section

/-- The squared length bound is the one for lengths at most
exp(h/3) after division by t. The index k is not assumed to equal one. -/
def ShortGram (h : ℝ) (p : ℕ) : Prop :=
  ∃ (G : Ternary) (t : ℝ) (k : ℕ), 0 < t ∧ t^3 = 2*(p : ℝ) ∧ 0 < k ∧
    G.det = (2*(p : ℤ)*(k : ℤ))^2 ∧ (∀ i j, G i j = G j i) ∧
    (∀ i, 0 < G i i) ∧ (∀ i j, i ≠ j → (G i j)^2 ≤ G i i * G j j) ∧
    (∀ i j, 2*(p : ℤ) ∣ G.adjugate i j) ∧
    ∀ i, (G i i : ℝ) ≤ t^2 * Real.exp (2*h/3)

def normalized (t : ℝ) (G : Ternary) : Mat :=
  (t^2)⁻¹ • (Int.castRingHom ℝ).mapMatrix G

def quotient (d : ℤ) (G : Ternary) : Ternary :=
  Matrix.of fun i j => G.adjugate i j / d

variable {G : Ternary} {d : ℤ} {h t : ℝ} {k p : ℕ}

theorem normalized_apply (t : ℝ) (G : Ternary) (i j : Fin 3) :
    normalized t G i j = (t^2)⁻¹ * (G i j : ℝ) := rfl

theorem normalized_det (ht : 0 < t) (htp : t^3 = 2*(p : ℝ))
    (hd : G.det = (2*(p : ℤ)*(k : ℤ))^2) :
    (normalized t G).det = (k : ℝ)^2 := by
  rw [normalized, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det, hd]
  simp only [map_pow, map_mul, map_ofNat, map_natCast, ← htp]
  field_simp

private theorem diagonal_product {A : Mat} (hs : ∀ i j, A i j = A j i)
    (hp : ∀ i, 0 < A i i) (hm : ∀ i j, i ≠ j → (A i j)^2 ≤ A i i * A j j) :
    A.det ≤ A 0 0 * A 1 1 * A 2 2 := by
  apply (mul_le_mul_iff_right₀ (hp 0)).mp
  rw [Matrix.det_fin_three, hs 1 0, hs 2 0, hs 2 1]
  linarith only [sq_nonneg (A 0 0 * A 1 2 - A 0 1 * A 0 2),
    mul_nonneg (sub_nonneg.mpr (hm 0 1 (by decide))) (sq_nonneg (A 0 2)),
    mul_nonneg (mul_pos (hp 0) (hp 2)).le (sq_nonneg (A 0 1))]

theorem short_index_one {A : Mat} (hk : 0 < k) (hd : A.det = (k : ℝ)^2)
    (hs : ∀ i j, A i j = A j i) (hp : ∀ i, 0 < A i i)
    (hm : ∀ i j, i ≠ j → (A i j)^2 ≤ A i i * A j j)
    (hu : ∀ i, A i i ≤ 1+h) (hh : 4*h ≤ 1) : k = 1 := by
  have hb (i : Fin 3) : A i i ≤ 5/4 := by linarith only [hu i, hh]
  have he := mul_le_mul (mul_le_mul (hb 0) (hb 1) (hp 1).le (by norm_num)) (hb 2)
    (hp 2).le (by norm_num)
  by_contra hne
  have hk2 : 2 ≤ k := by omega
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  linarith only [diagonal_product hs hp hm, hd, he, pow_le_pow_left₀ (by norm_num) hk' 2]

theorem quotient_symmetric (d : ℤ) (hs : ∀ i j, G i j = G j i) :
    ∀ i j, quotient d G i j = quotient d G j i := by
  have he : G.transpose = G := Matrix.ext fun i j => hs j i
  have he' : G.adjugate.transpose = G.adjugate := by rw [Matrix.adjugate_transpose, he]
  intro i j
  exact congrArg (fun n : ℤ => n / d) (congrArg (fun A : Ternary => A j i) he')

theorem quotient_det (hd : d ≠ 0) (hG : G.det = d^2)
    (hv : ∀ i j, d ∣ G.adjugate i j) : (quotient d G).det = d := by
  have he : d • quotient d G = G.adjugate :=
    Matrix.ext fun i j => Int.mul_ediv_cancel' (hv i j)
  have he' := congrArg Matrix.det he
  rw [Matrix.det_smul, Matrix.det_adjugate, Fintype.card_fin, hG] at he'
  apply mul_left_cancel₀ (pow_ne_zero 3 hd)
  rw [he', show 3 - 1 = (2 : ℕ) by decide]
  ring

theorem quotient_entries (ht : 0 < t) (htd : t^3 = (d : ℝ))
    (hn : (normalized t G).det = 1) (hv : ∀ i j, d ∣ G.adjugate i j) (i j : Fin 3) :
    ((normalized t G)⁻¹) i j = (quotient d G i j : ℝ) / t := by
  rw [Matrix.inv_def, hn, Ring.inverse_one, one_smul, normalized, Matrix.adjugate_smul,
    ← RingHom.map_adjugate, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin]
  have hq : d * quotient d G i j = G.adjugate i j := Int.mul_ediv_cancel' (hv i j)
  have hq' : (d : ℝ) * (quotient d G i j : ℝ) = (G.adjugate i j : ℝ) := by
    exact_mod_cast hq
  change ((t^2)⁻¹)^2 * (G.adjugate i j : ℝ) = _
  rw [← hq', ← htd]
  field_simp

private theorem short_exp (h0 : 0 ≤ h) (h1 : 4*h ≤ 1) :
    Real.exp (2*h/3) ≤ 1+h := by
  refine (Real.exp_bound_div_one_sub_of_interval (by linarith) (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1 - 2*h/3)]
  linarith only [h0, mul_le_mul_of_nonneg_left h1 h0]

theorem witness_of_short_gram (h0 : 0 ≤ h) (h1 : 4*h ≤ 1) (hw : ShortGram h p) :
    Witness 36 (Real.sqrt h) p := by
  obtain ⟨G,t,k,ht,htp,hk,hd,hs,hp,hm,hv,hu⟩ := hw
  have hnorm := normalized_det ht htp hd
  have hs' (i j : Fin 3) : normalized t G i j = normalized t G j i := by
    rw [normalized_apply, normalized_apply, hs i j]
  have hp' (i : Fin 3) : 0 < normalized t G i i := by
    rw [normalized_apply]
    exact mul_pos (by positivity) (by exact_mod_cast hp i)
  have hm' (i j : Fin 3) (hij : i ≠ j) :
      (normalized t G i j)^2 ≤ normalized t G i i * normalized t G j j := by
    simp only [normalized_apply, mul_pow]
    rw [mul_mul_mul_comm ((t^2)⁻¹) (G i i : ℝ), ← sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm i j hij) (sq_nonneg _)
  have hu' (i : Fin 3) : normalized t G i i ≤ 1+h := by
    rw [normalized_apply, inv_mul_le_iff₀ (pow_pos ht 2)]
    exact (hu i).trans (mul_le_mul_of_nonneg_left (short_exp h0 h1) (sq_nonneg _))
  have hk1 := short_index_one hk hnorm hs' hp' hm' hu' h1
  rw [hk1, Nat.cast_one, one_pow] at hnorm
  rw [hk1, Nat.cast_one, mul_one] at hd
  have ht' : t^3 = ((2*(p : ℤ) : ℤ) : ℝ) := by simpa using htp
  have hd0 : 2*(p : ℤ) ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at ht'
    exact (pow_pos ht 3).ne' ht'
  refine ⟨quotient (2*p) G, t, quotient_symmetric _ hs, quotient_det hd0 hd hv,
    ht, htp, ?_⟩
  obtain ⟨hdiag, hoff⟩ := inverse_box_of_diag_upper h0 h1 hs' hnorm hp' hm' hu'
  constructor
  · intro i
    rw [← quotient_entries ht ht' hnorm hv, Real.sq_sqrt h0]
    exact hdiag i
  · intro i j hij
    rw [← quotient_entries ht ht' hnorm hv]
    refine (hoff i j hij).trans ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 36)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      (Real.sqrt_nonneg _)

/-- The only inputs about the counted primes are dyadic membership and
the existence of a short integral Gram triple as in ShortGram. The
denominator population A has its own prime-counting lower estimate. -/
theorem vanishing_of_short_gram {ι : Type*} {l : Filter ι}
    {P H : ι → ℝ} {S A : ι → Finset ℕ} {c : ℝ}
    (hc : 0 < c) (hP : Tendsto P l atTop)
    (hn : ∀ᶠ i in l, 0 ≤ H i)
    (hsmall : Tendsto (fun i => P i ^ (2/7:ℝ) * H i) l (𝓝 0))
    (hp : ∀ᶠ i in l, ∀ p ∈ S i, p.Prime ∧ P i < p ∧ (p:ℝ) ≤ 2*P i)
    (hg : ∀ᶠ i in l, ∀ p ∈ S i, ShortGram (H i) p)
    (ha : ∀ᶠ i in l, c * P i ≤ ((A i).card : ℝ) * Real.log (P i)) :
    Tendsto (fun i => ((S i).card : ℝ) / (A i).card) l (𝓝 0) := by
  apply Arrival.vanishing_proportion (by norm_num : (1:ℝ) ≤ 36) hc hP hn hsmall hp _ ha
  filter_upwards [hP.eventually_ge_atTop 1, hn, hg,
    hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with i hi hi0 hgi hsi
  have he := le_mul_of_one_le_left hi0 (Real.one_le_rpow hi (by norm_num : (0:ℝ) ≤ 2/7))
  exact fun p hpi => witness_of_short_gram hi0 (by linarith only [he, hsi]) (hgi p hpi)

/-- Polarization of the areas for (vᵢ,vⱼ), (vᵢ,vₖ) and
(vᵢ,vⱼ+vₖ) suffices for the mixed cofactors. -/
theorem cofactor_divisibility (hs : ∀ i j, G i j = G j i)
    (hd : ∀ i j, i ≠ j → 4*(p : ℤ) ∣ G i i * G j j - (G i j)^2)
    (ha : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 4*(p : ℤ) ∣
      G i i * (G j j + G k k + 2 * G j k) - (G i j + G i k)^2) :
    ∀ i j, 2*(p : ℤ) ∣ G.adjugate i j := by
  have diag (i j : Fin 3) (hij : i ≠ j) :
      2*(p : ℤ) ∣ G i i * G j j - G i j * G j i := by
    obtain ⟨a, he⟩ := hd i j hij
    refine ⟨2*a, ?_⟩
    rw [hs j i]
    linarith only [he]
  have off (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      2*(p : ℤ) ∣ G i j * G i k - G i i * G j k := by
    obtain ⟨a, he⟩ := hd i j hij
    obtain ⟨b, hf⟩ := hd i k hik
    obtain ⟨c, hg⟩ := ha i j k hij hik hjk
    exact ⟨a + b - c, by linarith only [he, hf, hg]⟩
  have sym : G.adjugate.transpose = G.adjugate := by
    rw [Matrix.adjugate_transpose, show G.transpose = G from Matrix.ext fun i j => hs j i]
  have swap (i j : Fin 3) : G.adjugate i j = G.adjugate j i :=
    congrArg (fun A : Ternary => A j i) sym
  have h01 : 2*(p : ℤ) ∣ G.adjugate 0 1 := by
    rw [Matrix.adjugate_fin_three]
    change 2*(p : ℤ) ∣ -(G 0 1 * G 2 2) + G 0 2 * G 2 1
    rw [neg_add_eq_sub, hs 0 2, mul_comm (G 0 1)]
    exact off 2 0 1 (by decide) (by decide) (by decide)
  have h02 : 2*(p : ℤ) ∣ G.adjugate 0 2 := by
    rw [Matrix.adjugate_fin_three]
    change 2*(p : ℤ) ∣ G 0 1 * G 1 2 - G 0 2 * G 1 1
    rw [hs 0 1, mul_comm (G 0 2)]
    exact off 1 0 2 (by decide) (by decide) (by decide)
  have h12 : 2*(p : ℤ) ∣ G.adjugate 1 2 := by
    rw [Matrix.adjugate_fin_three]
    change 2*(p : ℤ) ∣ -(G 0 0 * G 1 2) + G 0 2 * G 1 0
    rw [neg_add_eq_sub, hs 1 0, mul_comm (G 0 2)]
    exact off 0 1 2 (by decide) (by decide) (by decide)
  intro i j
  fin_cases i <;> fin_cases j
  · rw [Matrix.adjugate_fin_three]
    exact diag 1 2 (by decide)
  · exact h01
  · exact h02
  · rw [swap]; exact h01
  · rw [Matrix.adjugate_fin_three]
    exact diag 0 2 (by decide)
  · exact h12
  · rw [swap]; exact h02
  · rw [swap]; exact h12
  · rw [Matrix.adjugate_fin_three]
    exact diag 0 1 (by decide)

/-- At integer scales the denominator is the actual population of
primes in (n,2n]. No prime-counting estimate is assumed here. -/
theorem dyadic_vanishing_of_short_gram {H : ℕ → ℝ} {S : ℕ → Finset ℕ}
    (hn : ∀ᶠ n in atTop, 0 ≤ H n)
    (hsmall : Tendsto (fun n : ℕ => (n:ℝ)^(2/7:ℝ) * H n) atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, S n ⊆ population n)
    (hg : ∀ᶠ n in atTop, ∀ p ∈ S n, ShortGram (H n) p) :
    Tendsto (fun n => ((S n).card : ℝ) / (population n).card) atTop (𝓝 0) := by
  apply Arrival.dyadic_vanishing (by norm_num : (1:ℝ) ≤ 36) hn hsmall hp
  filter_upwards [eventually_ge_atTop (1:ℕ), hn, hg,
    hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with n hi hi0 hgi hsi
  have he := le_mul_of_one_le_left hi0 (Real.one_le_rpow
    (by exact_mod_cast hi : (1:ℝ) ≤ n) (by norm_num : (0:ℝ) ≤ 2/7))
  exact fun p hpi => witness_of_short_gram hi0 (by linarith only [he, hsi]) (hgi p hpi)

open Classical in
def shortGramPrimes (h : ℝ) (n : ℕ) : Finset ℕ :=
  (population n).filter (ShortGram h)

theorem shortGramPrimes_vanishing {H : ℕ → ℝ}
    (hn : ∀ᶠ n in atTop, 0 ≤ H n)
    (hsmall : Tendsto (fun n : ℕ => (n:ℝ)^(2/7:ℝ) * H n) atTop (𝓝 0)) :
    Tendsto (fun n => ((shortGramPrimes (H n) n).card : ℝ) / (population n).card)
      atTop (𝓝 0) := by
  classical
  apply dyadic_vanishing_of_short_gram (S := fun n => shortGramPrimes (H n) n) hn hsmall
  · exact Eventually.of_forall fun _ => Finset.filter_subset _ _
  · exact Eventually.of_forall fun _ _ h => (Finset.mem_filter.mp h).2

end
end GrossCrossings.Directional.CubicBox
