import GrossCrossings.Directional.CubicBoxWitness
import GrossCrossings.OrderPresentation

/-! # Applying the first-arrival bound to actual Gross vectors

First pass from an arbitrary positive integral ternary form to three
independent integer columns. Then obtain the hypotheses on this form
directly from an order basis with its reduced trace matrix.
-/

namespace GrossCrossings.Directional.CubicBox

open Filter Arrival GrossModel OrderGram OrderPresentation Lemma52
open scoped Topology

noncomputable section

variable {B X : Ternary} {p : ℕ} {t h : ℝ}

theorem adjugate_dvd_congr (X : Ternary) {d : ℤ} (hd : ∀ i j, d ∣ B.adjugate i j) :
    ∀ i j, d ∣ (X.transpose * B * X).adjugate i j := by
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
  intro i j
  rw [Matrix.mul_apply]
  apply Finset.dvd_sum
  intro k _
  apply dvd_mul_of_dvd_right
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_left (hd k l) _

theorem triple_det (X : Ternary) (hd : B.det = (2*(p : ℤ))^2) :
    (X.transpose * B * X).det = (2*(p : ℤ)*(X.det.natAbs : ℤ))^2 := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hd,
    mul_pow (2 * (p : ℤ)), Int.natAbs_sq]
  ring

theorem triple_entry (B X : Ternary) (i j : Fin 3) :
    (X.transpose * B * X) i j = B.toBilin' (X.col i) (X.col j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.toBilin'_apply, Matrix.col_apply,
    Fin.sum_univ_three]
  ring

/-- A basis Gram matrix with the indicated determinant and cofactor
divisibility suffices. The independent columns need not form a basis. -/
theorem short_gram_of_columns (hd : B.det = (2*(p : ℤ))^2)
    (hv : ∀ i j, 2*(p : ℤ) ∣ B.adjugate i j)
    (hs : ∀ x y, B.toBilin' x y = B.toBilin' y x)
    (hb : ∀ x, x ≠ 0 → 0 < B.toBilin' x x)
    (hx : X.det ≠ 0) (ht : 0 < t) (htp : t^3 = 2*(p : ℝ))
    (hu : ∀ i, (B.toBilin' (X.col i) (X.col i) : ℝ) ≤ t^2 * Real.exp (2*h/3)) :
    ShortGram h p := by
  refine ⟨X.transpose * B * X, t, X.det.natAbs, ht, htp, Int.natAbs_pos.mpr hx,
    triple_det X hd, ?_, ?_, ?_, adjugate_dvd_congr X hv, ?_⟩
  · intro i j
    rw [triple_entry, triple_entry, hs]
  · intro i
    rw [triple_entry]
    exact hb _ ((Matrix.linearIndependent_cols_of_det_ne_zero hx).ne_zero i)
  · intro i j _
    simp only [triple_entry]
    exact Lines.gram_cauchy _ hs hb _ _
  · intro i
    rw [triple_entry]
    exact hu i

theorem short_gram_of_order_columns (O : IntegralOrderBasis p) (hp : 0 < p)
    (hx : X.det ≠ 0) (ht : 0 < t) (htp : t^3 = 2*(p : ℝ))
    (hu : ∀ i, Quaternion.normSq ((O.presentation hp).point (X.col i)).val ≤
      t^2 * Real.exp (2*h/3)) : ShortGram h p := by
  obtain ⟨M, _, _, hd, he⟩ := O.clifford_gram hp
  have hdet : (integralGram O.T).det = (2*(p : ℤ))^2 := by
    rw [← he, Matrix.det_adjugate, Fintype.card_fin, hd]
  have hdvd (i j) : 2*(p : ℤ) ∣ (integralGram O.T).adjugate i j := by
    rw [← he, Matrix.adjugate_adjugate M (by simp), hd, Fintype.card_fin,
      show 3 - 2 = (1 : ℕ) by decide, pow_one, Matrix.smul_apply]
    exact dvd_mul_right _ _
  apply short_gram_of_columns hdet hdvd (O.presentation hp).symmetric
    (O.presentation hp).positive hx ht htp
  intro i
  have hi := hu i
  rw [← (O.presentation hp).norm_cast] at hi
  exact hi

private theorem real_relation (O : Presentation p) (v : Fin 3 → ℤ)
    (hv : X.mulVec v = 0) :
    ∑ i, (v i : ℝ) • (O.point (X.col i)).val = 0 := by
  have he : ∑ i, v i • X.col i = 0 := by
    ext j
    simpa only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
      mul_comm, Pi.zero_apply, Matrix.mulVec, dotProduct] using congrFun hv j
  have hform : (O.form (∑ i, v i • X.col i) (∑ i, v i • X.col i) : ℝ) = 0 := by
    rw [he, map_zero]
    simp
  apply Quaternion.normSq_eq_zero.mp
  rw [Quaternion.normSq_def]
  simp only [Fin.sum_univ_three, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, O.pair] at hform
  simp only [Fin.sum_univ_three, star_add, Quaternion.star_smul, mul_add, add_mul,
    smul_mul_assoc, mul_smul_comm, Quaternion.re_add, Quaternion.re_smul, smul_eq_mul]
  linarith only [hform]

theorem det_ne_zero_of_gross_independent (O : Presentation p)
    (hli : LinearIndependent ℝ (fun i => (O.point (X.col i)).val)) : X.det ≠ 0 := by
  intro hd
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hh := Fintype.linearIndependent_iff.mp hli (fun i => (v i : ℝ)) (real_relation O v he)
  exact hv (funext fun i => Int.cast_injective (α := ℝ) ((hh i).trans Int.cast_zero.symm))

/-- The vectors here are actual elements of the Gross image of the
order. No integral coordinate matrix or basis condition is supplied. -/
def ShortGross (h : ℝ) (p : ℕ) : Prop :=
  ∃ (O : IntegralOrderBasis p) (z : Fin 3 → GrossPoints O.B),
    LinearIndependent ℝ (fun i => (z i).val) ∧
    ∀ i, Quaternion.normSq (z i).val ≤ (2*(p : ℝ))^(2/3 : ℝ) * Real.exp (2*h/3)

theorem short_gram_of_gross (hp : 0 < p) (hg : ShortGross h p) : ShortGram h p := by
  obtain ⟨O, z, hli, hu⟩ := hg
  let E := (O.presentation hp).point
  let X : Ternary := Matrix.of fun j i => E.symm (z i) j
  have hz (i : Fin 3) : (E (X.col i)).val = (z i).val :=
    congrArg Subtype.val (E.apply_symm_apply (z i))
  have hx : X.det ≠ 0 := by
    apply det_ne_zero_of_gross_independent (O.presentation hp)
    change LinearIndependent ℝ (fun i => (E (X.col i)).val)
    simp_rw [hz]
    exact hli
  let t := (2*(p : ℝ))^(1/3 : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have hc : t^3 = 2*(p : ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 2*(p : ℝ))]
    norm_num
  have hsq : t^2 = (2*(p : ℝ))^(2/3 : ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 2*(p : ℝ))]
    norm_num
  apply short_gram_of_order_columns O hp hx ht hc
  intro i
  change Quaternion.normSq (E (X.col i)).val ≤ _
  rw [hz, hsq]
  exact hu i

theorem dyadic_vanishing_of_gross {H : ℕ → ℝ} {S : ℕ → Finset ℕ}
    (hn : ∀ᶠ n in atTop, 0 ≤ H n)
    (hsmall : Tendsto (fun n : ℕ => (n:ℝ)^(2/7:ℝ) * H n) atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, S n ⊆ population n)
    (hg : ∀ᶠ n in atTop, ∀ p ∈ S n, ShortGross (H n) p) :
    Tendsto (fun n => ((S n).card : ℝ) / (population n).card) atTop (𝓝 0) := by
  apply dyadic_vanishing_of_short_gram hn hsmall hp
  filter_upwards [hp, hg] with n hpn hgn p hps
  exact short_gram_of_gross (mem_population.mp (hpn hps)).1.pos (hgn p hps)

open Classical in
def shortGrossPrimes (h : ℝ) (n : ℕ) : Finset ℕ :=
  (population n).filter (ShortGross h)

/-- For the full family of order bases, the dyadic proportion of
primes admitting such a triple tends to zero for h=o(n^(-2/7)). -/
theorem shortGrossPrimes_vanishing {H : ℕ → ℝ}
    (hn : ∀ᶠ n in atTop, 0 ≤ H n)
    (hsmall : Tendsto (fun n : ℕ => (n:ℝ)^(2/7:ℝ) * H n) atTop (𝓝 0)) :
    Tendsto (fun n => ((shortGrossPrimes (H n) n).card : ℝ) / (population n).card)
      atTop (𝓝 0) := by
  classical
  apply dyadic_vanishing_of_gross (S := fun n => shortGrossPrimes (H n) n) hn hsmall
  · exact Eventually.of_forall fun _ => Finset.filter_subset _ _
  · exact Eventually.of_forall fun _ _ h => (Finset.mem_filter.mp h).2

end
end GrossCrossings.Directional.CubicBox
