import GrossCrossings.Directional.SignFiberDyadicOverlap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Integrating external-row collisions with the cusp density

For the visible external grid, the expected unordered pair count bounds
both the chance of two passing rows and the tail approximation error.
The fixed-height CRT bound integrates against the density 6s/π on
0 < s ≤ uZ. Its coefficient 24/π includes the exact factor from
integrating s³. The statement as a weighted integral does not require
uZ ≤ 1, which is needed only to identify the density with Haar shape.
-/

namespace GrossCrossings.Directional.SignFiberDyadicOverlapIntegral

open Finset SignFiberGrid SignFiberIndependence SignFiberVerticalSieve
  SignFiberDyadicOverlap SignFiberPins MeasureTheory Real
open scoped Classical
noncomputable section

variable {u Z : ℝ}

/-- The exact cap on the integrated probability, before simplifying
the number of rows and the number of remaining primes. -/
def cap (u Z : ℝ) (R d : ℕ) : ℝ :=
  24 / π * (R.choose 2 : ℝ) * (d + (1 : ℝ)) * u^6 * Z^4

/-- A measurable nonnegative quantity dominated by the finite CRT bound
has this integral bound, with no integrability assumption on the left. -/
theorem integrate (hu : 0 ≤ u) (hZ : 0 ≤ Z) (R d : ℕ)
    (f : ℝ → ℝ) (hm : Measurable f)
    (hf : ∀ s ∈ Set.Ioc 0 (u*Z), 0 ≤ f s ∧
      f s ≤ (R.choose 2 : ℝ) * (16 * (u*s)^2 * (d + (1:ℝ)))) :
    (∫ s in (0:ℝ)..u*Z, 6*s/π * f s) ≤ cap u Z R d := by
  let A : ℝ := 96 / π * (R.choose 2 : ℝ) * (d + (1:ℝ)) * u^2
  have hz : 0 ≤ u*Z := mul_nonneg hu hZ
  have hc : Continuous (fun s : ℝ => A*s^3) := by fun_prop
  have hi : IntegrableOn (fun s : ℝ => A*s^3) (Set.Ioc 0 (u*Z)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hz).mp (hc.intervalIntegrable 0 (u*Z))
  have hl (s : ℝ) (hs : s ∈ Set.Ioc 0 (u*Z)) : 6*s/π * f s ≤ A*s^3 := by
    have := hs.1
    refine (mul_le_mul_of_nonneg_left (hf s hs).2 (by positivity : 0 ≤ 6*s/π)).trans_eq ?_
    unfold A
    ring
  have hfi : IntegrableOn (fun s : ℝ => 6*s/π * f s) (Set.Ioc 0 (u*Z)) := by
    have hmf : Measurable (fun s : ℝ => 6*s/π * f s) := by fun_prop
    apply Integrable.mono' hi hmf.aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro s hs
    have := hs.1
    have hp := (hf s hs).1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 6*s/π * f s)]
    exact hl s hs
  rw [intervalIntegral.integral_of_le hz]
  refine (setIntegral_mono_on hfi hi measurableSet_Ioc hl).trans_eq ?_
  rw [← intervalIntegral.integral_of_le hz, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  unfold A cap
  ring

/-- Substitution of R = M / 2^j and u² = x/(π M) for x ≤ 2.
The sharper constant before replacing the external count by m is retained. -/
theorem scale {R d j : ℕ} {M x : ℝ} (hM : 0 < M) (hx : x ≤ 2)
    (hR : (R : ℝ) = M / 2^j) (hu : u^2 = x / (π*M)) :
    cap u Z R d ≤ 96 / π^4 * (d + (1:ℝ)) * Z^4 / (M * 2^(2*j)) := by
  have h1 : (R.choose 2 : ℝ) ≤ (R : ℝ)^2 / 2 := by
    rw [Nat.cast_choose_two]
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  have h2 : u^6 ≤ (2 / (π*M))^3 := by
    rw [show u^6 = (u^2)^3 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) (hu.trans_le
      (div_le_div_of_nonneg_right hx (by positivity))) 3
  unfold cap
  calc
    _ ≤ 24 / π * ((R : ℝ)^2 / 2) * (d + (1:ℝ)) * (2 / (π*M))^3 * Z^4 := by
      gcongr
    _ = _ := by
      rw [hR, Nat.mul_comm 2 j, pow_mul]
      field_simp
      ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ι → ℕ)
  (hc : Pairwise (fun i j => (N i).Coprime (N j)))
  (ho : ∀ i, (N i).Coprime 2) (hprime : ∀ i, (N i).Prime)
  (o : ι) (t : ℝ → AddCircle (1 : ℝ)) (hmt : Measurable t)
  (ht : ∀ s ∈ Set.Ioc 0 (u*Z), (2 : ℕ) • t s = 0)

/-- The number of vertically passing rows, including equality. -/
def rows (u s : ℝ) (x : ∀ i, Point (N i)) : ℕ :=
  ((pins o).filter (passes N (t s) (u*s) x)).card

include hmt in
theorem rows_measurable (u : ℝ) (x : ∀ i, Point (N i)) :
    Measurable fun s => rows N o t u s x := by
  simp only [rows, card_filter]
  apply Finset.measurable_fun_sum
  intro σ _
  apply Measurable.ite _ measurable_const measurable_const
  unfold passes SignFiberCRT.vertical
  exact measurableSet_le (hmt.add measurable_const).norm (measurable_const.mul measurable_id)

/-- Uniform average of the number of unordered passing pairs. -/
def pairs (u s : ℝ) : ℝ :=
  (∑ x ∈ avoiding (freeSigns (vertical N)), ((rows N o t u s x).choose 2 : ℝ)) /
    (avoiding (freeSigns (vertical N))).card

include hmt in
theorem pairs_measurable (u : ℝ) : Measurable (pairs N o t u) := by
  unfold pairs
  apply Measurable.div _ measurable_const
  apply Finset.measurable_fun_sum
  intro x _
  exact (measurable_of_countable (fun k : ℕ => (k.choose 2 : ℝ))).comp
    (rows_measurable N o t hmt u x)

include hc ho hprime hmt ht in
/-- The integrated form of the expected pair count in equation (8). -/
theorem pair_integral (hu : 0 ≤ u) (hZ : 0 ≤ Z) :
    (∫ s in (0:ℝ)..u*Z, 6*s/π * pairs N o t u s) ≤
      cap u Z (pins o).card (Fintype.card ι) := by
  refine integrate hu hZ _ _ _ (pairs_measurable N o t hmt u) ?_
  intro s hs
  refine ⟨?_, overlap_bound N hc ho hprime o (t s) (ht s hs) (mul_nonneg hu hs.1.le)⟩
  unfold pairs
  positivity

/-- The actual conditional frequency of two or more vertically passing rows. -/
def multiple (u s : ℝ) : ℝ :=
  freq (avoiding (freeSigns (vertical N))) (fun x => 2 ≤ rows N o t u s x)

private theorem freq_measurable {α : Type*} (S : Finset α) (P : ℝ → α → Prop)
    [∀ s, DecidablePred (P s)] (hm : ∀ x, MeasurableSet {s | P s x}) :
    Measurable (fun s => freq S (P s)) := by
  unfold freq
  apply Measurable.div _ measurable_const
  apply (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
  simp only [card_filter]
  apply Finset.measurable_fun_sum
  exact fun x _ => Measurable.ite (hm x) measurable_const measurable_const

theorem multiple_le (u s : ℝ) : multiple N o t u s ≤ pairs N o t u s := by
  unfold multiple freq pairs
  rw [← sum_boole]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  split_ifs with h
  · exact_mod_cast (show 1 ≤ (rows N o t u s x).choose 2 from Nat.choose_le_choose 2 h)
  · positivity

include hc ho hprime hmt ht in
/-- The same bound for the probability of at least two passing rows. -/
theorem multiple_integral (hu : 0 ≤ u) (hZ : 0 ≤ Z) :
    (∫ s in (0:ℝ)..u*Z, 6*s/π * multiple N o t u s) ≤
      cap u Z (pins o).card (Fintype.card ι) := by
  have hm : Measurable (multiple N o t u) :=
    freq_measurable _ (fun s x => 2 ≤ rows N o t u s x)
      (fun x => measurableSet_le measurable_const (rows_measurable N o t hmt u x))
  refine integrate hu hZ _ _ _ hm ?_
  intro s hs
  refine ⟨?_, (multiple_le N o t u s).trans
    (overlap_bound N hc ho hprime o (t s) (ht s hs) (mul_nonneg hu hs.1.le))⟩
  unfold multiple freq
  positivity

variable (f : ℝ → (∀ i, Point (N i)) → (ι → Bool) → ℕ) (n : ℕ)

/-- Absolute difference between the total tail and the sum of row tails. -/
def tailError (s : ℝ) : ℝ :=
  |freq (avoiding (freeSigns (vertical N))) (fun x => n ≤ ∑ σ ∈ pins o, f s x σ) -
    ∑ σ ∈ pins o, freq (avoiding (freeSigns (vertical N))) (fun x => n ≤ f s x σ)|

theorem tailError_measurable (hm : ∀ x σ, Measurable fun s => f s x σ) :
    Measurable (tailError N o f n) := by
  unfold tailError
  simp only [← Real.norm_eq_abs]
  apply Measurable.norm
  apply Measurable.sub
  · apply freq_measurable _ (fun s x => n ≤ ∑ σ ∈ pins o, f s x σ)
    intro x
    exact measurableSet_le measurable_const (Finset.measurable_fun_sum _ fun σ _ => hm x σ)
  · apply Finset.measurable_fun_sum
    intro σ _
    apply freq_measurable _ (fun s x => n ≤ f s x σ)
    exact fun x => measurableSet_le measurable_const (hm x σ)

include hc ho hprime ht in
/-- The integrated absolute error for an inclusive tail threshold. No
regularity of the shift is needed when the row counts are measurable. -/
theorem tail_integral (hu : 0 ≤ u) (hZ : 0 ≤ Z) (hn : 0 < n)
    (hm : ∀ x σ, Measurable fun s => f s x σ)
    (hf : ∀ s ∈ Set.Ioc 0 (u*Z), ∀ x ∈ avoiding (freeSigns (vertical N)),
      ∀ σ ∈ pins o, f s x σ ≠ 0 → passes N (t s) (u*s) x σ) :
    (∫ s in (0:ℝ)..u*Z, 6*s/π * tailError N o f n s) ≤
      cap u Z (pins o).card (Fintype.card ι) := by
  refine integrate hu hZ _ _ _ (tailError_measurable N o f n hm) ?_
  intro s hs
  exact ⟨abs_nonneg _, tail_bound N hc ho hprime o (t s) (ht s hs)
    (mul_nonneg hu hs.1.le) (f s) (hf s hs) hn⟩

/-- The normalized cap using the actual pinned row count. The external
index type is nonempty because it has a pin. Here j counts free signs. -/
theorem cap_normalized {m j : ℕ} {x : ℝ} (hj : Fintype.card ι + j = m)
    (hx : x ≤ 2) (hu : u^2 = x / (π * 2^(m-1))) :
    cap u Z (pins o).card (Fintype.card ι) ≤
      192 / π^4 * m * Z^4 / ((2 : ℝ)^(m-1) * 2^(2*j)) := by
  have hr : ((pins o).card : ℝ) = 2^(m-1) / 2^j := by
    rw [card_pins, card_univ, Nat.cast_pow, Nat.cast_ofNat,
      eq_div_iff (by positivity : (2:ℝ)^j ≠ 0), ← pow_add]
    have hp := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨o⟩)
    rw [show Fintype.card ι - 1 + j = m - 1 by omega]
  have hp := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨o⟩)
  have hd : (Fintype.card ι : ℝ) + 1 ≤ 2 * (m:ℝ) := by
    exact_mod_cast (show Fintype.card ι + 1 ≤ 2 * m by omega)
  refine (scale (Z := Z) (by positivity) hx hr hu).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 96 / π^4)) (by positivity : 0 ≤ Z^4)).trans_eq ?_
  ring

end

end GrossCrossings.Directional.SignFiberDyadicOverlapIntegral
