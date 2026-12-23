import GrossCrossings.Directional.SignFiberPatternRate
import GrossCrossings.Directional.SignFiberEndRows
import GrossCrossings.Directional.SignFiberEndIntegral
import GrossCrossings.Directional.SignFiberAssemblyRate
import GrossCrossings.Directional.SignFiberMiddleRate

/-!
# Averaging over the visible sign representatives

All row estimates are uniform. In particular this step costs no factor
depending on the number of exterior orientations.
-/

namespace GrossCrossings.Directional.SignFiberAverageRows

open Finset Real Filter SignFiberAssembly SignFiberVerticalPattern
  SignFiberHaarPair SignFiberGrid SignFiberIntegrate SignFiberClipped

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def avg {α : Type*} (U : Finset α) (f : α → ℝ) : ℝ := (∑ i ∈ U, f i) / U.card

theorem avg_error {α : Type*} {U : Finset α} (hu : U.Nonempty)
    {f : α → ℝ} {y c : ℝ} (h : ∀ i ∈ U, |f i - y| ≤ c) :
    |avg U f - y| ≤ c := by
  have hc : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr hu
  have hs := (abs_sum_le_sum_abs (fun i => f i - y) U).trans (sum_le_sum h)
  rw [sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hs
  rw [avg, div_sub' hc.ne', abs_div, abs_of_pos hc, div_le_iff₀ hc, mul_comm c]
  simpa only [mul_comm y] using hs

/-- One row integrated over shortest lengths. The shift and circle
center can depend on the fixed internal vertical coordinates. -/
def row (N : ι → ℕ) (J : Finset ι) (σ : ↥Jᶜ → Bool)
    (t : ℝ → (↥J → ℕ) → Circle)
    (c : ℝ → (↥J → ℕ) → (∀ i : ↥Jᶜ, Point (N i.val)) → Circle)
    (u M W a : ℝ) (r : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..u*a, 6*s/π * (M*W^J.card) *
    eventMean N J σ (t s) (c s) (u*s) (s/u) r

/-- The input is an identity of row integrals, with no asymptotic estimate.
For an empty exterior there need not be an exterior pin. -/
structure Realizes (N : ι → ℕ) (u a : ℝ) (r : ℕ) (single : Finset ι → ℝ) : Prop where
  visible : ∀ J : Finset ι, J ≠ univ →
    ∃ (U : Finset (↥Jᶜ → Bool))
      (t : (↥Jᶜ → Bool) → ℝ → (↥J → ℕ) → Circle)
      (c : (↥Jᶜ → Bool) → ℝ → (↥J → ℕ) → (∀ i : ↥Jᶜ, Point (N i.val)) → Circle),
    U.Nonempty ∧ (∀ σ ∈ U, ∀ k, Measurable fun s => t σ s k) ∧
    (∀ σ ∈ U, ∀ k x, Measurable fun s => c σ s k x) ∧
    single J = avg U (fun σ => row N J σ (t σ) (c σ) u (M (univ : Finset ι)) (w r) a r)
  all_free : ∃ F : ℝ → ℝ, Measurable F ∧
    (∀ s ∈ Set.Ioc 0 (u*a), 0 ≤ F s ∧ F s ≤ 1) ∧
    single univ = ∫ s in (0 : ℝ)..u*a,
      weighted (M (univ : Finset ι) * w r ^ (univ : Finset ι).card) F s

def data {ι : Type*} (single : Finset ι → ℝ) (ordinary residual δ e : ℝ) (m : ℕ) : Data ι :=
  ⟨single, ordinary, residual, 10 * exp ((3*e-δ/128)*m),
    2*exp (3*e*m), exp (2*e*m)⟩

universe v

/-- All three single-fiber estimates with one cutoff and one common threshold.
No bound on the ordinary or multiple-fiber moment is used here. -/
theorem assemble {δ e : ℝ} (hδ : 0 < δ) (hd2 : δ ≤ 1/2) (he : 0 ≤ e) :
    ∀ᶠ m : ℕ in atTop, ∀ (I : Type v) [Fintype I] [DecidableEq I] (N : I → ℕ),
    (univ : Finset I).card = m → (∀ i, 3 ≤ N i) →
    Pairwise (fun i j => (N i).Coprime (N j)) →
    ∀ (r d : ℕ), 0 < r → r ≤ m → (d : ℝ) < δ*m → δ*m ≤ (d : ℝ)+1 →
    ∀ (x u a : ℝ), 0 < x → x ≤ 2 → 0 < u → u^2 = x / (π*M (univ : Finset I)) →
    0 ≤ a → a ≤ exp (e*m) → u^2*a ≤ 1/2 →
    ∀ (single : Finset I → ℝ) (ordinary residual : ℝ), Realizes N u a r single →
    Conditional univ r d (6/π^2*x^2*K r a) (data single ordinary residual δ e m) := by
  filter_upwards [SignFiberPatternRate.eventMean_rate.{v} (δ := δ) (b := δ/4)
    (by positivity) (by linarith) he, SignFiberEndRows.eventMean_eventually.{v} hδ] with m mid few
  intro I _ _ N hcard hN hcop r d hr hrm hd hd' x u a hx hx' hu hu2 ha ha' hh single o z R
  have hM : 0 < M (univ : Finset I) := by unfold M; positivity
  have hM' : M (univ : Finset I) ≤ 2^m := by
    unfold M
    exact pow_le_pow_right₀ (by norm_num) (by rw [hcard]; omega)
  have hW : 0 ≤ w r := by unfold w; positivity
  have lower {n : ℕ} (hn : d < n) : δ*m ≤ (n : ℝ) :=
    hd'.trans (by exact_mod_cast hn)
  have vis (J : Finset I) (hk : δ*m ≤ (Jᶜ.card : ℝ)) : J ≠ univ := by
    intro hj
    rw [hj, compl_univ, card_empty, Nat.cast_zero] at hk
    exact (lt_of_le_of_lt (Nat.cast_nonneg d) hd).not_ge hk
  refine ⟨by simp only [data]; positivity, by simp only [data]; positivity,
    (exp_pos _).le, ?_, ?_, ?_⟩
  · intro J _ hj hk
    have hk' : δ*m ≤ (Jᶜ.card : ℝ) := lower (by simpa only [card_compl, card_univ] using hk)
    obtain ⟨U,t,c,hU,ht,hc,eq⟩ := R.visible J (vis J hk')
    simp only [data, eq]
    apply avg_error hU
    intro σ hσ
    exact mid I N hN hcop J (lower hj) hk' σ _ _ (ht σ hσ) (hc σ hσ) _ _ x u a r
      hM hM' hW hx' hu hu2 ha ha' hh hr hrm
  · intro J _ hj
    have hk : δ*m ≤ (Jᶜ.card : ℝ) := by
      have hsum := card_add_card_compl J
      rw [card_univ] at hcard
      rw [hcard] at hsum
      have hsum' : (J.card : ℝ) + Jᶜ.card = m := by exact_mod_cast hsum
      have hj' : (J.card : ℝ) ≤ d := by exact_mod_cast hj
      linarith [mul_le_mul_of_nonneg_right hd2 (Nat.cast_nonneg (α := ℝ) m)]
    obtain ⟨U,t,c,hU,_,_,eq⟩ := R.visible J (vis J hk)
    simp only [data, eq]
    rw [← sub_zero (avg _ _)]
    apply avg_error hU
    intro σ _
    rw [sub_zero]
    refine SignFiberEndIntegral.few (F := fun s =>
      eventMean N J σ (t σ s) (c σ s) (u*s) (s/u) r) _ hM hW hu hu2 hx hx' ha ha' he
      (one_div_le_one_div_of_le hM hM') ?_
    intro s hs
    simpa only [mul_assoc] using few I N hN hcop J hk σ (t σ s) (c σ s) u s r
      (mul_nonneg hu.le hs.1.le)
  · intro J _ _
    by_cases hj : J = univ
    · obtain ⟨F,_,hF,eq⟩ := R.all_free
      simp only [data,hj,eq]
      exact SignFiberEndIntegral.many _ hM hW hu hu2 hx hx' ha ha' hF
    obtain ⟨U,t,c,hU,_,_,eq⟩ := R.visible J hj
    simp only [data,eq]
    rw [← sub_zero (avg _ _)]
    apply avg_error hU
    intro σ _
    rw [sub_zero]
    exact SignFiberEndIntegral.many (F := fun s =>
      eventMean N J σ (t σ s) (c σ s) (u*s) (s/u) r) _ hM hW hu hu2 hx hx' ha ha'
      (fun s _ => SignFiberEndRows.eventMean_bounds _ _ _ _ _ _ _ _)

end

end GrossCrossings.Directional.SignFiberAverageRows
