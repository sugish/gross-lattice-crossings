import GrossCrossings.Directional.SignUniform
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Comparing selected and uniformly sampled sign quadruples

This file is conditional only on the stated leading terms of the
selected masses (and on the local order hypotheses when counting
modular events). No independence, density or continuity assumption
is needed for the comparison. The two leading terms for the first
four arrivals require separate analysis, including the marked
factorial estimate, the Gamma integral and tail control. Neither
that analysis nor transfer from the arithmetic model is proved here.

A weight on the finite label arrays can record a probability law.
The identities and limit implications do not require normalization.
-/

namespace GrossCrossings.Directional.SignSelection

open Filter Topology Finset SignQuadruples SignUniform

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An integer relation gives every coordinate congruence,
even without coprimality or restrictions on the local orders. -/
theorem exact_subset (N : Option ι → ℕ) : event ι false ⊆ localEvent N := by
  classical
  intro X hx
  obtain ⟨_, ⟨β, hβ, h⟩, hd⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_univ _, ⟨β, ?_⟩, hd⟩
  intro j
  refine ⟨0, ?_⟩
  rw [mul_zero]
  cases j with
  | none =>
    have hb : (∑ i, sign (β i)) = 0 := hβ
    simpa [normalized, pair, sign] using hb
  | some k => exact h k

theorem eq_without_four (N : Option ι → ℕ)
    (hN : ∀ i, 3 ≤ N i) (h : ∀ i, N i ≠ 4) :
    localEvent N = event ι false := by
  classical
  ext X
  simp [localEvent, event, local_exact N X hN h]

theorem uniform_with_four [Nonempty ι] (N : Option ι → ℕ) (hN : ∀ i, 3 ≤ N i)
    (hp : Pairwise (fun i j => (N i).Coprime (N j))) (h : ∃ i, N i = 4) :
    probability ι (localEvent N) = probability ι (event ι true) := by
  classical
  have hs : localEvent N ⊆ sample ι := by
    intro X hx
    exact (mem_sample ι).mpr (mem_filter.mp hx).2.2
  have hc : (localEvent N).card = (event ι true).card := by
    have := mod_four_count ι
    have := count_with_four N hN hp h
    omega
  rw [probability_event, probability, inter_eq_left.mpr hs, hc]

variable {J C : ℝ}

/-- The comparison is independent of the common leading coefficient
`C`. The denominator is eventually positive by its assumed limit. -/
theorem amplification {a u : ℕ → ℝ} (hJ : 0 < J) (hC : 0 < C)
    (ha : Tendsto (fun n => a n / (3/4 : ℝ)^n) atTop (𝓝 (C*J/4)))
    (hu : Tendsto (fun n => u n / (3/8 : ℝ)^n) atTop (𝓝 C)) :
    (∀ᶠ n in atTop, 0 < u n) ∧
      Tendsto (fun n => (a n / u n) / (J * 2^n / 4)) atTop (𝓝 1) := by
  constructor
  · filter_upwards [hu.eventually_const_lt hC] with n hn
    exact (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (3/8)^n)).mp hn
  · have h := (ha.div hu hC.ne').div_const (J/4)
    rw [show C*J/4/C/(J/4) = 1 by field_simp] at h
    apply h.congr'
    filter_upwards with n
    change a n / (3/4 : ℝ)^n / (u n / (3/8 : ℝ)^n) / (J/4) = _
    rw [div_div_div_comm (a n) _ (u n) _, ← div_pow, show (3/4 : ℝ)/(3/8) = 2 by norm_num,
      ← div_mul_eq_div_div]
    rw [show (2 : ℝ)^n * (J/4) = J * 2^n / 4 by ring]

/-- A general ratio for nested finite events. The difference mass is
computed by additivity, not postulated as a third asymptotic. -/
theorem difference_fraction {Ω : ℕ → Type*} [∀ n, DecidableEq (Ω n)]
    (w : ∀ n, Ω n → ℝ) (E F : ∀ n, Finset (Ω n)) (hsub : ∀ n, E n ⊆ F n)
    (hJ : 0 < J)
    (hE : Tendsto (fun n => (∑ x ∈ E n, w n x) / (3/4 : ℝ)^n) atTop (𝓝 (3*J/4)))
    (hF : Tendsto (fun n => (∑ x ∈ F n, w n x) / (3/4 : ℝ)^n) atTop (𝓝 J)) :
    (∀ᶠ n in atTop, 0 < ∑ x ∈ F n, w n x) ∧
      Tendsto (fun n => (∑ x ∈ F n \ E n, w n x) / ∑ x ∈ F n, w n x)
        atTop (𝓝 (1/4)) := by
  constructor
  · filter_upwards [hF.eventually_const_lt hJ] with n hn
    exact (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (3/4)^n)).mp hn
  · have ht := (hF.sub hE).div hF hJ.ne'
    rw [show (J - 3*J/4)/J = 1/4 by field_simp; ring] at ht
    apply ht.congr'
    filter_upwards with n
    simp only [Pi.div_apply, sum_sdiff_eq_sub (hsub n), ← sub_div,
      div_div_div_cancel_right₀ (by positivity : (3/4 : ℝ)^n ≠ 0)]

/-- For the exact event only its selected leading term is input.
The comparison probability comes from the unconditional count. -/
theorem exact_amplification (w : ∀ n : ℕ, (Fin n → Column) → ℝ) (hJ : 0 < J)
    (he : Tendsto
      (fun n => (∑ x ∈ event (Fin n) false, w n x) / (3/4 : ℝ)^n) atTop (𝓝 (3*J/4))) :
    Tendsto (fun n => ((∑ x ∈ event (Fin n) false, w n x) /
      probability (Fin n) (event (Fin n) false)) / (J * 2^n / 4)) atTop (𝓝 1) :=
  (amplification hJ (by norm_num : (0 : ℝ) < 3) he exact_limit).2

/-- In the order-four case the uniform denominator is computed by
moving the exceptional column to the front. -/
theorem modular_amplification (N : ∀ n : ℕ, Option (Fin n) → ℕ)
    (w : ∀ n : ℕ, (Fin n → Column) → ℝ)
    (hN : ∀ᶠ n in atTop, ∀ i, 3 ≤ N n i)
    (hp : ∀ᶠ n in atTop, Pairwise (fun i j => (N n i).Coprime (N n j)))
    (hf : ∀ᶠ n in atTop, ∃ i, N n i = 4)
    (hJ : 0 < J)
    (hm : Tendsto
      (fun n => (∑ x ∈ localEvent (N n), w n x) / (3/4 : ℝ)^n) atTop (𝓝 J)) :
    Tendsto (fun n => ((∑ x ∈ localEvent (N n), w n x) /
      probability (Fin n) (localEvent (N n))) / (J * 2^n / 4)) atTop (𝓝 1) := by
  have hu : Tendsto (fun n => probability (Fin n) (localEvent (N n)) / (3/8 : ℝ)^n)
      atTop (𝓝 4) := by
    apply order_four_limit.congr'
    filter_upwards [hN, hp, hf, eventually_ge_atTop 1] with n h₁ h₂ h₃ hn
    let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    rw [uniform_with_four _ h₁ h₂ h₃]
  apply (amplification hJ (by norm_num : (0 : ℝ) < 4) _ hu).2
  rw [show 4*J/4 = J by ring]
  exact hm

/-- Among signed group relations selected by the first four arrivals,
one quarter fail the exact integer test, provided the two selected
leading terms from the analytic argument hold. -/
theorem modular_only_fraction (N : ∀ n : ℕ, Option (Fin n) → ℕ)
    (w : ∀ n : ℕ, (Fin n → Column) → ℝ) (hJ : 0 < J)
    (he : Tendsto
      (fun n => (∑ x ∈ event (Fin n) false, w n x) / (3/4 : ℝ)^n) atTop (𝓝 (3*J/4)))
    (hm : Tendsto
      (fun n => (∑ x ∈ localEvent (N n), w n x) / (3/4 : ℝ)^n) atTop (𝓝 J)) :
    (∀ᶠ n in atTop, 0 < ∑ x ∈ localEvent (N n), w n x) ∧
      Tendsto (fun n => (∑ x ∈ localEvent (N n) \ event (Fin n) false, w n x) /
        ∑ x ∈ localEvent (N n), w n x) atTop (𝓝 (1/4)) :=
  difference_fraction w _ _ (fun n => exact_subset (N n)) hJ he hm

/-- The proposed disk-overlap constant. Here we need only positivity,
not its derivation from the disk integral. -/
noncomputable def diskFactor : ℝ := 1 - 16 / (3 * Real.pi ^ 2)

theorem diskFactor_pos : 0 < diskFactor := by
  unfold diskFactor
  apply sub_pos.mpr
  apply (div_lt_iff₀ (by positivity : 0 < 3 * Real.pi ^ 2)).mpr
  nlinarith [Real.pi_gt_three]

/-- Both comparisons in the order-four case with the explicit constant.
The last two hypotheses are the analytic inputs. -/
theorem order_four_selection (N : ∀ n : ℕ, Option (Fin n) → ℕ)
    (w : ∀ n : ℕ, (Fin n → Column) → ℝ)
    (hN : ∀ᶠ n in atTop, ∀ i, 3 ≤ N n i)
    (hp : ∀ᶠ n in atTop, Pairwise (fun i j => (N n i).Coprime (N n j)))
    (hf : ∀ᶠ n in atTop, ∃ i, N n i = 4)
    (he : Tendsto (fun n => (∑ x ∈ event (Fin n) false, w n x) / (3/4 : ℝ)^n)
      atTop (𝓝 (3*diskFactor/4)))
    (hm : Tendsto (fun n => (∑ x ∈ localEvent (N n), w n x) / (3/4 : ℝ)^n)
      atTop (𝓝 diskFactor)) :
    Tendsto (fun n => ((∑ x ∈ event (Fin n) false, w n x) /
      probability (Fin n) (event (Fin n) false)) / (diskFactor * 2^n / 4)) atTop (𝓝 1) ∧
    Tendsto (fun n => ((∑ x ∈ localEvent (N n), w n x) /
      probability (Fin n) (localEvent (N n))) / (diskFactor * 2^n / 4)) atTop (𝓝 1) ∧
    (∀ᶠ n in atTop, 0 < ∑ x ∈ localEvent (N n), w n x) ∧
    Tendsto (fun n => (∑ x ∈ localEvent (N n) \ event (Fin n) false, w n x) /
      ∑ x ∈ localEvent (N n), w n x) atTop (𝓝 (1/4)) :=
  ⟨exact_amplification w diskFactor_pos he,
    modular_amplification N w hN hp hf diskFactor_pos hm,
    modular_only_fraction N w diskFactor_pos he hm⟩

end GrossCrossings.Directional.SignSelection
