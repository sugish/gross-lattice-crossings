import GrossCrossings.Directional.PartnerPoisson
import GrossCrossings.Directional.PartnerDecay

/-!
# Passing the partner Fourier series to the actual finite grid

At every j modulo D we recover the centered sum in Section 2 of
short-partners-v21.md as the limit of the shells bounded in PartnerShell.
This is pointwise convergence of the finite sums over arbitrary finite
sets of frequencies, ordered by inclusion.
-/

noncomputable section
namespace GrossCrossings.Directional.PartnerPoisson

open Filter Finset MeasureTheory PartnerFibre PartnerShell
open scoped Topology ContDiff

variable {D : ℕ} [NeZero D] {b : ℕ} {δ : ℝ} {ψ : ℝ → ℝ}

def partners (S : Finset ℕ) (D b : ℕ) : Finset ℕ :=
  S.filter fun E => D.Coprime E ∧ b ∣ E

/-- The real sum F_b at a numerator j, before centering. -/
def sample (S : Finset ℕ) (b : ℕ) (δ : ℝ) (ψ : ℝ → ℝ) (m : ℕ → ℕ)
    (j : ZMod D) : ℝ :=
  ∑ E ∈ partners S D b, (m E : ℝ) *
    ∑' n : ℤ, ψ (((E : ℝ) / b * ((j.val : ℝ) / D) - n) / (δ / b))

/-- C_b is the continuous mean, without the nonzero modes that happen
to lie in the zero residue class on the discrete grid. -/
def mainTerm (S : Finset ℕ) (D b : ℕ) (δ : ℝ) (ψ : ℝ → ℝ) (m : ℕ → ℕ) : ℝ :=
  (δ / b) * (∫ z, ψ z) * ∑ E ∈ partners S D b, (m E : ℝ)

def modeTerm (b : ℕ) (δ : ℝ) (ψ : ℝ → ℝ) (m : ℕ → ℕ)
    (j : ZMod D) (E : ℕ) (t : ℤ) : ℂ :=
  if t = 0 then 0 else coeff b δ ψ m (E,t) *
    ZMod.stdAddChar (j * (frequency b (E,t) : ZMod D))

theorem grid_character (j : ZMod D) {E : ℕ} (hb : 0 < b) (he : b ∣ E) (t : ℤ) :
    ZMod.stdAddChar (j * (frequency b (E,t) : ZMod D)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t *
        (((E : ℝ) / b * ((j.val : ℝ) / D) : ℝ) : ℂ)) := by
  have hz : j * (frequency b (E,t) : ZMod D) =
      (((j.val : ℤ) * frequency b (E,t) : ℤ) : ZMod D) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hz, ZMod.stdAddChar_coe, frequency]
  simp only [Int.cast_mul, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_natCast]
  rw [Nat.cast_div he (show (b : ℂ) ≠ 0 by exact_mod_cast hb.ne')]
  congr 1
  ring

theorem row_series (hc : HasCompactSupport ψ) (hψ : ContDiff ℝ ∞ ψ)
    (hb : 0 < b) (hδ : 0 < δ) (m : ℕ → ℕ) (j : ZMod D) {E : ℕ} (he : b ∣ E) :
    HasSum (modeTerm b δ ψ m j E)
      ((m E : ℂ) * ((↑(∑' n : ℤ, ψ (((E : ℝ) / b * ((j.val : ℝ) / D) - n) /
        (δ / b))) : ℂ) - ((δ / b : ℝ) : ℂ) * ↑(∫ z, ψ z))) := by
  refine ((centered hc hψ (div_pos hδ (Nat.cast_pos.mpr hb))
    ((E : ℝ) / b * ((j.val : ℝ) / D))).mul_left (m E : ℂ)).congr_fun ?_
  intro t
  by_cases ht : t = 0
  · simp [modeTerm, ht]
  · rw [modeTerm, if_neg ht, coeff, grid_character j hb he t, PartnerDecay.hat_eq, if_neg ht]
    dsimp only
    rw [show δ * (t : ℝ) / b = δ / b * t by ring]
    ring

theorem grid_series (S : Finset ℕ) (hc : HasCompactSupport ψ) (hψ : ContDiff ℝ ∞ ψ)
    (hb : 0 < b) (hδ : 0 < δ) (m : ℕ → ℕ) (j : ZMod D) :
    HasSum (fun t : ℤ => ∑ E ∈ partners S D b, modeTerm b δ ψ m j E t)
      (↑(sample S b δ ψ m j - mainTerm S D b δ ψ m) : ℂ) := by
  have h := hasSum_sum (s := partners S D b)
    (fun E hE => row_series hc hψ hb hδ m j (mem_filter.mp hE).2.2)
  convert h using 1
  simp only [sample, mainTerm, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_natCast, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro E _
  ring

theorem shell_eq (S : Finset ℕ) (L : Finset ℤ) (b : ℕ) (δ : ℝ) (ψ : ℝ → ℝ)
    (m : ℕ → ℕ) (j : ZMod D) :
    shell S L b δ ψ m j =
      ∑ t ∈ L, ∑ E ∈ partners S D b, modeTerm b δ ψ m j E t := by
  rw [shell, modes, sum_filter, sum_product, sum_comm]
  refine sum_congr rfl ?_
  intro t _
  rw [partners, sum_filter]
  refine sum_congr rfl ?_
  intro E _
  by_cases h : D.Coprime E <;> by_cases h' : b ∣ E <;> by_cases ht : t = 0 <;>
    simp [modeTerm, h, h', ht]

theorem shell_limit (S : Finset ℕ) (hc : HasCompactSupport ψ) (hψ : ContDiff ℝ ∞ ψ)
    (hb : 0 < b) (hδ : 0 < δ) (m : ℕ → ℕ) (j : ZMod D) :
    Tendsto (fun L : Finset ℤ => shell S L b δ ψ m j) atTop
      (𝓝 (↑(sample S b δ ψ m j - mainTerm S D b δ ψ m) : ℂ)) := by
  simp only [shell_eq]
  exact grid_series S hc hψ hb hδ m j

/-- The finite normalized second moment converges with no loss in D. -/
theorem energy_limit (S : Finset ℕ) (hc : HasCompactSupport ψ) (hψ : ContDiff ℝ ∞ ψ)
    (hb : 0 < b) (hδ : 0 < δ) (m : ℕ → ℕ) (D : ℕ) [NeZero D] :
    Tendsto (fun L : Finset ℤ =>
      (∑ j : ZMod D, ‖shell S L b δ ψ m j‖ ^ 2) / (D : ℝ)) atTop
      (𝓝 ((∑ j : ZMod D, (sample S b δ ψ m j - mainTerm S D b δ ψ m) ^ 2) /
        (D : ℝ))) := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    (tendsto_finsetSum Finset.univ (fun (j : ZMod D) _ =>
      (shell_limit S hc hψ hb hδ m j).norm.pow 2)).div_const (D : ℝ)

/-- A uniform estimate on an exhausting sequence of finite frequency sets
transfers to the entire centered partner count. -/
theorem energy_le (S : Finset ℕ) (hc : HasCompactSupport ψ) (hψ : ContDiff ℝ ∞ ψ)
    (hb : 0 < b) (hδ : 0 < δ) (m : ℕ → ℕ) (D : ℕ) [NeZero D]
    {L : ℕ → Finset ℤ} (hL : Tendsto L atTop atTop) {A : ℝ}
    (hA : ∀ᶠ k in atTop, (∑ j : ZMod D, ‖shell S (L k) b δ ψ m j‖ ^ 2) / (D : ℝ) ≤ A) :
    (∑ j : ZMod D, (sample S b δ ψ m j - mainTerm S D b δ ψ m) ^ 2) / (D : ℝ) ≤ A :=
  le_of_tendsto ((energy_limit S hc hψ hb hδ m D).comp hL) hA

end GrossCrossings.Directional.PartnerPoisson
