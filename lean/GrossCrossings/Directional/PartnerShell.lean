import GrossCrossings.Directional.GapWeighted
import GrossCrossings.Directional.PartnerFibre
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A single shell of partner frequencies on the full grid

Finite part of the estimate before (3) in short-partners-v21.md.
The coefficients are the actual samples of the real-line Fourier
transform. No statement about Poisson summation or rapid decay is needed
for the bound in terms of their squares.
-/

noncomputable section
namespace GrossCrossings.Directional.PartnerShell

open Finset MeasureTheory PartnerFibre

variable {D : ℕ} [NeZero D]

/-- The transform with the negative exponential convention. -/
def hat (ψ : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, (ψ x : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ξ * x)

/-- The multiplicity is included before taking the squared norm. -/
def coeff (b : ℕ) (δ : ℝ) (ψ : ℝ → ℝ) (m : ℕ → ℕ) (p : Mode) : ℂ :=
  (m p.1 : ℂ) * ((δ / b : ℝ) : ℂ) * hat ψ (δ * p.2 / b)

/-- Only t = 0 is removed. A nonzero t folding to the zero residue is kept. -/
def shell (S : Finset ℕ) (L : Finset ℤ) (b : ℕ) (δ : ℝ) (ψ : ℝ → ℝ)
    (m : ℕ → ℕ) (j : ZMod D) : ℂ :=
  ∑ p ∈ modes S L D b, coeff b δ ψ m p *
    ZMod.stdAddChar (j * (frequency b p : ZMod D))

/-- Normalized grid energy from any uniform residue bound. -/
theorem grid (S : Finset ℕ) (L : Finset ℤ) (b : ℕ) (δ : ℝ) (ψ : ℝ → ℝ)
    (m : ℕ → ℕ) {M : ℕ} (hM : ∀ r : ℤ, (fibre S L D b r).card ≤ M) :
    (∑ j : ZMod D, ‖shell S L b δ ψ m j‖^2) / (D : ℝ) ≤
      (M : ℝ) * ∑ p ∈ modes S L D b, ‖coeff b δ ψ m p‖^2 := by
  let f := fun p : Mode => (frequency b p : ZMod D)
  have hf (t : ZMod D) :
      (∑ p ∈ modes S L D b with f p = t, (1 : ℝ)) ≤ (M : ℝ) := by
    have hs : ((modes S L D b).filter fun p => f p = t) ⊆ fibre S L D b t.val := by
      intro p hp
      obtain ⟨hm, he⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨hm, (ZMod.intCast_eq_intCast_iff _ _ D).mp ?_⟩
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      exact he
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr ((card_le_card hs).trans (hM _))
  have h := GapParseval.bounded_mass (modes S L D b) f (coeff b δ ψ m)
    (fun _ => (1 : ℝ)) (fun _ _ => zero_lt_one) hf
  have hd : 0 < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  rw [div_le_iff₀ hd, mul_comm _ (D : ℝ), ← mul_assoc]
  simpa only [shell, f, div_one] using h

/-- Keep the individual Fourier samples, summing over every nonzero
frequency index of the given shell. -/
theorem squares (S : Finset ℕ) (L : Finset ℤ) (b : ℕ) (δ : ℝ) (ψ : ℝ → ℝ)
    (m : ℕ → ℕ) {T B : ℕ} (hd : 1 < D)
    (ht : ∀ t ∈ L, t.natAbs ≤ T) (he : ∀ E ∈ S, ((E : ℤ)-D).natAbs ≤ B) :
    (∑ j : ZMod D, ‖shell S L b δ ψ m j‖^2) / (D : ℝ) ≤
      (bound D T B : ℝ) * ((δ / b)^2 *
        (∑ t ∈ L.erase 0, ‖hat ψ (δ * t / b)‖^2) *
        ∑ E ∈ S with b ∣ E, (m E : ℝ)^2) := by
  refine (grid S L b δ ψ m (fun r => fibre_le S L b r hd ht he)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hs : modes S L D b ⊆ (S.filter fun E => b ∣ E) ×ˢ L.erase 0 := by
    intro p hp
    obtain ⟨hm, _, hb, hn⟩ := mem_filter.mp hp
    obtain ⟨hs, hl⟩ := mem_product.mp hm
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hs,hb⟩, mem_erase.mpr ⟨hn,hl⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans_eq ?_
  rw [sum_product, mul_sum]
  refine sum_congr rfl fun E _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  simp only [coeff, Complex.norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Apply a supplied bound on the squared Fourier samples of this shell.
The divisor count is provided by PartnerFibre.fibre_le. -/
theorem shell_bound (S : Finset ℕ) (L : Finset ℤ) (b : ℕ) (δ : ℝ) (ψ : ℝ → ℝ)
    (m : ℕ → ℕ) {T B : ℕ} (hd : 1 < D)
    (ht : ∀ t ∈ L, t.natAbs ≤ T) (he : ∀ E ∈ S, ((E : ℤ)-D).natAbs ≤ B)
    {A : ℝ} (hψ : ∀ t ∈ L, t ≠ 0 → ‖hat ψ (δ * t / b)‖^2 ≤ A) :
    (∑ j : ZMod D, ‖shell S L b δ ψ m j‖^2) / (D : ℝ) ≤
      (bound D T B : ℝ) * ((δ / b)^2 * (((L.erase 0).card : ℝ) * A) *
        ∑ E ∈ S with b ∣ E, (m E : ℝ)^2) := by
  refine (squares S L b δ ψ m hd ht he).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun t ht' => hψ t (mem_erase.mp ht').2 (mem_erase.mp ht').1

end GrossCrossings.Directional.PartnerShell
