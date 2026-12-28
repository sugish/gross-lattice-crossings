import GrossCrossings.Directional.PartnerScaleMajorant
import GrossCrossings.Directional.PartnerTailVariance
import GrossCrossings.Directional.PartnerLargeSum

/-!
# Variance of the large Möbius divisors on the partner grid

For an arbitrary finite selection of divisors above P, the normalized
first moment combines the nonnegative grid samples and their circle
means. Together with the pointwise divisor bound this reduces the whole
signed sum to the single variance at b=1.
-/

namespace GrossCrossings.Directional.PartnerPoisson

open Finset ArithmeticFunction MeasureTheory PartnerScale
open scoped ArithmeticFunction.Moebius

/-- Apply the signed quadratic estimate to the actual periodizations.
Only the variance V of the full periodization is an input estimate. -/
theorem partner_large_variance {D : ℕ} [NeZero D] {δ B M P V : ℝ} {ψ : ℝ → ℝ}
    (s J : Finset ℕ) (m : ℕ → ℕ)
    (hpos : ∀ E ∈ s, 0 < E) (hP : 0 < P) (hJ : ∀ b ∈ J, P < (b:ℝ))
    (hδ : 0 < δ) (hB : 0 ≤ B) (hψ : ∀ x, 0 ≤ ψ x)
    (hs : ∀ x, ψ x ≠ 0 → 0 < x ∧ x ≤ B) (hm : ∀ x, ψ x ≤ M)
    (hV : (∑ j : ZMod D, (sample s 1 δ ψ m j - mainTerm s D 1 δ ψ m)^2) /
      (D:ℝ) ≤ V) :
    let A := (tauPeak s : ℝ)
    let C := mainTerm s D 1 δ ψ m
    let L := (M*B + (∫ x, ψ x))*δ/P * ∑ E ∈ s, (E.divisors.card:ℝ)*m E
    (∑ j : ZMod D, (∑ b ∈ J, (μ b : ℝ) *
      (sample s b δ ψ m j - mainTerm s D b δ ψ m))^2)/(D:ℝ) ≤
      2*A*C*L + A^2*V + L^2 := by
  intro A C L
  have hD : 0 < (D:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  have hcard : ((univ : Finset (ZMod D)).card : ℝ) = D := by
    rw [card_univ, ZMod.card]
  have hy (b : ℕ) (j : ZMod D) : 0 ≤ sample s b δ ψ m j := by
    refine sum_nonneg fun E _ => ?_
    exact mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ => hψ _)
  have hz (b : ℕ) : 0 ≤ mainTerm s D b δ ψ m := by
    unfold mainTerm
    exact mul_nonneg (mul_nonneg (div_nonneg hδ.le (Nat.cast_nonneg _))
      (integral_nonneg hψ)) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hdom (j : ZMod D) : (∑ b ∈ J, sample s b δ ψ m j) ≤
      A * sample s 1 δ ψ m j :=
    (sample_majorant s m D j J hδ hpos hψ
      (fun x hx => ⟨(hs x hx).1.le,(hs x hx).2⟩)).2
  have hL : (∑ j : ZMod D, ∑ b ∈ J, sample s b δ ψ m j) +
      ((univ : Finset (ZMod D)).card : ℝ) * (∑ b ∈ J, mainTerm s D b δ ψ m) ≤
      ((univ : Finset (ZMod D)).card : ℝ) * L := by
    rw [hcard]
    have h := PartnerLargeSum.large_sum_le (D := D) s J m
      (fun E hE => (hpos E hE).ne') hP hJ hδ hB hψ hs hm
    rw [sum_add_distrib, ← sum_div, sum_comm (s := J), ← le_sub_iff_add_le,
      div_le_iff₀ hD] at h
    unfold L
    linarith only [h]
  have hV' : (∑ j : ZMod D, (sample s 1 δ ψ m j - C)^2) ≤
      ((univ : Finset (ZMod D)).card : ℝ) * V := by
    rw [hcard, mul_comm]
    exact (div_le_iff₀ hD).mp hV
  have hu := PartnerTailVariance.divisor_tail
    (s := (univ : Finset (ZMod D))) (t := J) (A := A) (C := C)
    (w := fun b => (μ b : ℝ)) (F := sample s 1 δ ψ m)
    (Y := fun b j => sample s b δ ψ m j) (Z := fun b => mainTerm s D b δ ψ m)
    (f := fun b j => sample s b δ ψ m j) (m := fun b => mainTerm s D b δ ψ m)
    (Nat.cast_nonneg _) (hz 1)
    (fun b _ => by rw [Real.norm_eq_abs]; exact_mod_cast abs_moebius_le_one (n := b))
    (fun j _ b _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hy b j)])
    (fun b _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hz b)])
    (fun j _ => hdom j) hL hV'
  rw [hcard] at hu
  simp_rw [Real.norm_eq_abs, sq_abs] at hu
  rw [div_le_iff₀ hD, mul_comm _ (D:ℝ)]
  exact hu

end GrossCrossings.Directional.PartnerPoisson
