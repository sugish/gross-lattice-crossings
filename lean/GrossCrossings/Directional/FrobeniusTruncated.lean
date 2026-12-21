import GrossCrossings.Directional.FrobeniusSubcritical
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A uniform cutoff for subcritical moments

Scale the observations exceeding 2^J by 2^(-J), then apply the same
finite layer argument. The denominator remains the full sample size.
-/

namespace GrossCrossings.Directional.FrobeniusTruncated

open Finset FrobeniusMoments FrobeniusWitness FrobeniusSubcritical

variable {ι : Type*} [Fintype ι] {q s : ℕ}

noncomputable def excess (ι : Type*) [Fintype ι] (q s J : ℕ) : ℝ :=
  (∑ a ∈ tail ι q (2 ^ J), Z a q ^ s) / (sample ι q).card

private theorem filter_eq (ι : Type*) [Fintype ι] (q J j : ℕ) :
    (tail ι q (2 ^ J)).filter (fun a => (2 : ℝ) ^ j < Z a q / 2 ^ J) =
      tail ι q (2 ^ (J + j)) := by
  ext a
  rw [mem_filter, mem_tail, mem_tail, lt_div_iff₀ (by positivity), mul_comm, ← pow_add]
  have h : (2 : ℝ) ^ J ≤ 2 ^ (J + j) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact ⟨fun t => ⟨t.1.1, t.2⟩, fun t => ⟨⟨t.1, h.trans_lt t.2⟩, t.2⟩⟩

private theorem shifted (hq : 0 < q) (J : ℕ) :
    excess ι q s J ≤ layer ι q s (2 ^ J) + ((2 : ℝ) ^ s - 1) *
      ∑ j ∈ range (terminal (Fintype.card ι) q), layer ι q s (2 ^ (J + j)) := by
  let N := terminal (Fintype.card ι) q
  let A := tail ι q (2 ^ J)
  let X := fun a : ι → ℕ => Z a q / (2 : ℝ) ^ J
  have hp : 0 < (2 : ℝ) ^ J := by positivity
  calc
    excess ι q s J ≤ ((∑ a ∈ A, layers s N 2 (X a)) * ((2 : ℝ) ^ J) ^ s) /
        (sample ι q).card := by
      rw [sum_mul]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro a ha
      have hx : 1 ≤ X a := (one_le_div hp).mpr (mem_tail.mp ha).2.le
      have hcut : X a ≤ 2 ^ N :=
        (div_le_self (Z_nonneg _ _) (one_le_pow₀ (by norm_num))).trans
          (terminal_covers hq (mem_filter.mp ha).1).le
      have h := (pointwise s N (by norm_num : (1 : ℝ) ≤ 2) hx hcut).1
      unfold X at h
      rw [div_pow] at h
      exact (div_le_iff₀ (pow_pos hp s)).mp h
    _ = _ := by
      rw [sum_layers]
      simp only [A, X, filter_eq]
      simp only [N, layer, pow_add, mul_pow, div_eq_mul_inv, add_mul, sum_mul, mul_sum]
      congr 1
      · ring
      · apply sum_congr rfl
        intro j _
        ring

private theorem shifted_geometric (J N : ℕ) :
    (∑ j ∈ range N, (1 + (↑(J + j) : ℝ)) / 2 ^ (J + j)) ≤ (2 * (J : ℝ) + 4) / 2 ^ J := by
  have h := geometric (J + N)
  rw [sum_range_add] at h
  have hpos : 0 ≤ (2 * (↑(J + N) : ℝ) + 4) / 2 ^ (J + N) := by positivity
  linarith only [h, hpos, geometric J]

/-- The contribution from the strict tail tends uniformly to zero
at the explicit rate (1 + J) / 2^J for each s below the dimension. -/
theorem upper (hn : 2 ≤ Fintype.card ι) (hq : 1 < q) (hs : s < Fintype.card ι) (J : ℕ) :
    excess ι q s J ≤
      (1 + (J : ℝ) + (2 ^ s - 1) * (2 * J + 4)) * FrobeniusUniformTail.K (Fintype.card ι) /
        2 ^ J := by
  let K := FrobeniusUniformTail.K (Fintype.card ι)
  let N := terminal (Fintype.card ι) q
  have hk : 0 ≤ K := (FrobeniusUniformTail.K_pos hn).le
  have h (j : ℕ) : layer ι q s (2 ^ j) ≤ (1 + (j : ℝ)) / 2 ^ j * K :=
    dyadic_layer_le hs hk (fun _ hR => FrobeniusUniformTail.upper hn hq hR) j
  have ht : (∑ j ∈ range N, layer ι q s (2 ^ (J + j))) ≤ (2 * (J : ℝ) + 4) / 2 ^ J * K := by
    refine (sum_le_sum fun j _ => h (J + j)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (shifted_geometric J N) hk
  have hp : 0 ≤ (2 : ℝ) ^ s - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  exact (shifted (by omega : 0 < q) J).trans
    ((add_le_add (h J) (mul_le_mul_of_nonneg_left ht hp)).trans_eq (by unfold K; ring))

/-- One cutoff works simultaneously for all moduli and all larger
dyadic thresholds. -/
theorem uniform_cutoff (hn : 2 ≤ Fintype.card ι) (hs : s < Fintype.card ι)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J₀ : ℕ, ∀ q : ℕ, 1 < q → ∀ J : ℕ, J₀ ≤ J → excess ι q s J < ε := by
  let K := FrobeniusUniformTail.K (Fintype.card ι)
  let A := (1 + ((2 : ℝ) ^ s - 1) * 4) * K
  let B := (1 + ((2 : ℝ) ^ s - 1) * 2) * K
  have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2)
  have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have ht := (h₀.mul_const A).add (h₁.mul_const B)
  simp only [zero_mul, add_zero, pow_zero, pow_one] at ht
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨J₀, fun q hq J hJ => (upper hn hq hs J).trans_lt ?_⟩
  exact lt_of_eq_of_lt (by unfold A B K; ring) (hJ₀ J hJ)

end GrossCrossings.Directional.FrobeniusTruncated
