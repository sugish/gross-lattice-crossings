import GrossCrossings.Directional.FrobeniusWitness

/-!
# Size of the fixed-modulus sample

For a common divisor `d ≥ 2` the loss in a box of dimension `n ≥ 2` is
at most `d⁻²` of the total. Bounding a finite sum by telescoping suffices.
-/

open Finset
open GrossCrossings.Directional.FrobeniusWitness

namespace GrossCrossings.Directional.FrobeniusSample

variable {ι : Type*} [Fintype ι] {q n : ℕ}

private noncomputable def full (ι : Type*) [Fintype ι] (q : ℕ) : Finset (ι → ℕ) := by
  classical
  exact Fintype.piFinset fun _ : ι => Icc 1 q

private theorem mem_full {x : ι → ℕ} :
    x ∈ full ι q ↔ ∀ i, 0 < x i ∧ x i ≤ q := by
  classical
  simp only [full, Fintype.mem_piFinset, mem_Icc, Nat.succ_le_iff]

private theorem card_full (ι : Type*) [Fintype ι] (q : ℕ) :
    (full ι q).card = q ^ Fintype.card ι := by
  classical
  simp [full, Fintype.card_piFinset, Nat.card_Icc]

private noncomputable def multiples (ι : Type*) [Fintype ι] (q d : ℕ) :
    Finset (ι → ℕ) := by
  classical
  exact (full ι (q / d)).image fun y i => d * y i

/-- A nonprimitive tuple is recovered from its quotient by a common divisor. -/
private theorem bad_covered (hq : 0 < q) :
    ∀ x ∈ full ι q, ¬ Primitive x q → ∃ j ∈ range q, x ∈ multiples ι q (j + 2) := by
  classical
  intro x hx hp
  unfold Primitive at hp
  push Not at hp
  obtain ⟨d, hd, hxdiv, hne⟩ := hp
  have hd₀ := Nat.pos_of_dvd_of_pos hd hq
  have hdq := Nat.le_of_dvd hq hd
  refine ⟨d - 2, mem_range.mpr (by omega), ?_⟩
  rw [show d - 2 + 2 = d by omega, multiples, mem_image]
  refine ⟨fun i => x i / d, mem_full.mpr ?_, funext fun i => Nat.mul_div_cancel' (hxdiv i)⟩
  intro i
  obtain ⟨hxi, hxi'⟩ := mem_full.mp hx i
  exact ⟨Nat.div_pos (Nat.le_of_dvd hxi (hxdiv i)) hd₀, Nat.div_le_div_right hxi'⟩

private theorem multiples_bound (hn : 2 ≤ Fintype.card ι) (q : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    ((multiples ι q d).card : ℝ) ≤ (q : ℝ) ^ Fintype.card ι * (1 / (d : ℝ) ^ 2) := by
  classical
  have hcard : (multiples ι q d).card ≤ (q / d) ^ Fintype.card ι :=
    card_image_le.trans_eq (card_full ι (q / d))
  have hd₀ : 0 < d := by omega
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdiv : (↑(q / d : ℕ) : ℝ) ≤ (q : ℝ) / d := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self q d
  calc
    _ ≤ (↑(q / d : ℕ) : ℝ) ^ Fintype.card ι := by exact_mod_cast hcard
    _ ≤ ((q : ℝ) / d) ^ Fintype.card ι := pow_le_pow_left₀ (by positivity) hdiv _
    _ = (q : ℝ) ^ Fintype.card ι * (1 / (d : ℝ)) ^ Fintype.card ι := by
      rw [← mul_pow, mul_one_div]
    _ ≤ _ := by
      rw [← one_div_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) ((div_le_one (by positivity)).mpr hd') hn)
        (by positivity)

/-- A uniform lower bound for the number of ordered primitive inputs. -/
theorem sample_lower (hn : 2 ≤ Fintype.card ι) (hq : 0 < q) :
    (q : ℝ) ^ Fintype.card ι / 4 ≤ ((sample ι q).card : ℝ) := by
  classical
  let bad := (full ι q).filter (fun x => ¬ Primitive x q)
  have hcover : bad ⊆ (range q).biUnion (fun j => multiples ι q (j + 2)) := by
    intro x hx
    exact mem_biUnion.mpr (bad_covered hq x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
  have hb : (bad.card : ℝ) ≤ (q : ℝ) ^ Fintype.card ι * (3 / 4) := by
    calc
      _ ≤ ∑ j ∈ range q, ((multiples ι q (j + 2)).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact Nat.cast_le.mpr ((card_le_card hcover).trans card_biUnion_le)
      _ ≤ ∑ j ∈ range q, (q : ℝ) ^ Fintype.card ι * (1 / ((j : ℝ) + 2) ^ 2) := by
        apply sum_le_sum
        intro j _
        simpa using multiples_bound hn q (show 2 ≤ j + 2 by omega)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_square_tail q) (by positivity)
  have he : (sample ι q).card + bad.card = q ^ Fintype.card ι :=
    (card_filter_add_card_filter_not (s := full ι q) (fun x => Primitive x q)).trans
      (card_full ι q)
  have he' : ((sample ι q).card : ℝ) + bad.card = (q : ℝ) ^ Fintype.card ι := by
    exact_mod_cast he
  linarith

theorem sample_lower_fin (hn : 2 ≤ n) (hq : 0 < q) :
    (q : ℝ) ^ n / 4 ≤ ((sample (Fin n) q).card : ℝ) := by
  simpa only [Fintype.card_fin] using
    sample_lower (ι := Fin n) (by rwa [Fintype.card_fin]) hq

end GrossCrossings.Directional.FrobeniusSample
