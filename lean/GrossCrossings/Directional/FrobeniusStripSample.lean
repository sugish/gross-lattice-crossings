import GrossCrossings.Directional.FrobeniusStripCount
import GrossCrossings.Directional.FrobeniusWitness

/-!
# Primitive tuples in a short residue strip

A finite set satisfying the divisor count bound retains at least a quarter
of its ordered tuples after the joint primitivity test in every dimension
at least two. Apply this estimate separately at each multiplier and sum
the incidences, with repetitions.
-/

open Finset GrossCrossings.Directional.FrobeniusWitness
open GrossCrossings.Directional.FrobeniusStripCount

namespace GrossCrossings.Directional.FrobeniusStripSample

variable {n q L t : ℕ}

private def box (n : ℕ) (S : Finset ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun _ => S

private theorem card_box (n : ℕ) (S : Finset ℕ) : (box n S).card = S.card ^ n := by
  simp [box, Fintype.card_piFinset]

private def divBox (n q : ℕ) (S : Finset ℕ) (d : ℕ) : Finset (Fin n → ℕ) :=
  if d ∣ q then box n (S.filter fun a => d ∣ a) else ∅

private theorem divBox_bound (hn : 2 ≤ n) (S : Finset ℕ)
    (hm : ∀ d : ℕ, d ∣ q → (S.filter fun a => d ∣ a).card ≤ S.card / d)
    {d : ℕ} (hd : 2 ≤ d) :
    ((divBox n q S d).card : ℝ) ≤ (S.card : ℝ)^n * (1 / (d : ℝ)^2) := by
  unfold divBox
  split
  next h =>
    rw [card_box, Nat.cast_pow]
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hd₀ : 0 < d := by omega
    have hs : ((S.filter fun a => d ∣ a).card : ℝ) ≤ (S.card : ℝ) / d := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (Nat.mul_le_mul_right d (hm d h)).trans (Nat.div_mul_le_self S.card d)
    calc
      _ ≤ ((S.card : ℝ) / d)^n := pow_le_pow_left₀ (by positivity) hs _
      _ = (S.card : ℝ)^n * (1 / (d : ℝ))^n := by rw [← mul_pow, mul_one_div]
      _ ≤ _ := by
        rw [← one_div_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by positivity) ((div_le_one (by positivity)).mpr hd') hn)
          (by positivity)
  next =>
    rw [card_empty, Nat.cast_zero]
    positivity

/-- The divisor bound is only needed for divisors of the fixed last generator. -/
theorem primitive_in_set (hn : 2 ≤ n) (hq : 0 < q) (S : Finset ℕ) (hS : S ⊆ Icc 1 q)
    (hm : ∀ d : ℕ, d ∣ q → (S.filter fun a => d ∣ a).card ≤ S.card / d) :
    (S.card : ℝ)^n ≤ 4 * (((sample (Fin n) q).filter fun a => ∀ i, a i ∈ S).card : ℝ) := by
  classical
  let bad := (box n S).filter (fun x => ¬ Primitive x q)
  have hcov : bad ⊆ (range q).biUnion (fun j => divBox n q S (j + 2)) := by
    intro x hx
    obtain ⟨hxS, hp⟩ := mem_filter.mp hx
    rw [box, Fintype.mem_piFinset] at hxS
    unfold Primitive at hp
    push Not at hp
    obtain ⟨d, hd, hxdiv, hne⟩ := hp
    have hd₀ := Nat.pos_of_dvd_of_pos hd hq
    have hdq := Nat.le_of_dvd hq hd
    refine mem_biUnion.mpr ⟨d - 2, mem_range.mpr (by omega), ?_⟩
    rw [show d - 2 + 2 = d by omega, divBox, if_pos hd, box, Fintype.mem_piFinset]
    exact fun i => mem_filter.mpr ⟨hxS i, hxdiv i⟩
  have hb : (bad.card : ℝ) ≤ (S.card : ℝ)^n * (3 / 4) := by
    calc
      _ ≤ ∑ j ∈ range q, ((divBox n q S (j + 2)).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact Nat.cast_le.mpr ((card_le_card hcov).trans card_biUnion_le)
      _ ≤ ∑ j ∈ range q, (S.card : ℝ)^n * (1 / ((j : ℝ) + 2)^2) := by
        apply sum_le_sum
        intro j _
        simpa using divBox_bound hn S hm (show 2 ≤ j + 2 by omega)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_square_tail q) (by positivity)
  have hset : ((sample (Fin n) q).filter fun a => ∀ i, a i ∈ S) =
      (box n S).filter fun a => Primitive a q := by
    ext x
    rw [mem_filter, mem_sample, mem_filter, box, Fintype.mem_piFinset]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨fun i => mem_Icc.mp (hS (h.1 i)), h.2⟩, h.1⟩⟩
  rw [hset]
  have he : (((box n S).filter fun x => Primitive x q).card : ℝ) + bad.card = (S.card : ℝ)^n := by
    exact_mod_cast (card_filter_add_card_filter_not (s := box n S)
      (fun x => Primitive x q)).trans (card_box n S)
  linarith

/-- A multiplier of gcd at most the strip length supplies many primitive tuples. -/
theorem primitive_in_strip (hn : 2 ≤ n) (hlt : L < q) (hk : Nat.gcd t q ≤ L) :
    (L : ℝ)^n ≤ (2 : ℝ)^(n+2) *
      (((sample (Fin n) q).filter fun a => ∀ i, a i ∈ strip q t L).card : ℝ) := by
  have hq : 0 < q := by omega
  have hS : strip q t L ⊆ Icc 1 q := filter_subset _ _
  have hs := primitive_in_set hn hq _ hS (fun d hd => strip_dvd_le q t L d hlt hd)
  have hl : L ≤ 2 * (strip q t L).card := by
    rw [strip_card_full q t L hlt]
    have hg := Nat.gcd_pos_of_pos_right t hq
    have h₁ : 1 ≤ L / Nat.gcd t q := Nat.div_pos hk hg
    have h₂ := Nat.mul_le_mul_left (Nat.gcd t q) h₁
    have h₃ := Nat.mod_lt L hg
    have h₄ := Nat.div_add_mod L (Nat.gcd t q)
    omega
  have hl' : (L : ℝ) ≤ 2 * ((strip q t L).card : ℝ) := by exact_mod_cast hl
  apply (pow_le_pow_left₀ (by positivity) hl' n).trans
  rw [mul_pow, pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by norm_num; exact hs) (by positivity)

/-- Count all multiplier-tuple incidences, allowing a tuple to occur several times. -/
theorem many_in_strip (hn : 2 ≤ n) (hlt : L < q)
    (hmany : q ≤ 2 * ((range q).filter fun t => Nat.gcd t q ≤ L).card) :
    (q : ℝ) * (L : ℝ)^n ≤ (2 : ℝ)^(n+3) *
      (∑ a ∈ sample (Fin n) q, (((range q).filter fun t => ∀ i, a i ∈ strip q t L).card : ℝ)) := by
  let T := (range q).filter fun t => Nat.gcd t q ≤ L
  let S := sample (Fin n) q
  let count := fun t => ((S.filter fun a => ∀ i, a i ∈ strip q t L).card : ℝ)
  have hcount : (∑ t ∈ range q, count t) =
      ∑ a ∈ S, (((range q).filter fun t => ∀ i, a i ∈ strip q t L).card : ℝ) := by
    simp only [count, ← sum_boole]
    rw [sum_comm]
  have hT : (q : ℝ) ≤ 2 * T.card := by exact_mod_cast hmany
  have hrows : (T.card : ℝ) * (L : ℝ)^n ≤ (2 : ℝ)^(n+2) * ∑ t ∈ range q, count t := by
    calc
      _ = ∑ _ ∈ T, (L : ℝ)^n := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ T, (2 : ℝ)^(n+2) * count t := by
        apply sum_le_sum
        intro t ht
        exact primitive_in_strip hn hlt (mem_filter.mp ht).2
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
  rw [← hcount, show n + 3 = n + 2 + 1 by omega, pow_succ, mul_comm _ (2 : ℝ), mul_assoc]
  exact (mul_le_mul_of_nonneg_right hT (by positivity)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrows (by norm_num))

end GrossCrossings.Directional.FrobeniusStripSample
