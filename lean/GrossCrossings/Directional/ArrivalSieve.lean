import GrossCrossings.Directional.ArrivalBox
import GrossCrossings.Directional.ArrivalCRT
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose

/-!
# A finite, short-side upper-bound sieve in six coordinates

The moment bound is proved for every choice of local rules, once their
first two single-prime moments and their pointwise bounds are verified.
No distribution estimate for the incomplete box enters as a hypothesis.
-/
namespace GrossCrossings.Directional.Arrival
open Finset
noncomputable section

namespace Rule

def support (Q : ℕ) : Finset ℕ :=
  (Icc 1 Q).filter (fun d => Squarefree d ∧ d.Coprime 2)

theorem support_spec {d Q : ℕ} (hd : d ∈ support Q) :
    d ≤ Q ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, OddPrime p := by
  obtain ⟨h, hs, ho⟩ := mem_filter.mp hd
  refine ⟨(mem_Icc.mp h).2, hs, fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩⟩
  rintro rfl
  have he : 2 ∣ 1 := ho.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (dvd_refl 2)
  exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one he

def totalMass (T : Rule) (Q : ℕ) : ℝ :=
  ∑ d ∈ support Q, T.mass d.primeFactors

def amplifier (T : Rule) (Q : ℕ) (x : Fin 6 → ℕ) : ℝ :=
  ∑ d ∈ support Q, T.term d.primeFactors x

theorem pair {Q L : ℕ} {B : Fin 6 → ℕ} (T : Rule) (hL : 0 < L)
    (hB : ∀ i, L ≤ B i) (hQ : Q^2 ≤ L)
    {d e : ℕ} (hd : d ∈ support Q) (he : e ∈ support Q) :
    (∑ x ∈ box B, T.term d.primeFactors x * T.term e.primeFactors x) ≤
      (box B).card * ((if d = e then T.mass d.primeFactors else 0) +
        126 * (Q : ℝ)^2 / L) := by
  classical
  obtain ⟨hdq, hds, hdp⟩ := support_spec hd
  obtain ⟨heq, hes, hep⟩ := support_spec he
  let s := d.primeFactors ∪ e.primeFactors
  have hs (p) (hp : p ∈ s) : OddPrime p :=
    (mem_union.mp hp).elim (hdp p) (hep p)
  let : ∀ p : ↥(d.primeFactors ∪ e.primeFactors), NeZero p.val :=
    fun p => ⟨(hs p p.property).1.ne_zero⟩
  have hq : ∏ p ∈ s, p ≤ Q^2 := by
    have hpos : 1 ≤ ∏ p ∈ d.primeFactors ∩ e.primeFactors, p :=
      Finset.prod_pos fun p hp => (hdp p (mem_inter.mp hp).1).1.pos
    have hun := (prod_union_inter (s₁ := d.primeFactors) (s₂ := e.primeFactors)
      (f := fun p => p))
    rw [Nat.prod_primeFactors_of_squarefree hds, Nat.prod_primeFactors_of_squarefree hes] at hun
    rw [sq]
    exact (Nat.le_mul_of_pos_right _ hpos).trans (hun.le.trans (Nat.mul_le_mul hdq heq))
  choose t ht ht' using (fun z => crt_translate hs z)
  have hi : (d.primeFactors = e.primeFactors) ↔ d = e := by
    refine ⟨fun h => ?_, by rintro rfl; rfl⟩
    exact (Nat.prod_primeFactors_of_squarefree hds).symm.trans
      ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) h).trans
        (Nat.prod_primeFactors_of_squarefree hes))
  let a := if d = e then T.mass d.primeFactors else 0
  have ha : a ≤ 1 := by
    unfold a
    split
    · exact (T.mass_bounds hdp).2
    · exact zero_le_one
  have hmean (x : Fin 6 → ℕ) :
      ∑ z, T.shifted d.primeFactors e.primeFactors z x =
        (Fintype.card (Choices s) : ℝ) * a := by
    unfold a
    simpa only [hi] using T.orthogonal (d := d.primeFactors) (e := e.primeFactors) hs x
  have h := box_upper B (Q^2) t (fun z i => (ht z i).le.trans hq)
    (fun x => T.term d.primeFactors x * T.term e.primeFactors x)
    (T.shifted d.primeFactors e.primeFactors)
    (fun z => T.shifted_eq _ _ z (t z) (ht' z)) (T.shifted_nonneg hs) a hmean
  have ha' : 0 ≤ 1 + a := by
    unfold a
    split
    · exact add_nonneg zero_le_one (T.mass_bounds hdp).1
    · simp
  have hpad := mul_le_mul_of_nonneg_right (pad_six hL hB hQ) ha'
  rw [Nat.cast_pow] at hpad
  have hv := mul_nonneg (by positivity :
    0 ≤ 63 * ((box B).card : ℝ) * (Q:ℝ)^2 / L) (sub_nonneg.mpr ha)
  apply h.trans
  change _ ≤ (box B).card * (a + 126 * (Q:ℝ)^2 / L)
  simp only [div_eq_mul_inv] at hv hpad ⊢
  linarith only [hpad,hv]

/-- Only the diagonal carries a main term. The loss is explicit in the
cutoff and shortest side, uniformly over the six side lengths. -/
theorem secondMoment {Q L : ℕ} {B : Fin 6 → ℕ} (T : Rule) (hL : 0 < L)
    (hB : ∀ i, L ≤ B i) (hQ : Q^2 ≤ L) :
    (∑ x ∈ box B, T.amplifier Q x ^ 2) ≤
      (box B).card * (T.totalMass Q + 126 * (Q : ℝ)^4 / L) := by
  let D := support Q
  have hcard : D.card ≤ Q := by
    have hm := card_le_card (filter_subset (fun d : ℕ => Squarefree d ∧ d.Coprime 2) (Icc 1 Q))
    rw [Nat.card_Icc] at hm
    exact hm.trans (by omega)
  let loss := 126 * (Q : ℝ)^2 / L
  have h : (∑ x ∈ box B, T.amplifier Q x ^ 2) =
      ∑ d ∈ D, ∑ e ∈ D, ∑ x ∈ box B, T.term d.primeFactors x * T.term e.primeFactors x := by
    simp only [amplifier, sq, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [h]
  apply (sum_le_sum (s := D) (fun _ hd =>
    sum_le_sum (s := D) (fun _ he => T.pair hL hB hQ hd he))).trans
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
  have he :
      (∑ d ∈ D, ∑ e ∈ D, if d = e then T.mass d.primeFactors else 0) = T.totalMass Q := by
    apply sum_congr rfl
    intro d hd
    simp [hd]
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add_right
  have hc : (D.card : ℝ) ≤ Q := by exact_mod_cast hcard
  calc
    _ ≤ (Q : ℝ) * (Q * loss) := by unfold loss; gcongr
    _ = _ := by unfold loss; ring

/-- An admissible point has amplifier equal to the entire mass. -/
theorem survivor {Q : ℕ} (T : Rule) (x : Fin 6 → ℕ)
    (hx : ∀ p, OddPrime p → p ≤ Q → T.w p (fun i => (x i : ZMod p)) = T.r p) :
    T.amplifier Q x = T.totalMass Q := by
  apply sum_congr rfl
  intro d hd
  obtain ⟨hdq, hs, hp⟩ := support_spec hd
  apply prod_congr rfl
  intro p h
  exact hx p (hp p h) ((Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero)
    (Nat.dvd_of_mem_primeFactors h)).trans hdq)

/-- The finite upper bound before division by the square of the mass. -/
theorem sieve_sq {Q L : ℕ} {B : Fin 6 → ℕ} (T : Rule) (hL : 0 < L)
    (hB : ∀ i, L ≤ B i) (hQ : Q^2 ≤ L)
    {A : Finset (Fin 6 → ℕ)} (ha : A ⊆ box B)
    (hx : ∀ x ∈ A, ∀ p, OddPrime p → p ≤ Q →
      T.w p (fun i => (x i : ZMod p)) = T.r p) :
    (A.card : ℝ) * T.totalMass Q ^ 2 ≤
      (box B).card * (T.totalMass Q + 126 * (Q : ℝ)^4 / L) := by
  calc
    _ = ∑ x ∈ A, T.amplifier Q x ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun x h => by rw [T.survivor x (hx x h)]
    _ ≤ ∑ x ∈ box B, T.amplifier Q x ^ 2 :=
      sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => sq_nonneg _
    _ ≤ _ := T.secondMoment hL hB hQ

end Rule
end
end GrossCrossings.Directional.Arrival
