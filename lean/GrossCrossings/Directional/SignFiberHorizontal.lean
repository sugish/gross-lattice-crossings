import GrossCrossings.Directional.SignFiberAgreement
import GrossCrossings.Directional.SignFiberCollision
import GrossCrossings.Directional.SignQuadruples

/-!
# Horizontal concentration from local hit estimates

A sample fixes the entire set of successful sign rows. Average over the
sample and independently chosen rows in either order. For the second
moment only the pairs with many agreements and many disagreements need
a local estimate. The exceptional pairs and the loss from requiring
distinct successes are bounded here. The one-row and two-block arc
discrepancies themselves are analytic inputs.
-/

namespace GrossCrossings.Directional.SignFiberHorizontal

open Finset SignFiberAgreement
noncomputable section

variable {Ω A : Type*} [Fintype A] [DecidableEq A]

/-- Average the fraction of successful labels, charging the exceptional
labels only their relative number. -/
private theorem average [Nonempty A] (s : Finset Ω) (p : Ω → ℝ)
    (H : Ω → Finset A) (B : Finset A)
    (hp : ∀ u ∈ s, 0 ≤ p u) (hs : ∑ u ∈ s, p u = 1)
    {t ε : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (he : 0 ≤ ε)
    (hgood : ∀ a ∉ B, |(∑ u ∈ s, if a ∈ H u then p u else 0) - t| ≤ ε) :
    |(∑ u ∈ s, p u * ((H u).card / (Fintype.card A : ℝ))) - t| ≤
      ε + B.card / (Fintype.card A : ℝ) := by
  let f (a : A) := ∑ u ∈ s, if a ∈ H u then p u else 0
  have hD : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ a, f a = ∑ u ∈ s, p u * (H u).card := by
    unfold f
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  have hbound (a : A) : |f a - t| ≤ ε + (if a ∈ B then 1 else 0) := by
    by_cases ha : a ∈ B
    · have h0 : 0 ≤ f a :=
        sum_nonneg fun u hu => by split <;> first | exact hp u hu | exact le_rfl
      have h1 : f a ≤ 1 := by
        rw [← hs]
        exact sum_le_sum fun u hu => by split <;> first | exact hp u hu | exact le_rfl
      rw [if_pos ha, abs_le]
      constructor <;> linarith
    · rw [if_neg ha, add_zero]
      exact hgood a ha
  calc
    _ = |∑ a, (f a - t)| / (Fintype.card A : ℝ) := by
      simp only [← mul_div_assoc, ← sum_div, sum_sub_distrib, hsum, sum_const, card_univ,
        nsmul_eq_mul]
      rw [← abs_of_pos hD, ← abs_div, abs_of_pos hD, sub_div, mul_div_cancel_left₀ _ hD.ne']
    _ ≤ (∑ a, (ε + if a ∈ B then (1 : ℝ) else 0)) / Fintype.card A :=
      div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun a _ => hbound a)) hD.le
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_filter,
        filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one, add_div,
        mul_div_cancel_left₀ _ hD.ne']

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local estimates needed for a horizontal test. The second one is only
required when both blocks are strictly larger than a quarter. -/
structure Local (s : Finset Ω) (p : Ω → ℝ) (H : Ω → Finset (ι → Bool)) (ℓ ε₁ ε₂ : ℝ) : Prop where
  single : ∀ a, |(∑ u ∈ s, if a ∈ H u then p u else 0) - ℓ| ≤ ε₁
  joint : ∀ a b, Fintype.card ι / 4 < (agreement a b).card →
    Fintype.card ι / 4 < (agreement a b)ᶜ.card →
    |(∑ u ∈ s, if a ∈ H u ∧ b ∈ H u then p u else 0) - ℓ ^ 2| ≤ ε₂

variable {s : Finset Ω} {p : Ω → ℝ} {H : Ω → Finset (ι → Bool)} {ℓ ε₁ ε₂ : ℝ}

/-- The absolute first and second moment errors for the success fraction. -/
theorem moments (hp : ∀ u ∈ s, 0 ≤ p u) (hs : ∑ u ∈ s, p u = 1)
    (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1) (he : 0 ≤ ε₂) (h : Local s p H ℓ ε₁ ε₂) :
    |(∑ u ∈ s, p u * ((H u).card / (2 : ℝ) ^ Fintype.card ι)) - ℓ| ≤ ε₁ ∧
    |(∑ u ∈ s, p u * ((H u).card / (2 : ℝ) ^ Fintype.card ι) ^ 2) - ℓ ^ 2| ≤
      ε₂ + 2 * (8/9 : ℝ) ^ Fintype.card ι := by
  constructor
  · have he₁ : 0 ≤ ε₁ := (abs_nonneg _).trans (h.single (fun _ => true))
    simpa only [card_empty, Nat.cast_zero, zero_div, add_zero, Fintype.card_fun,
      Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] using
      average s p H ∅ hp hs hℓ hℓ' he₁ (fun a _ => h.single a)
  · let B := univ.filter fun z : (ι → Bool) × (ι → Bool) =>
      (agreement z.1 z.2).card ≤ Fintype.card ι / 4 ∨
      Fintype.card ι - (agreement z.1 z.2).card ≤ Fintype.card ι / 4
    have hgood (z : (ι → Bool) × (ι → Bool)) (hz : z ∉ B) :
        |(∑ u ∈ s, if z ∈ H u ×ˢ H u then p u else 0) - ℓ ^ 2| ≤ ε₂ := by
      simp only [B, mem_filter, mem_univ, true_and, not_or, not_le] at hz
      simpa only [mem_product] using h.joint z.1 z.2 hz.1 (by rw [card_compl]; exact hz.2)
    have hpair := average s p (fun u => H u ×ˢ H u) B hp hs (sq_nonneg ℓ)
      (pow_le_one₀ hℓ hℓ') he hgood
    have ht := hpair.trans (add_le_add le_rfl (pair_tail ι))
    simpa only [card_product, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sq, mul_div_mul_comm] using ht

/-- The normalized number of ordered distinct choices is close to the
r-th power of the arc length, even if fewer than r labels pass. -/
theorem distinct (hp : ∀ u ∈ s, 0 ≤ p u) (hs : ∑ u ∈ s, p u = 1)
    (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1) (he : 0 ≤ ε₂) (h : Local s p H ℓ ε₁ ε₂) (r : ℕ) :
    |(∑ u ∈ s, p u * (((H u).card.descFactorial r : ℝ) /
      ((2 : ℝ) ^ Fintype.card ι) ^ r)) - ℓ ^ r| ≤
      (r : ℝ) * ((r : ℝ) - 1) / (2 * 2 ^ Fintype.card ι) +
      (r : ℝ) * Real.sqrt (ε₂ + 2 * (8/9 : ℝ) ^ Fintype.card ι + 2 * ℓ * ε₁) := by
  obtain ⟨hm₁, hm₂⟩ := moments hp hs hℓ hℓ' he h
  have hd : 0 < 2 ^ Fintype.card ι := by positivity
  have hu (u : Ω) (_hu : u ∈ s) : (H u).card ≤ 2 ^ Fintype.card ι := by
    simpa only [Fintype.card_fun, Fintype.card_bool] using card_le_univ (H u)
  have hd' := SignFiberCollision.mean_distinct s p (fun u => (H u).card) hd hu hp hs
    (ε₁ := ε₁) (ε₂ := ε₂ + 2 * (8/9 : ℝ) ^ Fintype.card ι) hℓ hℓ'
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hd'
  exact hd' (by linarith only [(abs_le.mp hm₁).1]) (by linarith only [(abs_le.mp hm₂).2]) r

section Split

open SignQuadruples

variable {G : Type*} [AddCommGroup G]

/-- Contribution of a block of coordinates, with the first row's signs. -/
def block (x : ι → G) (a : ι → Bool) (J : Finset ι) : G :=
  ∑ i ∈ J, sign (a i) • x i

/-- The two sums are U + V and U - V, even for a group with two-torsion. -/
theorem split_rows (x : ι → G) (a b : ι → Bool) :
    let U := block x a (agreement a b)
    let V := block x a (agreement a b)ᶜ
    block x a univ = U + V ∧ block x b univ = U - V := by
  dsimp only [block]
  constructor
  · exact (sum_add_sum_compl (agreement a b) (fun i => sign (a i) • x i)).symm
  · rw [← sum_add_sum_compl (agreement a b) (fun i => sign (b i) • x i),
      sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      rw [(mem_filter.mp hi).2]
    · refine sum_congr rfl fun i hi => ?_
      have hne : a i ≠ b i := by simpa [agreement] using hi
      have he : sign (b i) = -sign (a i) := by
        cases ha : a i <;> cases hb : b i <;> simp_all [sign]
      rw [he, neg_smul]

/-- Successful rows for a fixed test of the signed sum. In the horizontal
application P is membership in a translated arc of the unit circle. -/
def passing (x : Ω → ι → G) (P : G → Prop) [DecidablePred P] (u : Ω) :
    Finset (ι → Bool) :=
  univ.filter fun a => P (block (x u) a univ)

/-- Only a single sign row and a subset of indices enter the local tests.
The subsets in the second test represent the agreement blocks. -/
theorem local_of_blocks (x : Ω → ι → G) (P : G → Prop) [DecidablePred P]
    (h₁ : ∀ a, |(∑ u ∈ s, if P (block (x u) a univ) then p u else 0) - ℓ| ≤ ε₁)
    (h₂ : ∀ (a : ι → Bool) (J : Finset ι), Fintype.card ι / 4 < J.card →
      Fintype.card ι / 4 < Jᶜ.card →
      |(∑ u ∈ s, if P (block (x u) a J + block (x u) a Jᶜ) ∧
        P (block (x u) a J - block (x u) a Jᶜ) then p u else 0) - ℓ ^ 2| ≤ ε₂) :
    Local s p (passing x P) ℓ ε₁ ε₂ := by
  constructor
  · intro a
    simpa only [passing, mem_filter, mem_univ, true_and] using h₁ a
  · intro a b ha hb
    have hmem (u : Ω) :
        a ∈ passing x P u ∧ b ∈ passing x P u ↔
        P (block (x u) a (agreement a b) + block (x u) a (agreement a b)ᶜ) ∧
        P (block (x u) a (agreement a b) - block (x u) a (agreement a b)ᶜ) := by
      simp only [passing, mem_filter, mem_univ, true_and, (split_rows (x u) a b).1,
        (split_rows (x u) a b).2]
    simp only [hmem]
    exact h₂ a (agreement a b) ha hb

end Split

end
end GrossCrossings.Directional.SignFiberHorizontal
