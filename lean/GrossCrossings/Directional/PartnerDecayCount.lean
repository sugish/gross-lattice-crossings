import GrossCrossings.Directional.PartnerDecaySchwartz

/-!
# Uniform arithmetic cost for all dyadic partner shells

Removing one prime factor loses at most a factor two in the divisor
count. Thus the largest divisor count up to 2N is at most twice the
largest up to N. This controls every shell by the initial one without
assuming an asymptotic divisor bound.
-/

namespace GrossCrossings.Directional.PartnerDecay
open Finset PartnerFibre
open scoped ContDiff

/-- Each divisor of p*m divides m or is p times a divisor of m. -/
theorem prime_step (p m : ℕ) (hp : p.Prime) :
    (p*m).divisors.card ≤ 2*m.divisors.card := by
  have hs : (p*m).divisors ⊆ m.divisors ∪ m.divisors.image (fun d => p*d) := by
    intro d hd
    obtain ⟨⟨u,hu⟩,hne⟩ := Nat.mem_divisors.mp hd
    have hm : m ≠ 0 := right_ne_zero_of_mul hne
    have hdiv : p ∣ d*u := by
      rw [← hu]
      exact dvd_mul_right _ _
    apply mem_union.mpr
    rcases hp.dvd_mul.mp hdiv with ⟨v,hv⟩ | ⟨v,hv⟩
    · right
      rw [hv, mul_assoc] at hu
      have he := Nat.eq_of_mul_eq_mul_left hp.pos hu
      exact mem_image.mpr ⟨v, Nat.mem_divisors.mpr ⟨⟨u,he⟩,hm⟩,hv.symm⟩
    · left
      rw [hv, mul_left_comm d p] at hu
      have he := Nat.eq_of_mul_eq_mul_left hp.pos hu
      exact Nat.mem_divisors.mpr ⟨⟨v,he⟩,hm⟩
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))

def peak (N : ℕ) : ℕ := (Icc 1 N).sup fun n => n.divisors.card

theorem peak_twice (N : ℕ) : peak (2*N) ≤ 2*peak N := by
  refine Finset.sup_le fun n hn => ?_
  obtain ⟨hpos,hle⟩ := mem_Icc.mp hn
  by_cases small : n ≤ N
  · have he : n.divisors.card ≤ peak N :=
      le_sup (f := fun r : ℕ => r.divisors.card) (mem_Icc.mpr ⟨hpos,small⟩)
    omega
  obtain ⟨p,hp,m,hm⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hmpos : 1 ≤ m := by
    by_contra! h
    rw [show m = 0 by omega, mul_zero] at hm
    omega
  have hmle : m ≤ N := by
    have h := Nat.mul_le_mul_right m hp.two_le
    omega
  rw [hm]
  apply (prime_step p m hp).trans
  exact Nat.mul_le_mul_left _ (le_sup (f := fun r : ℕ => r.divisors.card)
    (mem_Icc.mpr ⟨hmpos,hmle⟩))

theorem bound_twice {D : ℕ} (hd : 0 < D) (T B : ℕ) :
    bound D (2*T) B ≤ 4 * bound D T B := by
  have h : 2*(T*B)/D + 1 ≤ 2*(T*B/D+1) := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [mul_assoc, add_mul, one_mul, mul_comm (T*B/D) D]
    have h₁ := Nat.mod_lt (T*B) hd
    have h₂ := Nat.mod_add_div (T*B) D
    omega
  unfold bound
  rw [mul_assoc 2 T B]
  calc
    _ ≤ 4 * ((2*(T*B/D+1)) * (2 * peak (T*B))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h (peak_twice _))
    _ = _ := by unfold peak; ring

theorem bound_scale {D : ℕ} (hd : 0 < D) (T B k : ℕ) :
    bound D (2^k*T) B ≤ 4^k * bound D T B := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ' 4, mul_assoc 2, mul_assoc 4]
    exact (bound_twice hd _ B).trans (Nat.mul_le_mul_left 4 ih)

/-- Excluding zero leaves at most 2T integer modes. -/
theorem shell_card {T : ℕ} (L : Finset ℤ) (ht : ∀ t ∈ L, t.natAbs ≤ T) :
    (L.erase 0).card ≤ 2*T := by
  have hsub : L.erase 0 ⊆ (Icc (-(T:ℤ)) T).erase 0 := by
    intro t h
    obtain ⟨hne, hmem⟩ := mem_erase.mp h
    have h₁ := ht t hmem
    exact mem_erase.mpr ⟨hne, mem_Icc.mpr (by omega)⟩
  apply (card_le_card hsub).trans
  rw [card_erase_of_mem (mem_Icc.mpr (by omega)), Int.card_Icc]
  omega

/-- An 8^k cost is already enough. The larger 16^k envelope matches
the geometric majorant in `series`. -/
theorem shell_cost {D : ℕ} (hd : 0 < D) (T B k : ℕ) (L : Finset ℤ)
    (ht : ∀ t∈L, t.natAbs ≤ 2^k*T) :
    (bound D (2^k*T) B : ℝ) * ((L.erase 0).card : ℝ) ≤
      ((bound D T B * (2*T) : ℕ) : ℝ) * 16^k := by
  have hi : bound D (2^k*T) B * (L.erase 0).card ≤ bound D T B * (2*T) * 16^k := by
    calc
      _ ≤ (4^k * bound D T B) * (2*(2^k*T)) :=
        Nat.mul_le_mul (bound_scale hd T B k) (shell_card L ht)
      _ = bound D T B * (2*T) * 8^k := by
        rw [show (8:ℕ)^k = 4^k*2^k by rw [← mul_pow]; rfl]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : (8:ℕ) ≤ 16) _)
  exact_mod_cast hi

/-- Summation over all shells with no separate assumption on the growth
of the arithmetic fibres. The constant C depends only on the test function. -/
theorem series_count {ψ : ℝ → ℝ} (hc : HasCompactSupport ψ) (hs : ContDiff ℝ ∞ ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : ℕ} [NeZero D] (S : Finset ℕ) (L : ℕ → Finset ℤ) (b : ℕ)
      (δ : ℝ) (m : ℕ → ℕ) (T B : ℕ), 1 < D →
      (∀ k, ∀ t ∈ L k, t.natAbs ≤ 2^k*T) → (∀ E ∈ S, ((E : ℤ)-D).natAbs ≤ B) →
      (∀ k, ∀ t ∈ L k, t ≠ 0 → (2 : ℝ)^k ≤ 2 * (1 + |δ*t/b|)) →
      let a := fun k => Real.sqrt (energy D S (L k) b δ ψ m)
      Summable a ∧ ∑' k, a k ≤
        2 * Real.sqrt (((bound D T B * (2*T) : ℕ) : ℝ) *
          ((δ/b)^2 * C^2 * ∑ E ∈ S with b ∣ E, (m E : ℝ)^2)) := by
  obtain ⟨C,hC,h⟩ := series hc hs
  refine ⟨C,hC,?_⟩
  intro D _ S L b δ m T B hd ht he hband
  exact h S L b δ m (fun k => 2^k*T) B _ hd (Nat.cast_nonneg _) ht he hband
    (fun k => shell_cost (show 0<D by omega) T B k (L k) (ht k))

end GrossCrossings.Directional.PartnerDecay
