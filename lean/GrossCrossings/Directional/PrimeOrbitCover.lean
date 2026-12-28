import GrossCrossings.Directional.PrimeOrbitParity
import GrossCrossings.Directional.ReturnVolume

/-! # From successful primes to four counts in any finite outer cover

A cover only needs to contain the odd-first matrices. No permutation
symmetry of the cover is needed. The determinant determines the prime.
-/
namespace GrossCrossings.Directional.PrimeOrbit

open CubicBox

noncomputable section

def weight (M : ZMat) : ℝ := (twice M : ℝ) / 2

theorem weight_nonneg (M : ZMat) : 0 ≤ weight M :=
  div_nonneg (by exact_mod_cast twice_nonneg M) (by norm_num)

theorem weight_eq (M : ZMat) :
    weight M = if bit M 0 1 then ReturnVolume.weight (bit M 0 2) (bit M 1 2) else 0 := by
  unfold weight twice
  cases bit M 0 1
  · simp [ReturnArithmetic.parityWeight]
  · rfl

variable {p : ℕ} {h : ℝ}

/-- One successful prime contributes weight at least 24 even when
only the matrices with M(0,1) odd have been put in the cover. -/
theorem one_prime (hp : p.Prime) (hp' : 64 ≤ p) (h0 : 0 ≤ h)
    (h1 : 4*h ≤ 1) (hg : ShortGross h p)
    (T : Finset ZMat) (hc : ∀ A, Window h p A → bit A 0 1 = true → A ∈ T) :
    24 ≤ ∑ A ∈ T, if A.det = 2*(p:ℤ) then weight A else 0 := by
  obtain ⟨M,w⟩ := of_shortGross hp.pos h0 h1 hg
  have hsum : ∑ A ∈ copies M, weight A = 24 := by
    unfold weight
    rw [← Finset.sum_div, ← Int.cast_sum, copies_total w hp hp' h0 h1]
    norm_num
  let S := (copies M).filter (fun A => bit A 0 1 = true)
  have hs : S ⊆ T := by
    intro A ha
    obtain ⟨hA,hodd⟩ := Finset.mem_filter.mp ha
    exact hc _ (copies_mem w hA) hodd
  calc
    (24:ℝ) = ∑ A ∈ S, if A.det = 2*(p:ℤ) then weight A else 0 := by
      rw [← hsum,show S = _ from rfl,Finset.sum_filter]
      refine Finset.sum_congr rfl fun A ha => ?_
      rw [if_pos (copies_mem w ha).det, weight_eq]
      cases bit A 0 1 <;> simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs fun A _ _ => by
      split <;> first | exact weight_nonneg A | exact le_rfl

private theorem unique_prime (P : Finset ℕ) (A : ZMat) :
    (∑ p ∈ P, if A.det = 2*(p:ℤ) then weight A else 0) ≤ weight A := by
  by_cases he : ∃ p ∈ P, A.det = 2*(p:ℤ)
  · obtain ⟨p,hp,he⟩ := he
    rw [Finset.sum_eq_single_of_mem p hp, if_pos he]
    intro q _ hq
    exact if_neg (by omega)
  rw [Finset.sum_eq_zero]
  · exact weight_nonneg A
  exact fun p hp => if_neg fun e => he ⟨p,hp,e⟩

def parityClass (T : Finset ZMat) (x y : Bool) : Finset ZMat :=
  T.filter (fun M => bit M 0 1 = true ∧ bit M 0 2 = x ∧ bit M 1 2 = y)

theorem sum_weight (T : Finset ZMat) :
    ∑ A ∈ T, weight A =
      ∑ x : Bool, ∑ y : Bool, ReturnVolume.weight x y * ((parityClass T x y).card : ℝ) := by
  have hw (A : ZMat) :
      weight A = ∑ x : Bool, ∑ y : Bool,
        if bit A 0 1 = true ∧ bit A 0 2 = x ∧ bit A 1 2 = y
        then ReturnVolume.weight x y else 0 := by
    rw [weight_eq]
    cases bit A 0 1 <;> cases bit A 0 2 <;> cases bit A 1 2 <;> simp
  simp_rw [hw]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

variable {P : Finset ℕ} {H : ℕ → ℝ}

/-- Success is defined by an actual short Gross triple, and the radius
may vary with the prime. Each forced orbit is counted only once. -/
theorem prime_bound (hp : ∀ p ∈ P, Nat.Prime p ∧ 64 ≤ p)
    (hh : ∀ p ∈ P, 0 ≤ H p ∧ 4*H p ≤ 1) (hg : ∀ p ∈ P, ShortGross (H p) p)
    (T : Finset ZMat)
    (hc : ∀ p ∈ P, ∀ A, Window (H p) p A → bit A 0 1 = true → A ∈ T) :
    24*(P.card : ℝ) ≤
      ∑ x : Bool, ∑ y : Bool, ReturnVolume.weight x y * ((parityClass T x y).card : ℝ) := by
  rw [← sum_weight]
  calc
    _ = ∑ _p ∈ P, (24:ℝ) := by simp [mul_comm]
    _ ≤ ∑ p ∈ P, ∑ A ∈ T, if A.det = 2*(p:ℤ) then weight A else 0 :=
      Finset.sum_le_sum fun p h => one_prime (hp p h).1 (hp p h).2 (hh p h).1 (hh p h).2
        (hg p h) T (hc p h)
    _ = _ := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun A _ => unique_prime P A

/-- A common bound for the four parity classes costs a factor seven. -/
theorem uniform_bound (hp : ∀ p ∈ P, Nat.Prime p ∧ 64 ≤ p)
    (hh : ∀ p ∈ P, 0 ≤ H p ∧ 4*H p ≤ 1) (hg : ∀ p ∈ P, ShortGross (H p) p)
    (T : Finset ZMat)
    (hc : ∀ p ∈ P, ∀ A, Window (H p) p A → bit A 0 1 = true → A ∈ T)
    {B : ℝ} (hb : ∀ x y, ((parityClass T x y).card : ℝ) ≤ B) :
    (P.card : ℝ) ≤ 7*B/24 := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 24)).mpr
  rw [mul_comm (P.card : ℝ)]
  refine (prime_bound hp hh hg T hc).trans ?_
  rw [← ReturnVolume.weight_total,Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hb x y) ?_
  rw [ReturnVolume.weight_formula]
  positivity

end
end GrossCrossings.Directional.PrimeOrbit
