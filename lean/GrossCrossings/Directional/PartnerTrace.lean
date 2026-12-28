import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trace fibres of a fixed binary determinant and a fourth-moment bound
-/

namespace GrossCrossings.Directional.PartnerTrace
open Finset

abbrev Block := ℤ × ℤ × ℤ

def minor (p : Block) := p.1*p.2.1-p.2.2^2

def encode (p : Block) : Block := (p.1+p.2.1,p.1-p.2.1,2*p.2.2)

theorem encode_injective : Function.Injective encode := by
  rintro ⟨a,b,u⟩ ⟨a',b',u'⟩ h
  simp only [encode,Prod.mk.injEq] at h ⊢
  omega

/-- This finite box captures all ordered signed representations, including
the single pair for zero and the empty set for a negative integer. -/
def reps (n : ℤ) : Finset (ℤ × ℤ) :=
  (Icc (-n) n ×ˢ Icc (-n) n).filter (fun v => v.1^2+v.2^2=n)

private theorem square_bounds (x : ℤ) : -x^2 ≤ x ∧ x ≤ x^2 := by
  rcases show x ≤ -1 ∨ x = 0 ∨ 1 ≤ x by omega with h|h|h
  · constructor <;> nlinarith
  · simp [h]
  · constructor <;> nlinarith

theorem mem_reps {v : ℤ × ℤ} {n : ℤ} :
    v ∈ reps n ↔ v.1^2+v.2^2=n := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  have hx := square_bounds v.1
  have hy := square_bounds v.2
  have h₁ := sq_nonneg v.1
  have h₂ := sq_nonneg v.2
  rw [mem_product,mem_Icc,mem_Icc]
  omega

theorem identity (p : Block) :
    (encode p).2.1^2 + (encode p).2.2^2 = (encode p).1^2-4*minor p := by
  unfold encode minor
  ring

theorem trace_sum (s : Finset Block) (T : Finset ℤ) {D : ℤ}
    (hD : ∀ p ∈ s, minor p = D) (hT : ∀ p ∈ s, p.1+p.2.1 ∈ T) :
    s.card ≤ ∑ t ∈ T, (reps (t^2-4*D)).card := by
  let F (t : ℤ) := ({t} : Finset ℤ) ×ˢ reps (t^2-4*D)
  calc
    _ ≤ (T.biUnion F).card := by
      apply card_le_card_of_injOn encode _ encode_injective.injOn
      intro p hp
      refine mem_biUnion.mpr ⟨(encode p).1,hT p hp,
        mem_product.mpr ⟨mem_singleton_self _,mem_reps.mpr ?_⟩⟩
      rw [identity,hD p hp]
    _ ≤ ∑ t ∈ T, (F t).card := card_biUnion_le
    _ = _ := by simp only [F,card_product,card_singleton,one_mul]

theorem trace_bound (s : Finset Block) (T : Finset ℤ) {D : ℤ} {A : ℕ}
    (hD : ∀ p ∈ s, minor p = D) (hT : ∀ p ∈ s, p.1+p.2.1 ∈ T)
    (hA : ∀ t ∈ T, (reps (t^2-4*D)).card ≤ A) : s.card ≤ T.card*A := by
  apply (trace_sum s T hD hT).trans
  calc
    _ ≤ ∑ _t ∈ T, A := sum_le_sum hA
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]

theorem trace_max (s : Finset Block) (T : Finset ℤ) {D : ℤ}
    (hD : ∀ p ∈ s, minor p = D) (hT : ∀ p ∈ s, p.1+p.2.1 ∈ T) :
    s.card ≤ T.card*T.sup (fun t => (reps (t^2-4*D)).card) :=
  trace_bound s T hD hT
    (fun _ ht => le_sup (f := fun t : ℤ => (reps (t^2-4*D)).card) ht)

theorem fourth_point {m r H off : ℕ} (hm : m ≤ H) (he : m^2 ≤ r*m+off) :
    m^4 ≤ (2*r)^3*m + 2*H^2*off := by
  by_cases h : m ≤ 2*r
  · have h₁ := Nat.mul_le_mul_right m (Nat.pow_le_pow_left h 3)
    linarith only [h₁,Nat.zero_le (2*H^2*off)]
  · have h₂ : m^2 ≤ 2*off := by
      linarith only [he,Nat.mul_le_mul_right m (le_of_not_ge h)]
    have h₃ := Nat.mul_le_mul (Nat.pow_le_pow_left hm 2) h₂
    linarith only [h₃,Nat.zero_le ((2*r)^3*m)]

theorem fourth_sum {ι : Type*} (s : Finset ι) (m off : ι → ℕ) {r H : ℕ}
    (hm : ∀ i ∈ s, m i ≤ H) (he : ∀ i ∈ s, (m i)^2 ≤ r*m i+off i) :
    ∑ i ∈ s, (m i)^4 ≤ (2*r)^3*(∑ i ∈ s, m i) + 2*H^2*(∑ i ∈ s, off i) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum (fun i hi => fourth_point (hm i hi) (he i hi))

end GrossCrossings.Directional.PartnerTrace
