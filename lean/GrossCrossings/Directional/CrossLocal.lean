import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset

namespace GrossCrossings.Directional.CrossLocal

/-!
Finite counting and arithmetic for a local box of the original rows.
The label of a support point is its input j and small tile. The analytic
estimates for the number of available shifts are separate.
-/

/-- Ordered distinct points in the same fibre. -/
def pairs {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α)
    (label : α → β) : Finset (α × α) :=
  (S ×ˢ S).filter fun p => label p.1 = label p.2 ∧ p.1 ≠ p.2

/-- The off-diagonal count including its exact diagonal correction. -/
theorem local_pair_lower {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (B : Finset β) (label : α → β)
    (h : ∀ a ∈ S, label a ∈ B) :
    S.card ^ 2 ≤ B.card * ((pairs S label).card + S.card) := by
  let T := (S ×ˢ S).filter fun p => label p.1 = label p.2
  let f := fun b => (S.filter fun a => label a = b).card
  have hmap : Set.MapsTo label S B := fun a ha => h a ha
  have hmap' : Set.MapsTo (fun p : α × α => label p.1) T B := by
    intro p hp
    exact h _ (mem_product.mp (mem_filter.mp hp).1).1
  have hf : S.card = ∑ b ∈ B, f b := card_eq_sum_card_fiberwise hmap
  have ht : T.card = ∑ b ∈ B, f b ^ 2 := by
    rw [card_eq_sum_card_fiberwise hmap']
    refine sum_congr rfl ?_
    intro b _
    dsimp only [f]
    rw [sq, ← card_product]
    apply congrArg Finset.card
    ext ⟨a,c⟩
    simp only [T, mem_filter, mem_product]
    exact ⟨fun ⟨⟨⟨ha,hc⟩,he⟩,hb⟩ => ⟨⟨ha,hb⟩,hc,he.symm.trans hb⟩,
           fun ⟨⟨ha,hb⟩,hc,hd⟩ => ⟨⟨⟨ha,hc⟩,hb.trans hd.symm⟩,hb⟩⟩
  have hd : T.filter (fun p => p.1 = p.2) = S.diag := by
    ext ⟨a,b⟩
    simp only [T, mem_filter, mem_product, mem_diag]
    constructor
    · exact fun ⟨⟨⟨ha,_⟩,_⟩,he⟩ => ⟨ha,he⟩
    · rintro ⟨ha,rfl⟩
      exact ⟨⟨⟨ha,ha⟩,rfl⟩,rfl⟩
  have ho : T.filter (fun p => ¬ p.1 = p.2) = pairs S label := by
    ext p
    simp only [T, pairs, mem_filter, and_assoc, ne_eq]
  have ht' := T.card_filter_add_card_filter_not (fun p => p.1 = p.2)
  rw [hd,ho,diag_card,add_comm,ht] at ht'
  rw [ht',hf]
  simpa using sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℕ)) f

/-- At a rational centre the product is fixed by the two integer labels. -/
theorem centre_product {m u v j a b k q : ℤ}
    (he : m * (u*v + 4*j^2) - q*(a*v + b*u) = k*q) :
    (m*u-a*q)*(m*v-b*q) = m*k*q - 4*m^2*j^2 + a*b*q^2 := by
  linarith only [congrArg (fun z : ℤ => m*z) he]

theorem centre_nonzero {m u q a : ℤ} (hm : 0 < m) (hmq : m < q)
    (hu : IsCoprime q u) : m*u-a*q ≠ 0 := by
  intro he
  have hd : q ∣ m*u := ⟨a, by linarith only [he]⟩
  exact (not_le_of_gt hmq) (Int.le_of_dvd hm (hu.dvd_of_dvd_mul_right hd))

/-- The shift between two points of one fibre lies on a line. -/
theorem shift_line {u v h z j q : ℤ} (p : q ∣ u*v+4*j^2)
    (p' : q ∣ (u+h)*(v+z)+4*j^2) :
    ∃ e : ℤ, z*u+h*v+h*z=e*q := by
  obtain ⟨e, he⟩ := dvd_sub p' p
  exact ⟨e, by linarith only [he]⟩

theorem direction_quadratic {u v h z k j q : ℤ}
    (p : q ∣ (u+h*k)*(v-z*k)+4*j^2) :
    q ∣ (2*j)^2 - (h*z*k^2+(u*z-v*h)*k-u*v) := by
  convert p using 1
  ring

/-- Restrict to k = k₀ + dn, subtract the linear multiple bqn and
allow an arbitrary remaining integral lift e. -/
theorem lifted_quadratic {A B C d b q k₀ n j e : ℤ}
    (he : (2*j)^2 = A*(k₀+d*n)^2+B*(k₀+d*n)+C-q*(b*n+e)) :
    (2*j)^2 = A*d^2*n^2 + (2*A*k₀*d+(B*d-b*q))*n + (A*k₀^2+B*k₀+C-q*e) := by
  rw [he]
  ring

/-- The transformed norm cannot vanish for a nonsquare direction. -/
theorem pell_lift {A d B C n j : ℤ}
    (ha : ∀ a : ℤ, A ≠ a^2) (hd : d ≠ 0) (hj : j ≠ 0)
    (h : (2*j)^2 = A*d^2*n^2+B*n+C) :
    (2*A*d^2*n+B)^2 - A*(4*d*j)^2 = B^2-4*A*d^2*C ∧
      B^2-4*A*d^2*C ≠ 0 := by
  let s := 2*A*d^2*n+B
  let t := 4*d*j
  have htn : t ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hd) hj
  have he : s^2 - A*t^2 = B^2-4*A*d^2*C := by
    dsimp only [s,t]
    linarith only [congrArg (fun z : ℤ => 4*A*d^2*z) h]
  refine ⟨he, ?_⟩
  intro hz
  have hs := sub_eq_zero.mp (he.trans hz)
  have hdv : t^2 ∣ s^2 := ⟨A, by rw [hs,mul_comm]⟩
  obtain ⟨a,ha'⟩ :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : (2:ℕ) ≠ 0)).mp hdv
  apply ha a
  apply mul_right_cancel₀ (pow_ne_zero 2 htn)
  rw [← hs, ha']
  ring

/-- Two primitive solutions with the same slope modulo their common
nonzero norm yield an integral quotient of norm one. -/
theorem pell_quotient {A s t x y N : ℤ} (hn : N ≠ 0)
    (hs : s^2-A*t^2=N) (hx : x^2-A*y^2=N)
    (ht : IsCoprime N t) (hr : N ∣ t*x-s*y) :
    ∃ a b : ℤ, s*x-A*t*y=N*a ∧ t*x-s*y=N*b ∧ a^2-A*b^2=1 := by
  obtain ⟨b,hb⟩ := hr
  have hdiv : N ∣ t*(s*x-A*t*y) := by
    refine ⟨s*b+y, ?_⟩
    linarith only [congrArg (fun z : ℤ => s*z) hb, congrArg (fun z : ℤ => z*y) hs]
  obtain ⟨a,ha⟩ := ht.dvd_of_dvd_mul_left hdiv
  refine ⟨a,b,ha,hb,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  calc
    _ = (N*a)^2-A*(N*b)^2 := by ring
    _ = (s^2-A*t^2)*(x^2-A*y^2) := by rw [← ha, ← hb]; ring
    _ = _ := by rw [hs,hx]; ring

/-- The two allowed shifts have the same reduced modulus m = q / gcd(q,g).
The larger multiplier b dominates their common gcd. -/
theorem large_direction_unique {a b c h z m q : ℤ}
    (ha : 0 < a) (hab : a ≤ b) (hh : h ≠ 0) (hz : z ≠ 0)
    (hsmall : b^2*|h*z| < q) (hmod : q ≤ b*m)
    (h₁ : m ∣ c+a*h*z) (h₂ : m ∣ c+b*h*z) : a = b := by
  have hn := mul_ne_zero hh hz
  by_contra hne
  have hgap : 0 < b-a := by omega
  have hb : 0 < b := by omega
  have hdiv : m ∣ (b-a)*(h*z) := by
    rw [show (b-a)*(h*z) = (c+b*h*z)-(c+a*h*z) by ring]
    exact dvd_sub h₂ h₁
  have habs : m ∣ |(b-a)*(h*z)| := by
    rcases le_total 0 ((b-a)*(h*z)) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      exact dvd_neg.mpr hdiv
  have h0 := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero hgap.ne' hn)) habs
  rw [abs_mul, abs_of_pos hgap] at h0
  have h1 := mul_le_mul_of_nonneg_left
    (h0.trans (mul_le_mul_of_nonneg_right (show b-a ≤ b by omega) (abs_nonneg _))) hb.le
  linarith only [hsmall,hmod,h1]

end GrossCrossings.Directional.CrossLocal
