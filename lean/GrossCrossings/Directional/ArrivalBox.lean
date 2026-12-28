import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A short-side estimate for complete translates of an integer box

Each complete shift is represented by a nonnegative vector of coordinates
bounded by the modulus. Translating into a slightly larger box and using
the nonnegative function 1+f avoids disjoint-block bookkeeping.
The test can be a signed product of local sieve weights.
-/

namespace GrossCrossings.Directional.Arrival

open Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Independent integer coordinates, starting at zero. An interval offset
can be included in the test. -/
def box (B : ι → ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset (fun i => range (B i))

theorem mem_box (x B : ι → ℕ) :
    x ∈ box B ↔ ∀ i, x i < B i := by
  simp [box]

theorem card_box (B : ι → ℕ) :
    (box B).card = ∏ i, B i := by
  simp [box]

private theorem shift_injection (B : ι → ℕ) (q : ℕ)
    (s : ι → ℕ) (hs : ∀ i, s i ≤ q)
    (f : (ι → ℕ) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ box B, f (x + s)) ≤ ∑ y ∈ box (fun i => B i + q), f y := by
  have hi : Set.InjOn (fun x : ι → ℕ => x + s) (box B : Set (ι → ℕ)) :=
    fun _ _ _ _ h => add_right_cancel h
  rw [← Finset.sum_image hi]
  apply sum_le_sum_of_subset_of_nonneg _ (fun y _ _ => hf y)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact (mem_box ..).mpr fun i => Nat.add_lt_add_of_lt_of_le ((mem_box ..).mp hx i) (hs i)

/-- A one-sided incomplete mean estimate. The hypothesis on the complete
sum is a pointwise identity on the shifted tests, not a discrepancy bound. -/
theorem box_upper {σ : Type*} [Fintype σ] [Nonempty σ]
    (B : ι → ℕ) (q : ℕ) (s : σ → ι → ℕ) (hs : ∀ z i, s z i ≤ q)
    (f : (ι → ℕ) → ℝ) (F : σ → (ι → ℕ) → ℝ)
    (he : ∀ z x, F z (x + s z) = f x)
    (hn : ∀ z x, 0 ≤ 1 + F z x)
    (a : ℝ) (ha : ∀ x, ∑ z, F z x = Fintype.card σ * a) :
    (∑ x ∈ box B, f x) ≤ ((box (fun i => B i + q)).card : ℝ) * (1 + a) -
      (box B).card := by
  have each (z : σ) : ((box B).card : ℝ) + (∑ x ∈ box B, f x) ≤
      ∑ y ∈ box (fun i => B i + q), (1 + F z y) := by
    have h := shift_injection B q (s z) (hs z) (fun y => 1 + F z y) (hn z)
    simpa only [he, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] using h
  have hsum := sum_le_sum (s := univ) (fun z _ => each z)
  rw [sum_comm (s := univ) (t := box (fun i => B i + q))] at hsum
  simp only [sum_add_distrib, ha, sum_const, nsmul_eq_mul, card_univ, mul_one] at hsum
  have hp : 0 < (Fintype.card σ : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  linarith only [hsum]

private theorem pow_short (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) :
    (1+x)^n ≤ 1 + (2^n-1)*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (0 : ℝ) ≤ 2^n-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have h' := mul_nonneg h (mul_nonneg hx (sub_nonneg.mpr hx'))
    rw [pow_succ, pow_succ]
    apply (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+x)).trans
    linarith only [h']

theorem pad_six {B : Fin 6 → ℕ} {L q : ℕ}
    (hL : 0 < L) (hB : ∀ i, L ≤ B i) (hq : q ≤ L) :
    ((box (fun i => B i + q)).card : ℝ) ≤
      (box B).card * (1 + 63 * (q : ℝ) / L) := by
  let u : ℝ := (q : ℝ) / L
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ≤ 1 := (div_le_one hL').mpr (by exact_mod_cast hq)
  have hm (i : Fin 6) : ((B i + q : ℕ) : ℝ) ≤ (B i : ℝ) * (1 + u) := by
    rw [Nat.cast_add, mul_add, mul_one]
    apply add_le_add_right
    rw [show (q : ℝ) = L * u by unfold u; field_simp]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB i) hu
  have hprod := Finset.prod_le_prod (s := univ) (fun i _ => Nat.cast_nonneg (α := ℝ) (B i + q))
    (fun i _ => hm i)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at hprod
  rw [card_box,card_box,Nat.cast_prod,Nat.cast_prod]
  apply hprod.trans
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
  apply (pow_short u hu hu' 6).trans_eq
  unfold u
  ring

end
end GrossCrossings.Directional.Arrival
