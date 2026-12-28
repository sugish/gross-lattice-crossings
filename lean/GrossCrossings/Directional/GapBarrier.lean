import GrossCrossings.Directional.GapWeighted
import Mathlib.Data.Int.Interval

/-!
# Moving windows on integer gaps

The starting points for a gap g are the integers in [g-J,g).  Both
signs use the same line, so windows can cross zero.  We use the raw
overlap count, without dividing by J.
-/

open Finset

noncomputable section

namespace GrossCrossings.Directional.GapBarrier

def hit (J : ℕ) (g s : ℤ) : ℝ := if s ∈ Ico (g - J) g then 1 else 0

def weight (J : ℕ) (g k : ℤ) : ℝ := ((min g k - (max g k - J)).toNat : ℝ)

theorem overlap (J : ℕ) (g k : ℤ) (S : Finset ℤ) (hg : Ico (g - (J : ℤ)) g ⊆ S) :
    ∑ s ∈ S, hit J g s * hit J k s = weight J g k := by
  let I := Ico (max g k - (J : ℤ)) (min g k)
  have sub : I ⊆ S := by
    intro s hs
    apply hg
    simp only [I, mem_Ico] at hs ⊢
    omega
  rw [← sum_subset sub (by
    intro s _ hs
    simp only [I, mem_Ico] at hs
    unfold hit
    split_ifs <;> simp_all only [mem_Ico, zero_mul, mul_zero]
    omega)]
  have e : (∑ s ∈ I, hit J g s * hit J k s) = ∑ _s ∈ I, (1 : ℝ) := by
    refine sum_congr rfl fun s hs => ?_
    simp only [I, mem_Ico] at hs
    unfold hit
    rw [if_pos (mem_Ico.mpr (by omega)), if_pos (mem_Ico.mpr (by omega)), one_mul]
  rw [e]
  simp [I, Int.card_Ico, weight]

theorem weight_self (J : ℕ) (g : ℤ) : weight J g g = (J : ℝ) := by
  simp [weight]

theorem weight_lt (J : ℕ) {g k : ℤ} (h : g < k) :
    weight J g k = (((J : ℤ) - (k - g)).toNat : ℝ) := by
  unfold weight
  rw [min_eq_left h.le, max_eq_right h.le, show g - (k - J) = (J : ℤ) - (k - g) by omega]

theorem coverage (J : ℕ) (g : ℤ) (S : Finset ℤ) (hg : Ico (g - (J : ℤ)) g ⊆ S) :
    ∑ s ∈ S, hit J g s = (J : ℝ) := by
  rw [← weight_self J g, ← overlap J g g S hg]
  refine sum_congr rfl fun s _ => ?_
  unfold hit
  split <;> simp

def part (G : Finset ℤ) (J : ℕ) (x : ℤ → ℝ) (s : ℤ) := ∑ g ∈ G, hit J g s * x g

def corr (G : Finset ℤ) (J : ℕ) (x : ℤ → ℝ) :=
  ∑ g ∈ G, ∑ k ∈ G, if g < k then weight J g k * x g * x k else 0

theorem total (G S : Finset ℤ) (J : ℕ) (x : ℤ → ℝ)
    (hs : ∀ g ∈ G, Ico (g - (J : ℤ)) g ⊆ S) :
    ∑ s ∈ S, part G J x s = J * ∑ g ∈ G, x g := by
  unfold part
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun g hg => ?_
  rw [← sum_mul, coverage J g S (hs g hg)]

theorem energy (G S : Finset ℤ) (J : ℕ) (x : ℤ → ℝ)
    (hs : ∀ g ∈ G, Ico (g - (J : ℤ)) g ⊆ S) :
    (∑ s ∈ S, part G J x s ^ 2) = (J : ℝ) * (∑ g ∈ G, x g ^ 2) + 2 * corr G J x := by
  let c (g k : ℤ) := if g < k then weight J g k * x g * x k else 0
  have two (g k : ℤ) (hg : g ∈ G) :
      (∑ s ∈ S, hit J g s * x g * (hit J k s * x k)) =
      (if g = k then (J : ℝ) * x g ^ 2 else 0) + c g k + c k g := by
    simp_rw [mul_mul_mul_comm (hit J g _) (x g) (hit J k _) (x k)]
    rw [← sum_mul, overlap J g k S (hs g hg)]
    rcases lt_trichotomy g k with h | h | h
    · simp only [c, if_pos h, if_neg h.ne, if_neg (not_lt_of_ge h.le)]
      ring
    · subst k
      simp [c, weight_self, sq, mul_assoc]
    · have sym : weight J k g = weight J g k := by simp [weight, min_comm k g, max_comm k g]
      simp only [c, if_neg h.ne', if_neg (not_lt_of_ge h.le), if_pos h, sym]
      ring
  calc
    _ = ∑ g ∈ G, ∑ k ∈ G, ∑ s ∈ S, hit J g s * x g * (hit J k s * x k) := by
      unfold part
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun g _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun s _ => mul_comm _ _
    _ = ∑ g ∈ G, ∑ k ∈ G, ((if g = k then (J : ℝ) * x g ^ 2 else 0) + c g k + c k g) := by
      exact sum_congr rfl fun g hg => sum_congr rfl fun k _ => two g k hg
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun g k => c k g)]
      have dg : (∑ g ∈ G, ∑ k ∈ G, if g = k then (J : ℝ) * x g ^ 2 else 0) =
          (J : ℝ) * (∑ g ∈ G, x g ^ 2) := by
        rw [mul_sum]
        exact sum_congr rfl fun g hg => by simp [hg]
      rw [dg, two_mul, ← add_assoc]
      rfl

end GrossCrossings.Directional.GapBarrier
