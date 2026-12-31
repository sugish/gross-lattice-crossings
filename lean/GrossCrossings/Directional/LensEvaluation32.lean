import GrossCrossings.Directional.LensFlag32
import GrossCrossings.Directional.LensGridBoundary32
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-! Evaluation of the iterated flag cochain on the grid for an odd cyclic group. -/

namespace GrossCrossings.Directional.LensEvaluation32

open LensChain32 LensFlag32 LensGridBoundary32
open LensPrism32 (δ)

variable {p : ℕ} [NeZero p] {X : Type*}
variable {g h : X → X} {ℓ b : Co p X} {A : ℕ → ℕ → Ch p X}
variable {n i j I J : ℕ}

omit [NeZero p] in
private theorem signed_pascal (F : ℕ → ℕ → ZMod p) (hz : F 0 0 = 1)
    (hr : ∀ i j, 2 * i ≤ I → 2 * j ≤ J → 0 < i + j →
      F i j = (if 0 < i then F (i - 1) j else 0) +
        (if 0 < j then -F i (j - 1) else 0))
    (hi : 2 * i ≤ I) (hj : 2 * j ≤ J) :
    F i j = (-1 : ZMod p) ^ j * ↑((i + j).choose i) := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => simp [hz]
    | succ j ih =>
      rw [hr _ _ hi hj (by omega)]
      simp [ih (by omega), pow_succ]
  | succ i ih =>
    induction j with
    | zero =>
      rw [hr _ _ hi hj (by omega)]
      simp [ih (j := 0) (by omega) hj]
    | succ j ihj =>
      rw [hr _ _ hi hj (by omega), if_pos (Nat.succ_pos _), if_pos (Nat.succ_pos _),
        Nat.succ_sub_one, Nat.succ_sub_one, ih (j := j + 1) (by omega) hj, ihj (by omega),
        show i + (j + 1) = (i + 1) + j by omega, show i + 1 + (j + 1) = i + 1 + j + 1 by omega,
        Nat.choose_succ_succ', Nat.cast_add, pow_succ]
      ring

/-- The t-fold even operation on the constant cochain is closed in length 2t+1. -/
theorem iter_closed (ℓ : Co p X) (t : ℕ) :
    Closed ((even ℓ)^[t] b0) (2 * t + 1) := by
  cases t with
  | zero => exact b0_closed
  | succ t =>
    rw [Function.iterate_succ_apply']
    exact even_closed _ _ _

/-- Iterated even flags are invariant under every shift of the label. -/
theorem iter_inv {a : ZMod p} (h : Shift ℓ g a) (t : ℕ) :
    Inv ((even ℓ)^[t] b0) g (2 * t + 1) := by
  induction t with
  | zero => exact b0_inv g 1
  | succ t ih =>
    rw [Function.iterate_succ_apply', show 2 * (t + 1) + 1 = 2 * t + 1 + 2 by omega]
    exact even_inv (by omega) h ih (iter_closed ℓ t)

private theorem boundary_eval {c : Co p X} (hb : bd (A i j) = B g h A i j) :
    A i j (δ c) = T g i (A (i - 1) j) c +
      (-1 : ZMod p) ^ i * T h j (A i (j - 1)) c := by
  rw [← bd_apply, hb]
  rfl

private theorem T_even (g : X → X) (C : Ch p X) (c : Co p X) (hi : 0 < i) :
    T g (2 * i) C c = C (N g c) := by
  rw [T, if_neg (by omega), if_neg (by omega), LinearMap.sum_apply]
  simp only [push_apply]
  rw [← map_sum]
  congr 1
  funext s
  rw [Finset.sum_apply]
  rfl

variable [MetricSpace X] {ε : ℝ} {C : Ch p X}

private theorem on_length {c d : Co p X} (hC : Held Set.univ ε n C)
    (he : ∀ s : List X, s.length = n → c s = d s) : C c = C d := by
  have hz := hC (c - d) (fun s hs => sub_eq_zero.mpr (he s hs.1))
  rwa [map_sub, sub_eq_zero] at hz

private theorem T_u_plus (hi : i % 2 = 1) (hn : 0 < n) (hg : Shift ℓ g 1)
    (hb : Inv b g n) (hC : Held Set.univ ε n C) : T g i C (u ℓ b) = C b := by
  have ht : T g i C = push g C - C := by simp [T, show i ≠ 0 by omega, hi]
  rw [ht, LinearMap.sub_apply, push_apply, ← map_sub]
  exact on_length hC (u_add hn hg hb)

private theorem T_u_minus (hi : i % 2 = 1) (hn : 0 < n) (hh : Shift ℓ h (-1))
    (hb : Inv b h n) (hC : Held Set.univ ε n C) : T h i C (u ℓ b) = -C b := by
  have ht : T h i C = push h C - C := by simp [T, show i ≠ 0 by omega, hi]
  rw [ht, LinearMap.sub_apply, push_apply, ← map_sub, ← map_neg]
  exact on_length hC (u_sub hn hh hb)

private theorem T_even_u {a : ZMod p} (ho : Odd p) (hi : 0 < i) (hn : 0 < n)
    (hg : Shift ℓ g a) (hb : Inv b g n) (ha : a = 1 ∨ a = -1)
    (hC : Held Set.univ ε n C) : T g (2 * i) C (u ℓ b) = 0 := by
  rw [T_even g C _ hi]
  exact hC _ (fun s hs => N_u hn hg hb ho ha s hs.1)

private theorem T_even_w {a : ZMod p} (hi : 0 < i) (hn : 0 < n)
    (hg : Shift ℓ g a) (hb : Inv b g n) (hc : Closed b n) (ha : a = 1 ∨ a = -1)
    (hC : Held Set.univ ε (n + 1) C) : T g (2 * i) C (w ℓ b) = C (odd ℓ b) := by
  rw [T_even g C _ hi]
  exact on_length hC (N_w hn hg hb hc ha)

variable (ho : Odd p) (hg : Shift ℓ g 1) (hh : Shift ℓ h (-1))
variable (hb : ∀ r s, r ≤ I → s ≤ J → 0 < r + s → bd (A r s) = B g h A r s)
variable (hheld : ∀ r s, r ≤ I → s ≤ J → Held Set.univ ε (r + s + 1) (A r s))

include hheld in
private theorem held_at (hi : i ≤ I) (hj : j ≤ J) (he : i + j + 1 = n) :
    Held Set.univ ε n (A i j) := he ▸ hheld i j hi hj

include ho hg hh hb hheld

/-- An odd step in the first coordinate evaluates the positive shift. -/
theorem eval_odd_left (hi : 2 * i + 1 ≤ I) (hj : 2 * j ≤ J)
    (hn : n = 2 * i + 2 * j + 1) (hbg : Inv b g n) (hbh : Inv b h n) :
    A (2 * i + 1) (2 * j) (odd ℓ b) = A (2 * i) (2 * j) b := by
  have hz : T h (2 * j) (A (2 * i + 1) (2 * j - 1)) (u ℓ b) = 0 := by
    by_cases hj' : 0 < j
    · exact T_even_u ho hj' (by omega) hh hbh (Or.inr rfl)
        (held_at hheld hi (by omega) (by omega))
    · simp [show j = 0 by omega]
  rw [odd, boundary_eval (hb _ _ hi hj (by omega)), hz, mul_zero, add_zero, Nat.add_sub_cancel]
  exact T_u_plus (by omega) (by omega) hg hbg (held_at hheld (by omega) hj hn.symm)

/-- An odd step in the second coordinate evaluates the negative shift. -/
theorem eval_odd_right (hi : 2 * i ≤ I) (hj : 2 * j + 1 ≤ J)
    (hn : n = 2 * i + 2 * j + 1) (hbg : Inv b g n) (hbh : Inv b h n) :
    A (2 * i) (2 * j + 1) (odd ℓ b) = -A (2 * i) (2 * j) b := by
  have hz : T g (2 * i) (A (2 * i - 1) (2 * j + 1)) (u ℓ b) = 0 := by
    by_cases hi' : 0 < i
    · exact T_even_u ho hi' (by omega) hg hbg (Or.inl rfl)
        (held_at hheld (by omega) hj (by omega))
    · simp [show i = 0 by omega]
  rw [odd, boundary_eval (hb _ _ hi hj (by omega)), hz, zero_add, Nat.add_sub_cancel,
    pow_mul, neg_one_sq, one_pow, one_mul]
  exact T_u_minus (by omega) (by omega) hh hbh (held_at hheld hi (by omega) hn.symm)

/-- On a positive even pair the two paths give the signed Pascal recursion.
A term outside the grid is absent. -/
theorem eval_even (hi : 2 * i ≤ I) (hj : 2 * j ≤ J) (hn : n + 1 = 2 * i + 2 * j)
    (hbg : Inv b g n) (hbh : Inv b h n) (hc : Closed b n) :
    A (2 * i) (2 * j) (even ℓ b) =
      (if 0 < i then A (2 * i - 2) (2 * j) b else 0) +
      (if 0 < j then -A (2 * i) (2 * j - 2) b else 0) := by
  have hl : T g (2 * i) (A (2 * i - 1) (2 * j)) (w ℓ b) =
      (if 0 < i then A (2 * i - 2) (2 * j) b else 0) := by
    by_cases hi' : 0 < i
    · rw [if_pos hi']
      have hstep := T_even_w hi' (by omega) hg hbg hc (Or.inl rfl)
        (held_at hheld (i := 2 * i - 1) (by omega) hj (by omega))
      rw [hstep, show 2 * i - 1 = 2 * (i - 1) + 1 by omega,
        show 2 * i - 2 = 2 * (i - 1) by omega]
      exact eval_odd_left ho hg hh hb hheld (by omega) hj (by omega) hbg hbh
    · simp [show i = 0 by omega]
  have hr : T h (2 * j) (A (2 * i) (2 * j - 1)) (w ℓ b) =
      (if 0 < j then -A (2 * i) (2 * j - 2) b else 0) := by
    by_cases hj' : 0 < j
    · rw [if_pos hj']
      have hstep := T_even_w hj' (by omega) hh hbh hc (Or.inr rfl)
        (held_at hheld hi (j := 2 * j - 1) (by omega) (by omega))
      rw [hstep, show 2 * j - 1 = 2 * (j - 1) + 1 by omega,
        show 2 * j - 2 = 2 * (j - 1) by omega]
      exact eval_odd_right ho hg hh hb hheld hi (by omega) (by omega) hbg hbh
    · simp [show j = 0 by omega]
  rw [even, boundary_eval (hb _ _ hi hj (by omega)), hl, hr, pow_mul, neg_one_sq,
    one_pow, one_mul]

variable {x0 : X}

/-- Each vertical pair contributes a minus sign, independently of the path. -/
theorem eval_choose (hbase : A 0 0 = pt x0) (hi : 2 * i ≤ I) (hj : 2 * j ≤ J) :
    A (2 * i) (2 * j) ((even ℓ)^[i + j] b0) = (-1 : ZMod p) ^ j * ↑((i + j).choose i) := by
  let F : ℕ → ℕ → ZMod p := fun r s => A (2 * r) (2 * s) ((even ℓ)^[r + s] b0)
  have hz : F 0 0 = 1 := by
    change A 0 0 b0 = 1
    rw [hbase, pt_apply]
    rfl
  refine signed_pascal F hz ?_ hi hj
  intro r s hr hs hrs
  have he := eval_even ho hg hh hb hheld hr hs (by omega)
    (iter_inv hg (r + s - 1)) (iter_inv hh (r + s - 1)) (iter_closed ℓ (r + s - 1))
  unfold F
  conv_lhs =>
    rw [show r + s = r + s - 1 + 1 by omega, Function.iterate_succ_apply', he]
  congr 1
  · split
    · rw [show 2 * r - 2 = 2 * (r - 1) by omega, show r + s - 1 = r - 1 + s by omega]
    · rfl
  · split
    · rw [show 2 * s - 2 = 2 * (s - 1) by omega, show r + s - 1 = r + (s - 1) by omega]
    · rfl

/-- A final horizontal odd step leaves the signed binomial coefficient unchanged. -/
theorem eval_odd_choose (hbase : A 0 0 = pt x0) (hi : 2 * i + 1 ≤ I) (hj : 2 * j ≤ J) :
    A (2 * i + 1) (2 * j) (odd ℓ ((even ℓ)^[i + j] b0)) =
      (-1 : ZMod p) ^ j * ↑((i + j).choose i) := by
  rw [eval_odd_left ho hg hh hb hheld hi hj (by omega)
    (iter_inv hg (i + j)) (iter_inv hh (i + j))]
  exact eval_choose ho hg hh hb hheld hbase (by omega) hj

/-- A final vertical odd step reverses the sign. -/
theorem eval_odd_choose_right (hbase : A 0 0 = pt x0) (hi : 2 * i ≤ I) (hj : 2 * j + 1 ≤ J) :
    A (2 * i) (2 * j + 1) (odd ℓ ((even ℓ)^[i + j] b0)) =
      -((-1 : ZMod p) ^ j * ↑((i + j).choose i)) := by
  rw [eval_odd_right ho hg hh hb hheld hi hj (by omega)
    (iter_inv hg (i + j)) (iter_inv hh (i + j))]
  exact congrArg Neg.neg (eval_choose ho hg hh hb hheld hbase hi (by omega))

#print axioms eval_choose
#print axioms eval_odd_choose
#print axioms eval_odd_choose_right

end GrossCrossings.Directional.LensEvaluation32
