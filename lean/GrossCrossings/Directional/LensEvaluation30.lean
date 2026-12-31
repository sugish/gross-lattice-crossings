import GrossCrossings.Directional.LensFlag30
import GrossCrossings.Directional.LensGridBoundary30

/-! Evaluation of the degree-five flag cochain on the (3,2) grid entry. -/

namespace GrossCrossings.Directional.LensEvaluation30

open LensChain30 LensFlag30 LensGridBoundary30
open LensPrism30 (δ)

variable {X : Type*} {g h : X → X} {ℓ b : Co X} {A : ℕ → ℕ → Ch X}

private theorem boundary_eval {i j : ℕ} {c : Co X}
    (hb : bd (A i j) = B g h A i j) :
    A i j (δ c) = T g i (A (i - 1) j) c +
      (-1 : ZMod 3) ^ i * T h j (A i (j - 1)) c := by
  rw [← bd_apply, hb]
  rfl

private theorem T_two (g : X → X) (C : Ch X) (c : Co X) :
    T g 2 C c = C (N g c) := by
  change (C + push g C + push g (push g C)) c = _
  rw [LinearMap.add_apply, LinearMap.add_apply, push_apply, push_apply, push_apply,
    ← map_add, ← map_add]
  rfl

variable [MetricSpace X] {ε : ℝ} {D : Set X} {C : Ch X} {n i : ℕ}

/-- Only the number of vertices in the support is used in the evaluation. -/
private theorem on_length {c d : Co X} (hC : Held D ε n C)
    (he : ∀ s : List X, s.length = n → c s = d s) : C c = C d := by
  have hz := hC (c - d) (fun s hs => sub_eq_zero.mpr (he s hs.1))
  rwa [map_sub, sub_eq_zero] at hz

private theorem T_u_plus (hi : i % 2 = 1) (hn : 0 < n) (hg : Shift ℓ g 1)
    (hb : Inv b g n) (hC : Held D ε n C) : T g i C (u ℓ b) = C b := by
  have ht : T g i C = push g C - C := by simp [T, show i ≠ 0 by omega, hi]
  rw [ht, LinearMap.sub_apply, push_apply, ← map_sub]
  exact on_length hC (u_add hn hg hb)

private theorem T_u_minus (hi : i % 2 = 1) (hn : 0 < n) (hh : Shift ℓ h (-1))
    (hb : Inv b h n) (hC : Held D ε n C) : T h i C (u ℓ b) = -C b := by
  have ht : T h i C = push h C - C := by simp [T, show i ≠ 0 by omega, hi]
  rw [ht, LinearMap.sub_apply, push_apply, ← map_sub, ← map_neg]
  exact on_length hC (u_sub hn hh hb)

private theorem T_two_u {a : ZMod 3} (hn : 0 < n) (hg : Shift ℓ g a)
    (hb : Inv b g n) (hC : Held D ε n C) : T g 2 C (u ℓ b) = 0 := by
  rw [T_two]
  exact hC _ (fun s hs => N_u hn hg hb s hs.1)

private theorem T_two_w {a : ZMod 3} (hn : 0 < n) (hg : Shift ℓ g a)
    (hb : Inv b g n) (hc : Closed b n) (ha : a * a = 1)
    (hC : Held D ε (n + 1) C) : T g 2 C (w ℓ b) = C (odd ℓ b) := by
  rw [T_two]
  exact on_length hC (N_w hn hg hb hc ha)

variable {x0 : X}

/-- The two paths through (1,2) and (2,1) each contribute -1. -/
theorem eval_eq_one (hg : Shift ℓ g 1) (hh : Shift ℓ h (-1))
    (hbase : A 0 0 = pt x0)
    (hb : ∀ i j, i ≤ 3 → j ≤ 2 → 0 < i + j → bd (A i j) = B g h A i j)
    (hheld : ∀ i j, i ≤ 3 → j ≤ 2 → Held Set.univ ε (i + j + 1) (A i j)) :
    A 3 2 (odd ℓ (even ℓ (even ℓ b0))) = 1 := by
  let c := even ℓ b0
  have hcg : Inv c g 3 := even_inv (by decide : 0 < 1) hg (b0_inv g 1) b0_closed
  have hch : Inv c h 3 := even_inv (by decide : 0 < 1) hh (b0_inv h 1) b0_closed
  have hc : Closed c 3 := even_closed ℓ b0 3
  have hdg := even_inv (by decide) hg hcg hc
  have hdh := even_inv (by decide) hh hch hc
  have e32 : A 3 2 (odd ℓ (even ℓ c)) = A 2 2 (even ℓ c) := by
    rw [odd, boundary_eval (hb 3 2 (by decide) (by decide) (by decide)),
      T_u_plus (i := 3) (by decide) (by decide) hg hdg (hheld 2 2 (by decide) (by decide)),
      T_two_u (by decide) hh hdh (hheld 3 1 (by decide) (by decide)), mul_zero, add_zero]
  have e22 : A 2 2 (even ℓ c) = A 1 2 (odd ℓ c) + A 2 1 (odd ℓ c) := by
    rw [even, boundary_eval (hb 2 2 (by decide) (by decide) (by decide)),
      T_two_w (by decide) hg hcg hc (by decide) (hheld 1 2 (by decide) (by decide)),
      T_two_w (by decide) hh hch hc (by decide) (hheld 2 1 (by decide) (by decide))]
    simp
  have e12 : A 1 2 (odd ℓ c) = A 0 2 c := by
    rw [odd, boundary_eval (hb 1 2 (by decide) (by decide) (by decide)),
      T_u_plus (i := 1) (by decide) (by decide) hg hcg (hheld 0 2 (by decide) (by decide)),
      T_two_u (by decide) hh hch (hheld 1 1 (by decide) (by decide)), mul_zero, add_zero]
  have e21 : A 2 1 (odd ℓ c) = -A 2 0 c := by
    rw [odd, boundary_eval (hb 2 1 (by decide) (by decide) (by decide)),
      T_two_u (by decide) hg hcg (hheld 1 1 (by decide) (by decide)),
      T_u_minus (i := 1) (by decide) (by decide) hh hch (hheld 2 0 (by decide) (by decide))]
    simp
  have e02 : A 0 2 c = A 0 1 (odd ℓ b0) := by
    change A 0 2 (δ (w ℓ b0)) = _
    rw [boundary_eval (hb 0 2 (by decide) (by decide) (by decide)),
      T_two_w (by decide) hh (b0_inv h 1) b0_closed (by decide)
        (hheld 0 1 (by decide) (by decide))]
    simp
  have e20 : A 2 0 c = A 1 0 (odd ℓ b0) := by
    change A 2 0 (δ (w ℓ b0)) = _
    rw [boundary_eval (hb 2 0 (by decide) (by decide) (by decide)),
      T_two_w (by decide) hg (b0_inv g 1) b0_closed (by decide)
        (hheld 1 0 (by decide) (by decide))]
    simp
  have e01 : A 0 1 (odd ℓ b0) = -A 0 0 b0 := by
    rw [odd, boundary_eval (hb 0 1 (by decide) (by decide) (by decide)),
      T_u_minus (i := 1) (by decide) (by decide) hh (b0_inv h 1)
        (hheld 0 0 (by decide) (by decide))]
    simp
  have e10 : A 1 0 (odd ℓ b0) = A 0 0 b0 := by
    rw [odd, boundary_eval (hb 1 0 (by decide) (by decide) (by decide)),
      T_u_plus (i := 1) (by decide) (by decide) hg (b0_inv g 1)
        (hheld 0 0 (by decide) (by decide))]
    simp
  change A 3 2 (odd ℓ (even ℓ c)) = 1
  rw [e32, e22, e12, e21, e02, e20, e01, e10, hbase, pt_apply]
  exact (show -(1 : ZMod 3) + -1 = 1 by decide)

/-- The flag cochain detects the grid entry of bidegree (3,2). -/
theorem eval_ne_zero (hg : Shift ℓ g 1) (hh : Shift ℓ h (-1))
    (hbase : A 0 0 = pt x0)
    (hb : ∀ i j, i ≤ 3 → j ≤ 2 → 0 < i + j → bd (A i j) = B g h A i j)
    (hheld : ∀ i j, i ≤ 3 → j ≤ 2 → Held Set.univ ε (i + j + 1) (A i j)) :
    A 3 2 (odd ℓ (even ℓ (even ℓ b0))) ≠ 0 := by
  rw [eval_eq_one hg hh hbase hb hheld]
  exact one_ne_zero

end GrossCrossings.Directional.LensEvaluation30
