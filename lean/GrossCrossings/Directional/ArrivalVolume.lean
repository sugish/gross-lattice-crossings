import GrossCrossings.Directional.ArrivalBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Anisotropic volume and choice of sieve cutoff

The two diagonal differences have scale T δ² while the three
off-diagonal coordinates have scale T δ. Thus the complete box
has volume at most C⁶ T⁶ δ⁷. All bounds are for actual side lengths,
including any integer rounding.
-/

namespace GrossCrossings.Directional.Arrival
open Finset
noncomputable section

def radii (C T δ : ℝ) (i : Fin 6) : ℝ :=
  if i = 0 then C * T else if i.val ≤ 2 then C * T * δ^2 else C * T * δ

theorem box_volume {B : Fin 6 → ℕ} {C T δ P : ℝ} (ht : T^3 = P)
    (hb : ∀ i, (B i : ℝ) ≤ radii C T δ i) :
    ((box B).card : ℝ) ≤ C^6 * P^2 * δ^7 := by
  rw [card_box, Nat.cast_prod]
  apply (prod_le_prod (s := univ) (fun i _ => Nat.cast_nonneg (α := ℝ) (B i))
    (fun i _ => hb i)).trans_eq
  rw [← ht]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  simp (config := { decide := true }) [radii]
  ring

/-- Take the largest integer Q with Q⁵ ≤ L. This entails P ≤ (Q+1)¹⁵⁰
whenever L³⁰ ≥ P. -/
theorem choose_cutoff (L : ℕ) (hL : 126^5 ≤ L) {P : ℝ} (hP : P ≤ (L:ℝ)^30) :
    ∃ Q : ℕ, 126 ≤ Q ∧ Q^5 ≤ L ∧ P ≤ ((Q:ℝ)+1)^150 := by
  have hex : ∃ n : ℕ, L < (n+1)^5 :=
    ⟨L, (Nat.lt_succ_self L).trans_le (Nat.le_self_pow (by decide : 5 ≠ 0) _)⟩
  let Q := Nat.find hex
  have h : L < (Q+1)^5 := Nat.find_spec hex
  have hq : 126 ≤ Q := by
    by_contra! he
    exact (Nat.pow_le_pow_left (show Q + 1 ≤ 126 by omega) 5).not_gt (hL.trans_lt h)
  have hq' : Q^5 ≤ L := by
    have hd : Q - 1 < Nat.find hex := show Q - 1 < Q by omega
    have hh := Nat.find_min hex hd
    rw [show Q - 1 + 1 = Q by omega] at hh
    exact le_of_not_gt hh
  refine ⟨Q,hq,hq',hP.trans ?_⟩
  rw [show 150 = 5 * 30 by decide, pow_mul]
  gcongr
  exact_mod_cast h.le

/-- A sufficiently large P turns a logarithm at the cutoff into a
logarithm at the prime scale. -/
theorem log_cutoff (Q : ℕ) {P : ℝ} (hp : 0 < P)
    (hq : P ≤ ((Q:ℝ)+1)^150) :
    Real.log P ≤ 150 * Real.log ((Q:ℝ)+1) := by
  apply (Real.log_le_log hp hq).trans_eq
  rw [Real.log_pow]
  norm_num

end
end GrossCrossings.Directional.Arrival
