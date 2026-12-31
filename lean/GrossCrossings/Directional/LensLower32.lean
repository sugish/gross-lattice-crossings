import GrossCrossings.Directional.LensLabels32
import GrossCrossings.Directional.LensRectangle32
import GrossCrossings.Directional.LensVanish32
import GrossCrossings.Directional.LensEvaluation32
import GrossCrossings.Directional.LensProfile31

/-!
# The diagonal-parameter case of the Farber–Grant lower bound

A hypothetical planner gives a small coloring. The same flag cochain has
to vanish locally and to evaluate to a nonzero signed binomial coefficient.
-/

namespace GrossCrossings.Directional.LensLower32

open LensSphere31 LensProfile31 LensFlag32 LensLabels32

variable {p : ℕ} [NeZero p]

theorem obstruction_cyclic (ho : Odd p) {m k : ℕ}
    (hkm : k ≤ m) (hn : ¬p ∣ (2 * k).choose k) :
    ¬LensTC30.Cover (L p (m + 1)) (4 * k + 1) := by
  intro hc
  obtain ⟨w, ε, col, val, _, he, hcg, hch, hvg, hvh, hs⟩ := from_cover_order_cyclic hkm hc
  let ℓ := LensPick32.L col val
  have hg : Shift ℓ (g w) 1 := LensPick32.L_map col val (g w) 1 hcg hvg
  have hh : Shift ℓ (h w) (-1) :=
    LensPick32.L_map col val (h w) (-1) hch (fun x => by rw [hvh, sub_eq_add_neg])
  obtain ⟨x₀, A, hbase, hsmall, hbd⟩ := LensRectangle32.rectangle (k := k) ho w he
  have hchoose := LensEvaluation32.eval_odd_choose (i := k) (j := k)
    ho hg hh hbd hsmall hbase le_rfl le_rfl
  rw [← two_mul] at hchoose
  have hzero : A (2 * k + 1) (2 * k) (odd ℓ ((even ℓ)^[2 * k] b0)) = 0 := by
    apply hsmall _ _ le_rfl le_rfl
    intro t ht
    exact LensVanish32.vanish col val t (fun x hx y hy => hs x y (ht.2.2 x hx y hy))
      (ht.1.trans (by omega))
  have hbin : ((2 * k).choose k : ZMod p) ≠ 0 :=
    fun heq => hn ((ZMod.natCast_eq_zero_iff _ _).mp heq)
  apply hbin
  apply (isUnit_one.neg.pow k).mul_right_inj.mp
  rw [mul_zero]
  exact hchoose.symm.trans hzero

theorem obstruction (_hp : p.Prime) (ho : Odd p) {m k : ℕ}
    (hkm : k ≤ m) (hn : ¬p ∣ (2 * k).choose k) :
    ¬LensTC30.Cover (L p (m + 1)) (4 * k + 1) :=
  obstruction_cyclic ho hkm hn

/-- No assumption on cohomology, motion planning or a lower bound. -/
theorem farber_grant_cyclic (ho : Odd p) : FarberGrant p := by
  intro m k hkm hn
  have h : ((4 * k : ℕ) : ℕ∞) < T p m :=
    lt_of_not_ge fun hv => obstruction_cyclic ho hkm hn (LensTC30.tc_le_iff.mp hv)
  exact ENat.natCast_add_one_le_iff.mpr h

theorem farber_grant (_hp : p.Prime) (ho : Odd p) : FarberGrant p :=
  farber_grant_cyclic ho

#print axioms obstruction
#print axioms farber_grant

end GrossCrossings.Directional.LensLower32
