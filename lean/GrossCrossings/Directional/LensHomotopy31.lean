import GrossCrossings.Directional.LensPlan31
import GrossCrossings.Directional.LensSubdivision31
import GrossCrossings.Directional.LensStraighten31

/-!
# Planning from an invariant homotopy on the antidiagonal

Sample the homotopy at common times. The resulting transport is identical
at points in the same orbit. Applied to the original tag, it preserves
nonvanishing and the relative scalar action and fixes the desired value
on the antidiagonal.
-/

namespace GrossCrossings.Directional.LensHomotopy31

open LensSphere31 LensTC30

/-- An invariant homotopy to the prescribed antidiagonal value suffices
for the same planning bound as an exact antidiagonal identity. -/
theorem from_homotopy {p n k : ℕ} [NeZero p] (ho : Odd p) (w : C p) (hw : w ≠ 1)
    (hk : 0 < k) (B : S n × S n → S k) (hB : Continuous B)
    (hact : ∀ (a b : C p) x y, B (a • x, b • y) = (a⁻¹ * b) • B (x, y))
    (H : S n × unitInterval → S k) (hH : Continuous H)
    (h0 : ∀ x, H (x, 0) = B (x, -x))
    (h1 : ∀ x i, (H (x, 1) : E k) i = if i.val = 0 then (w.val : ℂ) else 0)
    (hinv : ∀ (a : C p) x t, H (a • x, t) = H (x, t)) :
    tc (L p n) ≤ ((2 * k - 1 : ℕ) : ℕ∞) := by
  obtain ⟨N, t, ht0, ht1, hd⟩ := LensSubdivision31.subdivision H hH
  let f (j : ℕ) (x : S n) := H (x, t j)
  have hf : ∀ j, Continuous (f j) := fun j =>
    hH.comp (continuous_id.prodMk (continuous_const (y := t j)))
  obtain ⟨U, hU, hend, hsmul, hne, heq⟩ :=
    LensStraighten31.exists_straighten (E := E k) f N hf hd
  have hu (a : C p) (x : S n) (z : E k) : U (a • x, z) = U (x, z) :=
    heq (a • x) x (fun j => hinv a x (t j)) z
  let A (z : S n × S n) : E k := U (z.1, (B z : E k))
  have hc : Continuous A := hU.comp (continuous_fst.prodMk (continuous_subtype_val.comp hB))
  apply tc_le_iff.mpr
  rw [show 2 * k - 1 + 1 = k * 2 by omega]
  refine LensPlan31.plan ho w hw (fun z => WithLp.ofLp (A z))
    ((PiLp.continuous_ofLp 2 (fun _ : Fin k => ℂ)).comp hc) ?_ ?_ ?_
  · intro z hz
    have hAz : A z ≠ 0 := hne _ _ (ne_zero_of_mem_unit_sphere (B z))
    exact hAz (PiLp.ext (fun i => congrFun hz i))
  · intro a b x y i
    change U (a • x, (B (a • x, b • y) : E k)) i =
      ((a⁻¹ * b).val : ℂ) * U (x, (B (x, y) : E k)) i
    rw [hact, smul_val, hu, hsmul]
    rfl
  · intro x i
    have he : U (x, (H (x, t 0) : E k)) = (H (x, t N) : E k) := hend x
    rw [ht0, ht1, h0] at he
    change U (x, (B (x, -x) : E k)) i = _
    rw [he]
    exact h1 x i

#print axioms from_homotopy

end GrossCrossings.Directional.LensHomotopy31
