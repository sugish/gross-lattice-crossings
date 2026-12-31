import GrossCrossings.Directional.LensData31
import GrossCrossings.Directional.LensHomotopy31
import GrossCrossings.Directional.LensNull31

/-!
# Planning from a difference map to a larger sphere

The antidiagonal restriction is invariant under the scalar action.
When the target dimension is larger, this restriction contracts through
invariant maps to a point supported on the first coordinate.
-/

namespace GrossCrossings.Directional.LensDiffPlan31

open LensSphere31 LensData31

/-- A difference map into a larger complex sphere gives a reduced planning bound. -/
theorem from_difference_odd {p n k : ℕ} [NeZero p] (hp : 1 < p) (ho : Odd p)
    (hn : n < k) (hd : Difference p n k) :
    LensTC30.tc (L p n) ≤ ((2 * k - 1 : ℕ) : ℕ∞) := by
  obtain ⟨B, hB, hact⟩ := hd
  have : Nontrivial (C p) := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [Complex.card_rootsOfUnity p]
    exact hp)
  obtain ⟨w, hw⟩ := exists_ne (1 : C p)
  have hk : 0 < k := (Nat.zero_le n).trans_lt hn
  let i₀ : Fin k := ⟨0, hk⟩
  let v : S k := ⟨EuclideanSpace.single i₀ (w.val : ℂ),
    mem_sphere_zero_iff_norm.mpr (by rw [PiLp.norm_single, norm_scalar])⟩
  let f : S n → S k := fun x => B (x, -x)
  have hf : Continuous f := hB.comp (continuous_id.prodMk continuous_id.neg)
  have hi : ∀ (a : C p) x, f (a • x) = f x := by
    intro a x
    have hneg : -(a • x) = a • (-x) := by
      apply Subtype.ext
      exact (smul_neg (a.val : ℂ) (x : E n)).symm
    change B (a • x, -(a • x)) = B (x, -x)
    rw [hneg, hact, inv_mul_cancel, one_smul]
  obtain ⟨H, hH, h0, h1, hinv⟩ := LensNull31.exists_homotopy hn f hf hi v
  refine LensHomotopy31.from_homotopy ho w hw hk B hB hact H hH h0 ?_ hinv
  intro x i
  rw [h1 x]
  change EuclideanSpace.single i₀ (w.val : ℂ) i = _
  have hi₀ : i = i₀ ↔ i.val = 0 := Fin.ext_iff
  simp only [PiLp.single_apply, hi₀]

theorem from_difference {p n k : ℕ} [NeZero p] (hp : p.Prime) (ho : Odd p)
    (hn : n < k) (hd : Difference p n k) :
    LensTC30.tc (L p n) ≤ ((2 * k - 1 : ℕ) : ℕ∞) :=
  from_difference_odd hp.one_lt ho hn hd

#print axioms from_difference

end GrossCrossings.Directional.LensDiffPlan31
