import GrossCrossings.Directional.LensNull31
import GrossCrossings.Directional.LensSubdivision31
import GrossCrossings.Directional.LensStraighten32

/-! # Aligning the last coordinate with an invariant sphere map

Start at the last coordinate vector and follow the invariant contraction
backwards. A common subdivision makes transport continuous in the sphere
parameter and identical at all points of an orbit.
-/

namespace GrossCrossings.Directional.LensAlign32

open LensSphere31

/-- A continuous invariant family of linear automorphisms sending the
last coordinate vector to the given unit vector. -/
theorem align {p k : ℕ} [NeZero p] (hpk : p ≤ k) (f : S p → S (k + 1))
    (hf : Continuous f) (hi : ∀ (a : C p) x, f (a • x) = f x) :
    ∃ U : S p → ((Fin (k + 1) → ℂ) ≃ₗ[ℂ] (Fin (k + 1) → ℂ)),
      Continuous (fun z : S p × (Fin (k + 1) → ℂ) => U z.1 z.2) ∧
      (∀ (a : C p) x, U (a • x) = U x) ∧
      ∀ x, U x (Pi.single (Fin.last k) 1) = WithLp.ofLp (f x : E (k + 1)) := by
  let v : S (k + 1) := ⟨EuclideanSpace.single (Fin.last k) (1 : ℂ),
    mem_sphere_zero_iff_norm.mpr (by rw [PiLp.norm_single, norm_one])⟩
  obtain ⟨H, hH, h0, h1, hinv⟩ :=
    LensNull31.exists_homotopy (Nat.lt_succ_of_le hpk) f hf hi v
  obtain ⟨N, t, ht0, ht1, hd⟩ := LensSubdivision31.subdivision H hH
  let g (i : ℕ) (x : S p) := H (x, t (N - i))
  have hg : ∀ i, Continuous (g i) :=
    fun i => hH.comp (continuous_id.prodMk (continuous_const (y := t (N - i))))
  have hstep : ∀ i < N, ∀ x, dist (g i x) (g (i + 1) x) < 1 := by
    intro i hiN x
    unfold g
    rw [show N - i = N - (i + 1) + 1 by omega, dist_comm]
    exact hd (N - (i + 1)) (by omega) x
  obtain ⟨U, hU, hend, heq⟩ :=
    LensStraighten32.exists_straighten (E := E (k + 1)) g N hg hstep
  let e : E (k + 1) ≃ₗ[ℂ] (Fin (k + 1) → ℂ) := WithLp.linearEquiv 2 ℂ _
  refine ⟨fun x => (e.symm.trans (U x)).trans e, ?_, ?_, ?_⟩
  · exact (PiLp.continuous_ofLp 2 (fun _ : Fin (k + 1) => ℂ)).comp
      (hU.comp (continuous_fst.prodMk
        ((PiLp.continuous_toLp 2 (fun _ : Fin (k + 1) => ℂ)).comp continuous_snd)))
  · intro a x
    exact congrArg (fun V => (e.symm.trans V).trans e)
      (heq (a • x) x (fun i => hinv a x (t (N - i))))
  · intro x
    have he := hend x
    unfold g at he
    rw [Nat.sub_zero, Nat.sub_self, ht1, ht0, h1, h0] at he
    exact congrArg (fun z : E (k + 1) => WithLp.ofLp z) he

#print axioms align

end GrossCrossings.Directional.LensAlign32
