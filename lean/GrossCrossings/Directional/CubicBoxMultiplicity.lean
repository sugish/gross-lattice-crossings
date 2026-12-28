import GrossCrossings.Directional.CubicBoxRigidity

/-! # At most 24 matrices per shape in the small box

A simultaneous reversal of every column preserves the Gram matrix.
The first sign can therefore be fixed. At a given nonzero determinant
the scaled adjugate also recovers the input matrix uniquely.
-/

namespace GrossCrossings.Directional.CubicBox

noncomputable section

abbrev ReducedLabel := Equiv.Perm (Fin 3) × (Fin 2 → Bool)

def liftLabel (L : ReducedLabel) : Label := (L.1, Fin.cases false L.2)

theorem change_neg (A : Mat) (U : ZMat) : change A (-U) = change A U := by
  unfold change
  rw [Matrix.map_neg _ (fun a => Int.cast_neg a), Matrix.transpose_neg,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]

theorem reduce_label (A : Mat) (L : Label) :
    ∃ K : ReducedLabel, change A (signedPerm L) = change A (signedPerm (liftLabel K)) := by
  cases hb : L.2 0 with
  | false =>
    let K : ReducedLabel := (L.1, fun i => L.2 i.succ)
    have he : L = liftLabel K := by
      refine Prod.ext rfl (funext fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hb
      · rfl
    exact ⟨K, congrArg (fun J => change A (signedPerm J)) he⟩
  | true =>
    let K : ReducedLabel := (L.1, fun i => !(L.2 i.succ))
    have he : -signedPerm L = signedPerm (liftLabel K) := by
      ext j i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [K, signedPerm, liftLabel, hb, sign, apply_ite Neg.neg]
      · cases hk : L.2 k.succ <;> simp [K, signedPerm, liftLabel, hk, sign, apply_ite Neg.neg]
    refine ⟨K, ?_⟩
    rw [← he, change_neg]

theorem at_most_twenty_four {A : Mat} {h : ℝ} (h1 : 64*h ≤ 1) (hA : Box h A)
    (S : Set Mat) (hS : ∀ B ∈ S, Box h B ∧ ∃ U, B = change A U) :
    S.Finite ∧ S.ncard ≤ 24 := by
  let f := fun K : ReducedLabel => change A (signedPerm (liftLabel K))
  have hsub : S ⊆ f '' Set.univ := by
    intro B hb
    obtain ⟨hB, U, rfl⟩ := hS B hb
    obtain ⟨L, rfl⟩ := signed_permutation h1 hA hB
    obtain ⟨K, hK⟩ := reduce_label A L
    exact ⟨K, Set.mem_univ _, hK.symm⟩
  have hfin := (Set.finite_univ (α := ReducedLabel)).image f
  refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans ?_⟩
  refine (Set.ncard_image_le (f := f) (s := Set.univ)).trans ?_
  simp [Fintype.card_perm, Nat.factorial]

theorem recover_matrix {M : Mat} {d c : ℝ} (hd : d ≠ 0) (hc : c ≠ 0) (hM : M.det = d) :
    d⁻¹ • (c⁻¹ • (c • M.adjugate)).adjugate = M := by
  rw [inv_smul_smul₀ hc, Matrix.adjugate_adjugate M (by simp), hM,
    Fintype.card_fin, show 3 - 2 = (1 : ℕ) by decide, pow_one, inv_smul_smul₀ hd]

theorem at_most_twenty_four_inputs {A : Mat} {h d c : ℝ}
    (h1 : 64*h ≤ 1) (hA : Box h A) (hd : d ≠ 0) (hc : c ≠ 0)
    (S : Set Mat) (hS : ∀ M ∈ S, M.det = d ∧ Box h (c • M.adjugate) ∧
      ∃ U, c • M.adjugate = change A U) :
    S.Finite ∧ S.ncard ≤ 24 := by
  let f : Mat → Mat := fun M => c • M.adjugate
  have hinj : Set.InjOn f S := by
    intro M hm N hn he
    have hrec := congrArg (fun B : Mat => d⁻¹ • (c⁻¹ • B).adjugate) he
    exact (recover_matrix hd hc (hS M hm).1).symm.trans (hrec.trans
      (recover_matrix hd hc (hS N hn).1))
  obtain ⟨hf, hn⟩ := at_most_twenty_four h1 hA (f '' S) (by
    rintro _ ⟨M, hm, rfl⟩
    exact (hS M hm).2)
  rw [hinj.ncard_image] at hn
  exact ⟨hf.of_finite_image hinj, hn⟩

end

end GrossCrossings.Directional.CubicBox
