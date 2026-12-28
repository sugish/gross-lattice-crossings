import GrossCrossings.Directional.CubicBoxMultiplicity
import GrossCrossings.Directional.ReturnDiagonal

/-! # The signed permutation orbit of an integral Gram matrix

Three distinct diagonal entries identify the permutation. Nonzero
off-diagonal entries in the first row then recover both remaining
signs after simultaneous reversal has been factored out.
-/

namespace GrossCrossings.Directional.CubicBox

noncomputable section

def signedGram (G : ZMat) (L : Label) : ZMat :=
  (signedPerm L).transpose * G * signedPerm L

def signedOrbit (G : ZMat) : Set ZMat := Set.range (signedGram G)

theorem signedGram_apply (G : ZMat) (L : Label) (i j : Fin 3) :
    signedGram G L i j = sign (L.2 i) * G (L.1 i) (L.1 j) * sign (L.2 j) := by
  simp [signedGram, signedPerm, Matrix.mul_apply, ite_mul, mul_ite]

theorem signedGram_diag (G : ZMat) (L : Label) (i : Fin 3) :
    signedGram G L i i = G (L.1 i) (L.1 i) := by
  rw [signedGram_apply]
  cases h : L.2 i <;> simp [sign]

theorem signedGram_cast (G : ZMat) (L : Label) :
    (Int.castRingHom ℝ).mapMatrix (signedGram G L) =
      change ((Int.castRingHom ℝ).mapMatrix G) (signedPerm L) := by
  rw [signedGram, map_mul, map_mul]
  rfl

theorem signedOrbit_reduced (G : ZMat) :
    signedOrbit G = (fun K : ReducedLabel => signedGram G (liftLabel K)) '' Set.univ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨L, rfl⟩
    obtain ⟨K, hk⟩ := reduce_label ((Int.castRingHom ℝ).mapMatrix G) L
    rw [← signedGram_cast, ← signedGram_cast] at hk
    refine ⟨K, Set.mem_univ _, ?_⟩
    exact Matrix.ext fun i j => Int.cast_injective (α := ℝ)
      (congrArg (fun M : Mat => M i j) hk.symm)
  · rintro _ ⟨K, _, rfl⟩
    exact ⟨liftLabel K, rfl⟩

theorem reducedGram_injective (G : ZMat) (hd : Function.Injective (fun i => G i i))
    (ho : ∀ i j, i ≠ j → G i j ≠ 0) :
    Function.Injective (fun K : ReducedLabel => signedGram G (liftLabel K)) := by
  intro K L he
  have hp : K.1 = L.1 := by
    apply Equiv.ext
    intro i
    apply hd
    have hii := congrArg (fun M : ZMat => M i i) he
    simp only [signedGram_diag] at hii
    exact hii
  refine Prod.ext hp (funext fun j => ?_)
  have hne := ho (L.1 0) (L.1 j.succ)
    (L.1.injective.ne (Fin.succ_ne_zero j).symm)
  have hij := congrArg (fun M : ZMat => M 0 j.succ) he
  simp only [signedGram_apply, liftLabel, Fin.cases_zero, Fin.cases_succ, hp] at hij
  cases hk : K.2 j <;> cases hl : L.2 j <;> first | rfl | skip
  all_goals simp [sign, hk, hl] at hij
  all_goals omega

theorem signedOrbit_ncard (G : ZMat) (hd : Function.Injective (fun i => G i i))
    (ho : ∀ i j, i ≠ j → G i j ≠ 0) : (signedOrbit G).ncard = 24 := by
  rw [signedOrbit_reduced, (reducedGram_injective G hd ho).injOn.ncard_image]
  simp [Fintype.card_perm, Nat.factorial]

/-- In the return window the diagonal and two-column area bounds alone
give the exact number of distinct signed-permutation Gram matrices. -/
theorem return_orbit {p : ℕ} (hp : p.Prime) (G : ZMat)
    (hG : ∀ i, 0 < G i i ∧ G i i < (p:ℤ))
    (hm : ∀ i j, i ≠ j → 0 < G i i * G j j - G i j ^ 2 ∧
      4*(p:ℤ) ∣ G i i * G j j - G i j ^ 2) :
    (signedOrbit G).ncard = 24 := by
  obtain ⟨hd, ho⟩ := ReturnDiagonal.entries hp G hG hm
  exact signedOrbit_ncard G hd ho

end
end GrossCrossings.Directional.CubicBox
